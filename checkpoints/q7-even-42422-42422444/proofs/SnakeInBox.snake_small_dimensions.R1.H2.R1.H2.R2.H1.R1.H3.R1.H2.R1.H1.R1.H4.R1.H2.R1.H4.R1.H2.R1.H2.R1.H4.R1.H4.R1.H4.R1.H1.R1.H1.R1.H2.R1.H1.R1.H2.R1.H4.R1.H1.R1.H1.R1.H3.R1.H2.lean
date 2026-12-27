import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s36118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 792726996127137828) (lf 57349)) (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162635) (lf 9150485880549023481910) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900137643) (lf 972870985852846122) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 42334217707533) (lf 13422911560) (lf 8191327243009885143088) (lf 42334217707533)) (node (lf 11745452199) (lf 7527046286976412385308) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7896125307828606435400) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 7969741112153366380552) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 10403094675) (lf 10403094675)) (node (lf 172627352502314) (lf 9150620974244193681436) (lf 172627352502314) (lf 172627352502314)) (node (lf 12765570287955625001034) (lf 8634103163766457532500) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3252619) (lf 720652908609404940) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 1053965465221333003) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342661) (lf 8412535047308448284716) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 1130491477332590612) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 999903580947988502) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3441003) (lf 118760007204900) (lf 1335435)) (node (lf 22542605918217) (lf 123158993305676) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 9150548930943806783542) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 111063426048074) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 85764591550475) (lf 118760007204944) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 8486322014807327686684) (lf 12953460911) (lf 12953460911)) (node (lf 990909030104334484) (lf 1026930672914874440) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 1053947873035026443) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 1008906378532012072) (lf 105015575691422) (lf 105015575691422)) (node (lf 105180088500219139439820828) (lf 1035953265466703962) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3195149) (lf 7231889365801174908940) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 10469720092) (lf 10805829783) (lf 10805829783)) (node (lf 15503909065) (lf 8633977040986658373676) (lf 15503909065) (lf 15503909065)) (node (lf 59930162274341) (lf 1130525562327777302) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 882790193923653658) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1071957877524906022) (lf 9463472261)) (node (lf 1053937981860438154) (lf 128657222615126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1695947) (lf 9150485886046581620800) (lf 1695947) (lf 1695947)) (node (lf 7449927727) (lf 630578717038575624) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695889) (lf 1026906483658555403) (lf 1695889) (lf 1695889)) (node (lf 1507506) (lf 9150485866255372320796) (lf 1507506) (lf 1507506)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 8191327221019652587528) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117658348609682) (lf 112159514902604) (lf 117658348609682) (lf 117658348609682)) (node (lf 1153027619828400288) (lf 1008918473160097832) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6376087583) (lf 16845881461) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 7969876222341210996748) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164884652048) (lf 15435874344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564270277) (lf 9150539918246993887276) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 1130496975696117792) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 909831588668850202) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9664798852) (lf 3441023) (lf 972881984525893674) (lf 9664798852)) (node (lf 96768634470540) (lf 136355146301546) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 8265105220901695832128) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 7969687068957837836296) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 128652189450280) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 963856088204754972) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 9150621000632472748108) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986864223) (lf 8781316788803793485836) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888236557) (lf 117657073041494) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 128649974726696) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332287299617) (lf 1130525561388253192) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293473) (lf 6125039689778361270292) (lf 3293473) (lf 3293473))) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8634112148975479734316) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876169) (lf 138003608223780) (lf 1876169) (lf 1876169)) (node (lf 3490133) (lf 972878685319921696) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548869) (lf 3375461) (lf 972870983906312228) (lf 548869)) (node (lf 88858040197222780681601030) (lf 112163608428616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688525) (lf 8265060179407863906358) (lf 51132458688525) (lf 51132458688525)) (node (lf 129207851638955) (lf 1130514568956166192) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 14228217940) (lf 122058542874718) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 8633995070778330677320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1126035161941164210) (lf 855777396815904776) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013723795) (lf 1008906378532012039) (lf 12013723795) (lf 12013723795)) (node (lf 172626681348122) (lf 900814488306286632) (lf 172626681348122) (lf 172626681348122)) (node (lf 12765570287405265141786) (lf 1026938369496268886) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 855771899526119436) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 1053967666459263076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 7527136367765052981292) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1130525562193559572) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 909809593470238742) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3285391) (lf 1071978764487606308) (lf 1597603)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 8412724203990356328502) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726061) (lf 122058542325854) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 819740903416971292) (lf 1071964470836330564) (lf 253969)) (node (lf 864788446912544912) (lf 7822284264148849655836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315822162) (lf 8634085142770878251080) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130775) (lf 1071957875511640072) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 954873081494143048) (lf 14295408773) (lf 14295408773)) (node (lf 175926223011872) (lf 105559156588584) (lf 175926223011872) (lf 175926223011872)) (node (lf 14832804045) (lf 1117019159478976602) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 828759097855049740) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 128653330300956) (lf 12819095707) (lf 12819095707)) (node (lf 117661570236610) (lf 918828888023990316) (lf 117661570236610) (lf 117661570236610)) (node (lf 107598678076771388835266596) (lf 1130494776270176282) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 6494019610548032061466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 26941055131685) (lf 15435874394) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 8265060184905422045248) (lf 1958095) (lf 1958095)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433759) (lf 94560953106439) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 8265060165114212745244) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 1008918473160212556) (lf 53332287348809) (lf 53332287348809)) (node (lf 958573) (lf 5903624713299868942348) (lf 958573) (lf 958573))) (node (node (lf 6107144219) (lf 1026932871938015243) (lf 6107144219) (lf 6107144219)) (node (lf 5570650179) (lf 1117004865827602472) (lf 5570650179) (lf 5570650179)) (node (lf 123160269340878) (lf 1130488177992351752) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277083) (lf 8191264172823892541452) (lf 3277083) (lf 3277083))) (node (node (lf 123705863954589) (lf 105564659515436) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564270217) (lf 1008900880974168108) (lf 14564270217) (lf 14564270217)) (node (lf 131407143526567) (lf 138001461280800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 7453367395972985421850) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13422952585) (lf 85771235328007) (lf 104465954111536) (lf 13422952585)) (node (lf 129754184654988) (lf 900805692213231644) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107586579) (lf 1035933474257322048) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 720650712538939400) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 900814492802809900) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 1008892084881145884) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 8634040113371674230868) (lf 136903762026697) (lf 136903762026697)) (node (lf 25636487262) (lf 675616915288408076) (lf 25636487262) (lf 25636487262))) (node (node (lf 18143888187405) (lf 123151745499147) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1053965465221333032) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 1130485979237498892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 7969714097152671875092) (lf 3260711) (lf 3260711))) (node (node (lf 3422904355) (lf 12214550582) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 7527136373262611120182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 138001058676774) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 972881983854805024) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 972874282441244708) (lf 548883)) (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 16845881528) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 112710479126669) (lf 15033524320) (lf 111063023091786) (lf 112710479126669)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 8781415865796572561416) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1026920779927552054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 94564040146984) (lf 4362575917) (lf 4362575917)) (node (lf 6241869901) (lf 8486511197877514797142) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 765688905285795852) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 8265006130714777223212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 137998775910422) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 6272613645666841002010) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828759099599880230) (lf 1409359877)) (node (lf 7181017131) (lf 125358553464916) (lf 7181017131) (lf 7181017131)) (node (lf 1062970472097415308) (lf 8634103147273783115830) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 1130525565817438282) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 954848888546885643) (lf 999910174259544138) (lf 385035)) (node (lf 417827) (lf 8486367050803601473564) (lf 417827) (lf 417827)) (node (lf 122610110881943) (lf 9150620998433449492552) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 1008916274136809483) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691323553) (lf 1116998268757737512) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 104465953816588) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 12885426216) (lf 14966841503) (lf 14966841503)) (node (lf 126458200178882) (lf 8633995055385167888428) (lf 126458200178882) (lf 126458200178882)) (node (lf 129757741859012) (lf 138001058578458) (lf 129757741859012) (lf 129757741859012)) (node (lf 3522881) (lf 765696604417376282) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3416479) (lf 855780697632538666) (lf 188423)) (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9150503900445091135552) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 5682263782215928414216) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 112155286634507) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 9150503880653881835548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1117004865827717196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711431637323710524) (lf 6493920523659648335884) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421711769747) (lf 1117004867103031372) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161584323) (lf 1026937269984591912) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 1130496974085505032) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391773) (lf 693635708891643924) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454621) (lf 117659287601196) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495625) (lf 1116987273641672748) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 1130534359092019232) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 828753601639006240) (lf 3211601) (lf 3211601)))) (node (node (node (lf 221195) (lf 327691) (lf 972878686393663536) (lf 221195)) (node (lf 7449485359) (lf 1008892084880736284) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8486511185782886891584) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 104462731739144) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 94564040146951) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 1116978477548650524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117012018962530504) (lf 1035944469373599828) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2105569) (lf 6272586616372495335436) (lf 2105569) (lf 2105569))) (node (node (lf 85837127663780156267462668) (lf 126453166162010) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 112713432342723) (lf 1117021358502264872) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890961569) (lf 1130496974353940492) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 7969876226739257507860) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 128655075131446) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 8265006136212335362102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1130525563401519142) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 8781532972581023940640) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 12348686372) (lf 1204357)) (node (lf 126456052375714) (lf 136352864600136) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114897932) (lf 8634031089679745056822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 138003206307928) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 15704342539) (lf 130854232637520) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 7822239228152575868956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 8265105225299742343240) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 792708306576998408) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 963875879145439243) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105565935550638) (lf 1116987273641295912) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510321693) (lf 1026943867054456922) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 7453232280287582666764) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 9150449846254446313516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 138001058545686) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 765696601867190298) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 909828290939273254) (lf 2483134469)) (node (lf 96218878664867) (lf 14362034262) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 900825484630753344) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 1130534363252768862) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 85767946993675) (lf 999917870841004112) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 7822320292945868685340) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 8265096220299510841420) (lf 14430134423) (lf 14430134423)) (node (lf 206716307161204) (lf 909801896888844296) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256777044239291965446) (lf 1117002668079775816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 141300197630113) (lf 1026930672914726952) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338127) (lf 9150639028225121796196) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 999900281742016524) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732817) (lf 14362001448) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 8265096202707324796972) (lf 48933166948361) (lf 48933166948361)) (node (lf 1612353544697692198) (lf 1130525562596212762) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3408201) (lf 882806692369694746) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 972878685991010346) (lf 9740061023700435124228)) (node (lf 90673421238059478307602444) (lf 128658162139236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396576851988690042896) (lf 8486457142587358347328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941681) (lf 6125012661583527231496) (lf 1941681) (lf 1941681))) (node (node (lf 5435957261) (lf 123154631229480) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 8412670146501176623132) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 9150593979034708475980) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105581) (lf 7453151215494289850380) (lf 2105581) (lf 2105581))) (node (node (lf 85772310036618) (lf 1026937272601968724) (lf 85772310036618) (lf 85772310036618)) (node (lf 1859779) (lf 1117010363385823272) (lf 1859779) (lf 1859779)) (node (lf 53332690051105) (lf 1130511267736879112) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178785) (lf 855768601528057876) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079196) (lf 126455380754476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829174317131) (lf 9150593961442522431532) (lf 58829174317131) (lf 58829174317131)) (node (lf 2040039) (lf 138000520839204) (lf 2040039) (lf 2040039)) (node (lf 3375445) (lf 104465953980448) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1269899) (lf 12214951990) (lf 972881984928546864) (lf 1269899)) (node (lf 11879702699) (lf 1116978477548240924) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 8634103152771341254720) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189211) (lf 8486511196778003169364) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682651) (lf 1026943867054456839) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311491) (lf 7822239236948668891180) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005191840) (lf 1130514566540247052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326251) (lf 765694402843934742) (lf 3326251) (lf 3326251))) (node (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053955576127045770) (lf 900819987072614454) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535279146) (lf 104465014104106) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3318163) (lf 765703198936973348) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 101166478606372) (lf 90117)) (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 7822338321638029361206) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 1130525563669954602) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217674757) (lf 13690830859) (lf 8781650074967428808752) (lf 42334217674757)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 918844281186779208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 8781397851398063046664) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 12013707411) (lf 12013707411)) (node (lf 172627352502298) (lf 9150638988642703196188) (lf 172627352502298) (lf 172627352502298)) (node (lf 12765570287955625000986) (lf 9150611997831264501844) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260675) (lf 6125039685380314759180) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 1053965467436007520) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 8633895976193365557292) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 1130494775867523092) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3457387) (lf 972885277557686308) (lf 1597579)) (node (lf 26940786663433) (lf 125358016593996) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1008906378532306998) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941739) (lf 138002266832970) (lf 1941739) (lf 1941739))) (node (node (lf 7527046286980976582794) (lf 85771235426332) (lf 122058542137424) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 9150404801462079504412) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573102740) (lf 1053952271081750600) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 909828288926007304) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 918844280247222279) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 1053942375476805672) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1053967664244621402) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 123155772080156) (lf 12819112095) (lf 12819112095)) (node (lf 14430101699) (lf 9150485875051465343020) (lf 14430101699) (lf 14430101699)) (node (lf 13134604257418382426180) (lf 1130534358420930582) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 6272640667264605274138) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 882809991709884454) (lf 10000343173)) (node (lf 1053936882281627786) (lf 136353804124246) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 7822338327135587500096) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 6124949611188743929864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1026906486276390940) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 7822338307344378200092) (lf 12349489300) (lf 12349489300)) (node (lf 53332287348821) (lf 963882476483821644) (lf 53332287348821) (lf 53332287348821)) (node (lf 16711884985) (lf 8781623031379431981064) (lf 16711884985) (lf 16711884985))) (node (node (lf 117659959279767) (lf 1008918473160097799) (lf 117659959279767) (lf 117659959279767)) (node (lf 1597507) (lf 1026932871938015272) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 138004682154094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 8781532961585907662860) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919820304) (lf 15704342568) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646789) (lf 963864884297777196) (lf 1646789) (lf 1646789)) (node (lf 2023655) (lf 1130500274231050272) (lf 2023655) (lf 2023655)) (node (lf 3244363) (lf 104463940059162) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827576452) (lf 3473791) (lf 999903582290165802) (lf 109960827576452)) (node (lf 129754184655018) (lf 774704900767809564) (lf 129754184655018) (lf 129754184655018)) (node (lf 5839167571) (lf 8412679173491640680512) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 6125039683181291503624) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 136348770959400) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 9150639015030982262860) (lf 136903762043081) (lf 136903762043081)) (node (lf 210014640652382) (lf 5682272791614206427148) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 33537319477275) (lf 1026938372113596502) (lf 33537319477275) (lf 33537319477275)) (node (lf 46734412161093) (lf 136347495645224) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1130534357481406472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 6272613642368306118676) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 9150620983040286703660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711983305) (lf 138004682096676) (lf 16711983305) (lf 16711983305)) (node (lf 3359063) (lf 999900283084193824) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 1071950177184858148) (lf 155659)) (node (lf 88859811084653856798556166) (lf 116561655005256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 8412634131997808754742) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234498250) (lf 138000521101360) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 81000834017446539126980612) (lf 14362435670) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8412490002516081475612) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 9150503904843137646664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 7231889363602151653384) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 1008906378532012043) (lf 14161207443) (lf 14161207443)) (node (lf 532541) (lf 918828887084204072) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 1035945568885227606) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7453205258689818394636) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489084556) (lf 1117018061242564708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 7822284272944942678060) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 1130534358286712852) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 972859988790345750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 873787397950750852) (lf 3309935) (lf 6494019617145101828134) (lf 873787397950750852)) (node (lf 58827026571307) (lf 117661971955796) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062962225558880396) (lf 8486511180285328752694) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941733) (lf 138003609010270) (lf 1941733) (lf 1941733))) (node (node (lf 385041) (lf 864776894657298443) (lf 8191327254005001420868) (lf 385041)) (node (lf 1466419) (lf 864776896402423836) (lf 1466419) (lf 1466419)) (node (lf 14564384979) (lf 9150593976835685220424) (lf 14564384979) (lf 14564384979)) (node (lf 16712130743) (lf 882809989696618504) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 963880277192015879) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187618913386528) (lf 1008911876090232872) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832803997) (lf 1117021358502264922) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 855780695619272716) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 136349911810076) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258818) (lf 8265060173910305767468) (lf 126457663258818) (lf 126457663258818)) (node (lf 13134604257418382180388) (lf 765696606900404250) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440961) (lf 828755800259641370) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 972868784883367974) (lf 13221666949)) (node (lf 26941055131661) (lf 15704342618) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 8412634137495366893632) (lf 16040845519) (lf 16040845519)) (node (lf 16040911055) (lf 7453115184498247565320) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695903) (lf 94560953106443) (lf 1695903) (lf 1695903)) (node (lf 1396146124410372118) (lf 8412634117704157593628) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 66526963769431) (lf 1026932871938129996) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 666609713080860684) (lf 893021) (lf 893021))) (node (node (lf 6107160603) (lf 1026932874555457612) (lf 6107160603) (lf 6107160603)) (node (lf 6644392003) (lf 963886874261880872) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926440472734) (lf 1130491476527284232) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293467) (lf 8781559983183671934988) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454623) (lf 109962706092076) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646729) (lf 1026915279752085548) (lf 1646729) (lf 1646729)) (node (lf 15504007335) (lf 1130514567882424352) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 7969876230037792391194) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109960827576452) (lf 100064886702087) (lf 882806693846089776) (lf 109960827576452)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 1053947873035239488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974899) (lf 7969714090555602108424) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 918828891312324652) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 1026906483659063324) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 9150548947436481200212) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105593) (lf 5903651734897633214476) (lf 2105593) (lf 2105593))) (node (node (lf 51129505521677) (lf 123154631229530) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530505150469) (lf 1117015860944044072) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345490649) (lf 1130488178260787212) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309863) (lf 828753600833699860) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 7822284278442500816950) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084331) (lf 138001461329958) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 999903581619077152) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 12752191524) (lf 548899)) (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 8265096208204882935862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444022773874507946) (lf 138002266783818) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112711552868493) (lf 15301640203) (lf 999910180299456586) (lf 112711552868493)) (node (lf 35737416605737) (lf 7084369465202851627036) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 8412670170690432434248) (lf 121510599237829) (lf 121510599237829)) (node (lf 991351) (lf 828759097586614280) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 1053942377691824182) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 1008900880973791272) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 9150593984532266614870) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 104463000174604) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 7822338331541218279556) (lf 8412580083304722071596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 828750302701420570) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 7969786164642314584102) (lf 2483101701)) (node (lf 7181033515) (lf 126458065109076) (lf 7181033515) (lf 7181033515)) (node (lf 1695823) (lf 9150611981338590085174) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909))) (node (node (lf 647175) (lf 954848892238331932) (lf 1071967769371213898) (lf 647175)) (node (lf 417811) (lf 8633941003393546321948) (lf 417811) (lf 417811)) (node (lf 16577667287) (lf 9150639012831959007304) (lf 16577667287) (lf 16577667287)) (node (lf 1117028512710705334) (lf 882780299124572168) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256632915856606773254) (lf 1008916277022687304) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288670369) (lf 918844280247222312) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034775) (lf 9150621011627589025888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 882806691430170636) (lf 3326223) (lf 3326223))) (node (node (lf 8191210140627843104918) (lf 13422362664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 9150503889449974857772) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 138001461231642) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7969759136447480545306) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3441021) (lf 7969786166841337839658) (lf 319495)) (node (lf 90671650296583557193433100) (lf 128657893703776) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395921) (lf 7896161332227578953792) (lf 53331750395921) (lf 53331750395921)) (node (lf 2105583) (lf 5903624711100845686792) (lf 2105583) (lf 2105583))) (node (node (lf 1140957193) (lf 112159514787880) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362191382) (lf 7896161312436369653788) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 66526426865737) (lf 8412724216084984234060) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595))) (node (node (lf 711654513434574986) (lf 116554273030155) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 1053958868151468072) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 1130500272620437512) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440925) (lf 6125012668180596998164) (lf 3440925) (lf 3440925))) (node (node (lf 123708011454609) (lf 11543461932) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270217) (lf 8412724198492798189612) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 137999849668644) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 855775199403229216) (lf 3244369) (lf 3244369)))) (node (node (node (lf 352267) (lf 1138728) (lf 999900284157935664) (lf 352267)) (node (lf 3154468903) (lf 1026906483658653724) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8634085138372831739968) (lf 14430134467) (lf 14430134467)) (node (lf 13651122103079349665842) (lf 882780298319003656) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 792721505079361672) (lf 94567328858156) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653868811560468630) (lf 8412724189696705167388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 1053958868151517268) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105537) (lf 6493947545257412608012) (lf 2105537) (lf 2105537))) (node (node (lf 85837127663781805736230924) (lf 128649974726667) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853827) (lf 7084369473998944649260) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 792710508083281932) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244331) (lf 909808493958610964) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 136351656640566) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 8412580088802280210486) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539291) (lf 909815091028377632) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 118759604551716) (lf 1335429)) (node (lf 126456052433063) (lf 116561923440716) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793849541) (lf 8265105215404137693238) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742765) (lf 138003608961118) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552966797) (lf 16643981319) (lf 1071978769453793374) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 819740900128636956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 8412679177889687191624) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974951) (lf 7969786148149640167432) (lf 974951) (lf 974951))) (node (node (lf 10182981046450943836164) (lf 105559156588555) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935550622) (lf 918834384642424872) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820749) (lf 1035951066443415642) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 6494019602851450667020) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 7527172396562072010796) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 138001461198870) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 792718200034066458) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 101166210482214) (lf 4630618117)) (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 8265042170506912530496) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 85771235835932) (lf 1071978764487606352) (lf 1187979)) (node (lf 12282388643) (lf 900805693421453340) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 8412670172889455689804) (lf 16577716439) (lf 16577716439)) (node (lf 1693419988264583256) (lf 7969903241739952013320) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546408279781031942) (lf 954875280517398604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1153027620231119024) (lf 1117002666804314152) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338079) (lf 9150639029324633423974) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 909831587729326092) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293661) (lf 737320) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 8412670155297269645356) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892579) (lf 1130534358689366042) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 909828290133966874) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 999900283755282474) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 8634031095177303195712) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105521) (lf 6272586614173472079880) (lf 2105521) (lf 2105521))) (node (node (lf 2214731785) (lf 125353654517800) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 8486457122796149047324) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 8486529206778466173004) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105565) (lf 666609716033650700) (lf 2105565) (lf 2105565))) (node (node (lf 86871821664394) (lf 1053958868151468043) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 123151745499176) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1130514566271811592) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7453178241490100633620) (lf 3211553) (lf 3211553))) (node (node (lf 8265006124671624773776) (lf 128654404042796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 50032947060803) (lf 8486529189186280128556) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892553) (lf 16845832228) (lf 1892553) (lf 1892553)) (node (lf 3391829) (lf 882806692772347936) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1400971) (lf 12885426187) (lf 882802289357127728) (lf 1400971)) (node (lf 11879702695) (lf 6715389547731715719196) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369477) (lf 9150620994035402981440) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 7231871349203642138632) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 8486529180390187106332) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278171) (lf 8634085149367948017748) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195139) (lf 693631313797922828) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1026943867054456843) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 7896026213243641315372) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564941984) (lf 1130525561656688652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375405) (lf 828753600967917590) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 138001461362730) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342687) (lf 101166210138148) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 104465013489700) (lf 155653)) (node (lf 56628540137507) (lf 128655746220096) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132458688581) (lf 7896125297933001785398) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407411962027) (lf 1130534359763107882) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 13691347020) (lf 111063426596938) (lf 42334217805837)) (node (lf 16040452267) (lf 7895981168451274506268) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 8265060189303468556360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 100061598367755) (lf 14161191059) (lf 14161191059)) (node (lf 172627352436762) (lf 819749693805658152) (lf 172627352436762) (lf 172627352436762)) (node (lf 12765570287955624935450) (lf 9150639019429028773972) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1117015862219309152) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 9150404810258172526636) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 1130496974890811412) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 882787995705966614) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3506539) (lf 118753162035236) (lf 1335443)) (node (lf 26940786647049) (lf 126457528238156) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 1026920777310224438) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726117) (lf 16845881424) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980775231620) (lf 774704900767711243) (lf 999917877283504216) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 7379562406379015110684) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1117002666804461640) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 101164197216264) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 918844280247222283) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738221944865) (lf 1116992771199516712) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305037) (lf 1117018059967332442) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 125354795368476) (lf 14966595743) (lf 14966595743)) (node (lf 15503909059) (lf 7822338316140471222316) (lf 15503909059) (lf 15503909059)) (node (lf 13134604257418382426148) (lf 1130491477735243802) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 104464745365542) (lf 13221568645)) (node (lf 1053937981793255562) (lf 15033172058) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 7896125303430559924288) (lf 16040714443) (lf 16040714443)) (node (lf 16040943847) (lf 6272523563778688778248) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 1053928084040663068) (lf 1433739) (lf 1433739)) (node (lf 1458324) (lf 7896125283639350624284) (lf 1458324) (lf 1458324)) (node (lf 48934106603593) (lf 8265105227498765598796) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315055288) (lf 5534689831825006821388) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 1008918473160097803) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1035940071326973992) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 1130480481410842632) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 909804095912099852) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225552) (lf 16643981352) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495625) (lf 8412679162496524402732) (lf 13490495625) (lf 13490495625)) (node (lf 1892519) (lf 101165808132128) (lf 1892519) (lf 1892519)) (node (lf 3293515) (lf 972881983452151834) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960827576452) (lf 3506559) (lf 8191327239711350259754) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 819740897712603164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1008911876090445888) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 828750301493461000) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 8412679153700431380508) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 963886874530332756) (lf 123709622493385) (lf 123709622493385)) (node (lf 25636552814) (lf 7231799293808627335180) (lf 25636552814) (lf 25636552814))) (node (node (lf 51129505521691) (lf 1053959967663112203) (lf 51129505521691) (lf 51129505521691)) (node (lf 55530505183301) (lf 1026943867054456872) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517664) (lf 666609718516678668) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211559) (lf 828750302298767380) (lf 3211559) (lf 3211559))) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 9150638997438796218412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040009) (lf 1130496976098770982) (lf 2040009) (lf 2040009)) (node (lf 3490135) (lf 909831589071503392) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 101166881308708) (lf 286731)) (node (lf 88859811120682653817520134) (lf 117661166649416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 8486421108292781178934) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023324234498218) (lf 1130525564072607792) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 81000834017453136398098436) (lf 1138778) (lf 107764488208452) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 8486276978811053899804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 7896161336625625464904) (lf 119311307530389) (lf 119311307530389)) (node (lf 958565) (lf 765686708812726280) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 1008906381418037302) (lf 12013756563) (lf 12013756563)) (node (lf 499757) (lf 954857684640038952) (lf 499757) (lf 499757)) (node (lf 6510321755) (lf 1117010363385856086) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 720652911562194956) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 1053968765970890854) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 7896071249239915102252) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 720660605190799386) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3342703) (lf 828755801064947750) (lf 1089541)) (node (lf 3020251171) (lf 14227816532) (lf 3020251171) (lf 3020251171)) (node (lf 1062970472097464460) (lf 9150593966940080570422) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941709) (lf 138004682752110) (lf 1941709) (lf 1941709))) (node (node (lf 647185) (lf 900805696709787676) (lf 8781623064364780814404) (lf 647185)) (node (lf 450611) (lf 8265006121918684200988) (lf 450611) (lf 450611)) (node (lf 119311441748119) (lf 9150611991234194735176) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 104462732099592) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 109960491647048) (lf 1237015) (lf 1237015)) (node (lf 106115691389105) (lf 1026926274868150312) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 7453277316283856453644) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 126458200129730) (lf 8412634126500250615852) (lf 126458200129730) (lf 126458200129730)) (node (lf 15369789637) (lf 1130496975293464602) (lf 15369789637) (lf 15369789637)) (node (lf 3473729) (lf 855777398023864346) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882786900221427845) (lf 3375485) (lf 8191327237512327004198) (lf 882786900221427845)) (node (lf 24741897609229) (lf 16643981402) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 8486421113790339317824) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 630578719991365640) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695919) (lf 94567328481320) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289702) (lf 8486421093999130017820) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526426882121) (lf 1035940071327088716) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 6124985642184786214924) (lf 892989) (lf 892989))) (node (node (lf 6107127827) (lf 1053954470104891403) (lf 6107127827) (lf 6107127827)) (node (lf 1614019) (lf 116554273030184) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 137997836386312) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326235) (lf 1071933684510752780) (lf 3326235) (lf 3326235))) (node (node (lf 106113677893777) (lf 112161729380396) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564270277) (lf 1035922479141044268) (lf 14564270277) (lf 14564270277)) (node (lf 16577847527) (lf 137999447359520) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 7969903251635556663322) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 10470121500) (lf 909828291610361904) (lf 1138699)) (node (lf 3288719403) (lf 954848888546983964) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1116998268757950528) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 765686706262540296) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 954857688331354156) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1035913683048022044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 1008922871206723668) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249018081) (lf 693631310845132812) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 125351037190155) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926090784102505085681668) (lf 1035953265466703912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 1130491476795719692) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326247) (lf 828755799856988180) (lf 3326247) (lf 3326247))) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 7896071254737473241142) (lf 129206509478091) (lf 129206509478091)) (node (lf 59930564976683) (lf 1130514568285077542) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 882793493264105504) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 107764488110116) (lf 77978150488493595035746308)) (node (lf 100067236438178) (lf 126457259802696) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939109294114947084) (lf 8412670160794827784246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 12348989520) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 15435874315) (lf 118759604551760) (lf 95118293049477)) (node (lf 35737416572945) (lf 7379517370382741323804) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237781) (lf 8486457146985404858440) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 7231916385199915925512) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 900825483422728203) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009373) (lf 1026915279751708712) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 8486529212276024311894) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 972854491231846412) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 100066027552796) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 8486367059599694495788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3473719) (lf 855771900465643546) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 104465954029606) (lf 4630585349)) (node (lf 7181000739) (lf 128657088397396) (lf 7181000739) (lf 7181000739)) (node (lf 5436465227) (lf 7527172407557188288576) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 138003608223824) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 963856087935844363) (lf 8781623067663315697738) (lf 385055)) (node (lf 1499315) (lf 9150449837458353291292) (lf 1499315) (lf 1499315)) (node (lf 14564384919) (lf 7896161338824648720460) (lf 14564384919) (lf 14564384919)) (node (lf 2039929) (lf 7969876220142187741192) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1026930675532202056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197695665) (lf 954873077803057192) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338139) (lf 9150639026026098540640) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 909828289194442764) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 13690830888) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 7896161321232462676012) (lf 48933703852101) (lf 48933703852101)) (node (lf 1612353545167495266) (lf 1130514567479771162) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3195205) (lf 8191120065332397817882) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3473789) (lf 104465954062378) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750363153) (lf 954868680159297600) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958065) (lf 7969669054559328321544) (lf 1958065) (lf 1958065))) (node (node (lf 2214731789) (lf 116557561364520) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 954848888949997596) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 8486511192379956658252) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 855765302456254476) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 116557561413716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1663171) (lf 1117009263874179112) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 138001058430984) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 6272586620770541846548) (lf 3490077) (lf 3490077))) (node (node (lf 864779649745649808) (lf 123156845821996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663051) (lf 8486511174787770613804) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 138000118136868) (lf 1892581) (lf 1892581)) (node (lf 3342673) (lf 747685504442744864) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 11543085067) (lf 1071957878195994672) (lf 614411)) (node (lf 7449468971) (lf 1035913683047612444) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 972852292208590856) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1008900880973791239) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 8486511165991677591580) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554312) (lf 1117009263874228308) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248821441) (lf 828747003226963980) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 128652189450330) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571876035) (lf 7379517379178834346028) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942040) (lf 1130500272888872972) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260715) (lf 855768601662275606) (lf 3260715) (lf 3260715))) (node (node (lf 1017911383730471075) (lf 109964048269376) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1053955576194228362) (lf 7527172402059630149686) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13355938164705535475786) (lf 1130500274902138922) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3178845) (lf 972865486348484640) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 130854232637476) (lf 1597573)) (node (lf 1035927981531652258) (lf 117661435084876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886871749) (lf 8412679167994082541622) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 138004682702958) (lf 7315693645) (lf 7315693645))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 107764890861636) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 8264961085922410414108) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217428) (lf 9150548940839411433544) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974935) (lf 8781442887394336833544) (lf 974935) (lf 974935))) (node (node (lf 1243039678052057092) (lf 1008911876090232843) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105565935485086) (lf 954863182198259752) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241820701) (lf 1053965465221333082) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 14430052547) (lf 900814489514475564) (lf 14430052547) (lf 14430052547)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 101165404815386) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 972878685722574886) (lf 4630683653)) (node (lf 783720904639398026) (lf 125358687682646) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 8412616123096857378880) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 5682227753418909384712) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 8486457149184428113996) (lf 14967038103) (lf 14967038103)) (node (lf 206716307144792) (lf 972852292208951304) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 118209782145171) (lf 112156226453511) (lf 118209782145171) (lf 118209782145171)) (node (lf 1153027620231119008) (lf 954875276826345512) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6376087639) (lf 137997837049864) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 972881982512627724) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293649) (lf 15033172008) (lf 53330676293649) (lf 53330676293649)) (node (lf 1477229061658452036) (lf 8486457131592242069548) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15504007335) (lf 137999446999072) (lf 15504007335) (lf 15504007335)) (node (lf 3490121) (lf 101165405175834) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 909831589742592042) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 128658296356966) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 9150539929242110165056) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753462198448) (lf 7231817306008113594376) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 3288473609) (lf 126453166161960) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 8634031075386093895708) (lf 135802505339063) (lf 135802505339063)) (node (lf 136903762043093) (lf 8634103159368411021388) (lf 136903762043093) (lf 136903762043093)) (node (lf 1941725) (lf 7969660049559096819724) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 1053958870366240852) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 125351037190184) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 137997836746760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 7969687075554907602964) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453079184) (lf 136350985551916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829040083011) (lf 8634103141776224976940) (lf 58829040083011) (lf 58829040083011)) (node (lf 16711999689) (lf 16845881380) (lf 16711999689) (lf 16711999689)) (node (lf 3424597) (lf 909828290536620064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1663115) (lf 13422362631) (lf 7969876242132420296752) (lf 1663115)) (node (lf 12819243183) (lf 7084324429206577840156) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 9150639008433912496192) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056419) (lf 7453232278088559411208) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1116987274916986924) (lf 5570256915) (lf 5570256915)) (node (lf 4093992987) (lf 8634103132980131954716) (lf 4093992987) (lf 4093992987)) (node (lf 52232909905947) (lf 9150593983432754987092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 7969687071156861091852) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1026943869671735392) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 819749696221659180) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909216) (lf 1130534357749841932) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391789) (lf 104463671623702) (lf 3391789) (lf 3391789))) (node (node (lf 30239321546787) (lf 12885639232) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921925) (lf 8412616117599299239990) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 1130514568553513002) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375457) (lf 104464745021476) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 909820588183601188) (lf 286725)) (node (lf 56628540203047) (lf 136352327729216) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 918834385582129206) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 138001461411888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 14227767307) (lf 118760007991384) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 774704903854850076) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 8486421118188385828936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 828755799051681800) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 100064886997046) (lf 10403111059) (lf 10403111059)) (node (lf 1414163271698956314) (lf 864785690750451752) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 12765561280206010400794) (lf 1008923970718351446) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326211) (lf 828750301761896460) (lf 3326211) (lf 3326211))) (node (node (lf 720662262378037388) (lf 1053967664244621323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 7379562415175108132908) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 138001461182484) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7969876227838769135638) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3539307) (lf 999917870841004068) (lf 1597587)) (node (lf 1333091880732508168) (lf 128656551526476) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472097464516) (lf 1116992771199811638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726093) (lf 138003206357080) (lf 15906726093) (lf 15906726093))) (node (node (lf 139275) (lf 774704907143184412) (lf 972885277557784644) (lf 139275)) (node (lf 12953460881) (lf 7527136358968959959068) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 8412724213885960978504) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 954873077803057163) (lf 14295474325) (lf 14295474325)) (node (lf 175926223011888) (lf 918839882200645672) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101304989) (lf 1053968763756265562) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 8191120057635816423436) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 126454307012636) (lf 10671579287) (lf 10671579287)) (node (lf 15503909071) (lf 7896125292435443646508) (lf 15503909071) (lf 15503909071)) (node (lf 13134604253569890156580) (lf 137999044345882) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375425) (lf 7231871359099246788634) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 882796791798988838) (lf 10000375941)) (node (lf 1417261) (lf 15301640282) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 918839883140268096) (lf 1827023) (lf 1827023)) (node (lf 16040943823) (lf 828739306377019400) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 1507476) (lf 918820091930968092) (lf 1507476) (lf 1507476)) (node (lf 66526426882133) (lf 8412679180088710447180) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 5682263784414951669772) (lf 2056427) (lf 2056427))) (node (node (lf 50029859676187) (lf 1008918476045942860) (lf 50029859676187) (lf 50029859676187)) (node (lf 5570601027) (lf 1053954470104891432) (lf 5570601027) (lf 5570601027)) (node (lf 123710025162911) (lf 1130485978969063432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7969903243938975268876) (lf 3195163) (lf 3195163))) (node (node (lf 106113677910173) (lf 100067101294636) (lf 106113677910173) (lf 106113677910173)) (node (lf 1777865) (lf 8634040091381441675308) (lf 1777865) (lf 1777865)) (node (lf 16040911075) (lf 138001058627616) (lf 16040911075) (lf 16040911075)) (node (lf 3342667) (lf 999903581216423962) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13422895236) (lf 3539327) (lf 8781650071668893925418) (lf 13422895236)) (node (lf 129753983303820) (lf 864776894657396764) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107619411) (lf 1026926274868363328) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 7231844327605877866504) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 900814488306286603) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 9150548916650155622428) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 8265105231896812109908) (lf 136904298930389) (lf 136904298930389)) (node (lf 25636552798) (lf 7453160222693544607756) (lf 25636552798) (lf 25636552798))) (node (node (lf 15944730714125) (lf 1053959969877868630) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1035951066443415592) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944727638820388896) (lf 1130484879725854732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227943) (lf 855771900062990356) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 117659958689846) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 7379562420672666271798) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136354878750920) (lf 1130500274633703462) (lf 136354878750920) (lf 136354878750920)) (node (lf 3277145) (lf 104464342712352) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 104465416192036) (lf 286739)) (node (lf 88859811120685952419553286) (lf 13422510152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162629) (lf 8633995060882726027318) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1130534360165761072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 15033171979) (lf 972885284000301124) (lf 95118293082253)) (node (lf 1450033) (lf 8633850931400998748188) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 954873078205808712) (lf 121510330785941) (lf 121510330785941)) (node (lf 958549) (lf 7969759126551875895304) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 1026920777309929483) (lf 14161240211) (lf 14161240211)) (node (lf 499741) (lf 963864884028997672) (lf 499741) (lf 499741)) (node (lf 6241869909) (lf 8412724221582542372950) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 7969714092754625363980) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489035404) (lf 1117021359777448042) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182341) (lf 864785692495446060) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1130491477466808342) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6125039693076896153626) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3482023) (lf 855777398829170726) (lf 872488965)) (node (lf 58826892337187) (lf 123159530176596) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854107422429315212) (lf 8486529194683838267446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 138002265931850) (lf 1941677) (lf 1941677))) (node (node (lf 253963) (lf 918820095219302428) (lf 8781650085962545086532) (lf 253963)) (node (lf 3691405331) (lf 8412580074508629049372) (lf 3691405331) (lf 3691405331)) (node (lf 14967054551) (lf 8634112164368642523208) (lf 14967054551) (lf 14967054551)) (node (lf 16577781943) (lf 972881982244192264) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 1008916274136809479) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115691389089) (lf 1053947873035026472) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008927826794610844) (lf 8634103170363527299168) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260687) (lf 7969786150348663422988) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 12214255656) (lf 14966579351) (lf 14966579351)) (node (lf 126458200178888) (lf 8486421102795223040044) (lf 126458200178888) (lf 126458200178888)) (node (lf 15906676933) (lf 1130500273828397082) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 7231889373497756303386) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 3391869) (lf 828759099868315690) (lf 73735)) (node (lf 59926403964941) (lf 125359358771296) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 8633995066380284166208) (lf 53331750412361) (lf 53331750412361)) (node (lf 1076488969238724782) (lf 7969624018563054534664) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 927837191354318986) (lf 100064886702120) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1396180759362289686) (lf 8633995046589074866204) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332287332425) (lf 1053954470105006156) (lf 53332287332425) (lf 53332287332425)) (node (lf 761917) (lf 6272559594774731063308) (lf 761917) (lf 761917))) (node (node (lf 85232590831888008332066826) (lf 1053954472319729740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1008922871206674472) (lf 13624713411) (lf 13624713411)) (node (lf 123160269275294) (lf 1130494775062216712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375389) (lf 8191327223218675843084) (lf 3375389) (lf 3375389))) (node (node (lf 123705863938193) (lf 116559775957036) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502109321) (lf 1053936877918961708) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 1130525562998865952) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 765699900402073632) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 327687) (lf 101166881570864) (lf 106507)) (node (lf 3288719399) (lf 85767947091996) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8412724209487914467392) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 101164196855816) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1053928081825939484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570708) (lf 1026937269984641108) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018049) (lf 6125012663782550487052) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 125353654517850) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 1117018059967332392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490593) (lf 1130494775330652172) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 909831588266197012) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 864791190053584950) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801099) (lf 137999850012710) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 7969876233336327274528) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 111063023042596) (lf 1138821)) (node (lf 126455515504802) (lf 128656283091016) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939107644646129676) (lf 8486457137089800208438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 16845832272) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479093893) (lf 15704342535) (lf 122058139484240) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 7527091322972686172188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 9150539933640156676168) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509573) (lf 954868679756480523) (lf 46731190509573) (lf 46731190509573)) (node (lf 864796144030826654) (lf 1053936877918584872) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 9150611998930776129622) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 105563585773596) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 8633941012189639344172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 1130500273559961622) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 7969714100451206758426) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 882806693175001126) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 136353669906516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 7822320312737077985344) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 138004682096720) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 963856091493089308) (lf 8781650089261079969866) (lf 647199)) (node (lf 1466531) (lf 7527172387765978988572) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 954875277229064268) (lf 14967038163) (lf 14967038163)) (node (lf 1693419988264583256) (lf 8781532959386884407304) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256777044238822162438) (lf 1053952273296474184) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 141300197695649) (lf 1008916274136809512) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338135) (lf 9150621013826612281444) (lf 6510338135) (lf 6510338135)) (node (lf 3227925) (lf 101164465651724) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749213) (lf 14227767336) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 954857685043019820) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 137999044706330) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227973) (lf 8781415875692177211418) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 101166478917674) (lf 40134926016521)) (node (lf 90673421238059478307651596) (lf 126459138850916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 8265096213702441074752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248936113) (lf 5903651732698609958920) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473613) (lf 9328869416) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 8265096193911231774748) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 8634085144969901506636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056413) (lf 7231790286609372577804) (lf 2056413) (lf 2056413))) (node (node (lf 86871888846986) (lf 1008922874092453972) (lf 86871888846986) (lf 86871888846986)) (node (lf 1728707) (lf 1026938369496236072) (lf 1728707) (lf 1728707)) (node (lf 53332690051161) (lf 138001461084168) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522845) (lf 828747003763834900) (lf 3522845) (lf 3522845))) (node (node (lf 1008894837821505680) (lf 125355869110316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 50033081294923) (lf 8634085127377715462188) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504023753) (lf 96764875374628) (lf 15504023753) (lf 15504023753)) (node (lf 3342675) (lf 855777398426517536) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155211) (lf 11543863340) (lf 104465416454192) (lf 1155211)) (node (lf 7449468967) (lf 1053928081825529884) (lf 7449468967) (lf 7449468967)) (node (lf 963886882651390098) (lf 8486529200181396406336) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023651) (lf 6272640657369000624136) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 8634085118581622439964) (lf 16711622839) (lf 16711622839)) (node (lf 52233044189259) (lf 8412724220483030745172) (lf 52233044189259) (lf 52233044189259)) (node (lf 3162371) (lf 855768600991186956) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 136348770959450) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289283) (lf 7527091331768779194412) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764448) (lf 138001461116940) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309867) (lf 828750302432985110) (lf 3309867) (lf 3309867))) (node (node (lf 24741763391493) (lf 112163071557696) (lf 24741763391493) (lf 24741763391493)) (node (lf 1053954476615417994) (lf 7822320307239519846454) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13355938164705535475754) (lf 138001058709546) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3277151) (lf 8191327234213792120864) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204363) (lf 3391851) (lf 12751339556) (lf 1204363)) (node (lf 26940786663461) (lf 13690945612) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 8486466144289054965814) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 138001864179780) (lf 7315693613) (lf 7315693613))) (node (node (lf 7526974222789667537028) (lf 16644137080) (lf 972885284402954308) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 8412535038512355262492) (lf 11879702701) (lf 11879702701)) (node (lf 972894631594852500) (lf 1008916274136957000) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974903) (lf 104465953783816) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 100061598367784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 1117015860944044122) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 855777397084340236) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 117658213859356) (lf 10805829787) (lf 10805829787)) (node (lf 14430101705) (lf 8265042159511796252716) (lf 14430101705) (lf 14430101705)) (node (lf 59930162520133) (lf 137998776270870) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 104463939698714) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 999900283486847014) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 126458199326806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 8633977051981774651456) (lf 7449862223) (lf 7449862223)) (node (lf 7449927759) (lf 5903588682303826657288) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433745) (lf 1008892087766876188) (lf 1433745) (lf 1433745)) (node (lf 12416606357) (lf 8412616103305648078876) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 8634031101774372962380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 1071931485487497224) (lf 16712130745) (lf 16712130745))) (node (node (lf 100066162565266) (lf 112156226453515) (lf 100066162565266) (lf 100066162565266)) (node (lf 1153027620231053472) (lf 112156226453544) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6376087631) (lf 137998776573974) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 7453367388276404027404) (lf 3277079) (lf 3277079))) (node (node (lf 10625612834976808796176) (lf 15301640232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1477229061188648968) (lf 8634031084182186917932) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1958119) (lf 1130494776672829472) (lf 1958119) (lf 1958119)) (node (lf 3162443) (lf 999900282681540634) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 104465013801002) (lf 9740205152083120300038)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632368042000) (lf 963875879414054976) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 7453178234893030866952) (lf 974965) (lf 974965))) (node (node (lf 5435957257) (lf 128649974317067) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 9150539909450900865052) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 9150611993433217990732) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754267504860) (lf 8191020978444014092300) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 126450683035688) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1130522262853320712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 720657306655916052) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453062800) (lf 105565330604086) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 9150611975841031946284) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040037) (lf 138002265882660) (lf 2040037) (lf 2040037)) (node (lf 3473749) (lf 101165807829024) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155085) (lf 13422362635) (lf 972874282441506864) (lf 1155085)) (node (lf 16040468655) (lf 7379472334386467536924) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 7822338331533634011208) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 747672310303211528) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 864791188308672523) (lf 10134659219) (lf 10134659219)) (node (lf 3422904347) (lf 9150611967044938924060) (lf 3422904347) (lf 3422904347)) (node (lf 52232909840411) (lf 8486529211176512684116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8191048000041778364428) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1035951066443415559) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430691488) (lf 1130488178797658132) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3457325) (lf 972881983183716374) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 8633977046484216512566) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407546245323) (lf 138000118448170) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408225) (lf 972868784883023908) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p36118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c471c917d01721cb43808767231a0b248cd51d59afa474c70791bd1ba2024c06d919ea337466c18c51d39bc637cc0f18d7d00ee02bc12386d50d8e0a3c1318283048a00948d58dbb00e2474c8e880e11ba246b470e51d3850635f403b8093086645f406781b11c71474613780530172462439683230e020c643b382c90411473e19182c9063146068c08762a39b066409951cb850e0bc28e4c1772361471e14b91210411471642487629afb35f406180af230609f48cd831c9afb02bc6be91c38daa099a8e0c84b0e8d35f66be80af230646f46e880d5231e09f403782470d8e09146f18025005200e48d58dbb02c2021c38f86f90e8a470418e80cb036206b41fc8e391b4638cc07d84ff029d4706057919b23071b541344093815e1b5405e80bf063a0a8c13480af017a02fc18e82a31c1e0c8c8bd80c10176091c36986c7012603a407383f51c6e37441a08d631c66463c16c804f00ea37cc1378223230546fe425872aa37b068c13e91bb86620c72057c0af1c3946e637c91b78eb207028bbc6d322ed46d618e80cf064610cc0df80b9236746143ac51b180f2055a8d7c0bd055146b60d1832f06391bf607d80b90e521cac39686f90dfa1c043ac87470e7a07040a78533026946ae0d49170a35303fc09f51a78e7e20a43b451a5826601648d1c7392303212438940afa34a468c17a80af232e381418e80bd055246028d2c0af232e381413e9180a34702bc8cb8e0506320cb48c0ce0f0492378a465c75b0637212c39a40af815e232c70e82f506360c82465c0af06360c72057c8cb015d0c6e18d828704fa37cc707821f1bc502be47988f1015e465c70286c7017a06c40d681a9034638e46d18dbb01f646048ae51a190ba20c28cdc32d1c39465e3638d8b80f6362a883c07d220d4646382876a91971b1c465431b8d8e2c4418d88cb836206a471c8dbb09fe457218dc6c7162e23348c88e05046608d418d89d70c2e161446488cb162202bc8cb8319063a0b2405f828704fa37cc70782090ece1c04396919b0172035c06e8d7d233f358c8cec04100c1466e8be83e10dd217d48ccc85f103f214440f51979c3a0c8c3638b17119a464470282331192232c057832d1c1e460c71b519585b604fa8c9c76b01721c1439851918d8e362e1418240815f463c6e880af1b7606646d18e1d05b61cde1978318815f463c6e88191015e02a403c815702b605d40ae817701ea362c6be8037010e1c8c380873702310f3e1e78066a31f06440c981951b76368c8c5c079231546360f38208a317041c0ad5189852e461e05c8783230b212439451838d8e039414b87830df21ca405c843522b946066dd8dd1230245f403886c709fe2f3c119814f0e8e1bf439580b901c638da8c0c15d02be05846c58d7d22ff011c04e517d8d8e10ec8aed1271c650c6e18d917b063245746b189ad1c3a0cb470782251bc545768ae8060a2f702f48bcc0bf06410c6e8bc831b0d8638728bcc9dd063613043855177817e03bc8bac3410639457636a867d008a16c2385c6930dca432c35b431b86361b1c8ae870b17c94576369867522b91c461a687108e170c6c2ea8be30d36161c37288610e16205c2da51738dae19fc1c1849aa2e301e40ad50cd888e154a6a1c69321991c4633f867507560eb422384be86371a4c38843198636032418c47118dca216c388883b1a861ae28b7c6c70516193c8b6c0cb063945ae1be87978a52126a387c70f0f2d45a626e86c4a2cf07b40f78688812314b4048470d8e1a21120b6c14902d9459641d871110b6458e34986e6a287450c3cc5161856a0b0a8afc6ab22bb0bdc36247a78f4e456e388885b22ad456623684dd22a5455e34f86e6a2ab11b42959153824e12728a8c329059e453e3d3878f90ba1e3a8a6c5630fb621443ff514b8c5a1b7a41ac8350ce51f7642087dca293043434451478fe2201c3d047e990ba1fa28a2c7e92287217441d514181e20aa289fc1d10afd1f8e25487d910ba1f8a89ec2a70542033a89dc6510dbd44e601280270b3502460e68091031544de141823ca26b1adc899c563226320fc4208800a25f1a7c166512d8032009c1c94f419e82094483e512b81de0182894c6db0a4a07640eb81a3067543be1aa90eea24f01f4220835507f144962dd8688a2470a64890c76310921e0a88fc447035e12f42a5511d8182032c0eb511b87561ab41d4406381da018a88cc8290e7d445e1d591158b76444e2e18688a223031c015510f8d1a16ac886c6d1101a2104429510b88820ea2884c07d0d8e3584883c44307f1441636184f4a207112c0675101820a11da87fc525085943f633b8683097d43ee0d2854aa1f303b403050f781fe04aa0efc525086107660ef80bd03b143d631a86dea1e70f4403250f190921f3a877c07d08820fc22a6cd5b09fe35822a4c54d01961522876c6d1064e213c42887a8a1d719fc874c52d0dbd439e28883df0c32140436887e921cb217442650e3850a0902870c1eb0479437e30c83df0bf1437634586b90b4a436e41e880b90a2202a86cc6d10efe20bc42a50d78cfe435631a90d38a4a1b7a868c51107be141a867c50d0a05433635c86e5219720ec864c85d10b505560878154a18f1a2c26a86bca18b1a2c34c86baa18711bc238802aa1830ab485fc30b060142f6286853308ce140235bc68b0d6d) (ReplayFast.packedGroup 6 0x4a4e8de8daea52349bc3d547098e121f52947c11324f94a360f5828104894a2e13d8214a5131ae4943c6d1107a2144427476f905e1dba942c0190082063c0ac5283817a47aa386c70d0fc14a068988564a4ff0cb418c527d8d020b1293dc6930d7149de3408db8a4e749cc92e868105820b1493b927b23a20cb46d38daf043e47b46d4828b0b82086a93dc681058a49746d98ddd00f204040ac91710246032405e80611aae08846f592798b8a086a93bc2fb0d8e0be4502527590be1fae42887eaa4e70c2c93982ad06061e8c3d9886706460c64708926b025a0bec8ab92718a6219d4363867f149614d429e8a5324e22902939c6c713e149c627084bea4df210441f526d8e6202e2935cdb324d3462c6cd5267a37a460a932cd9924c7462c6d852618d161a4c35d84650a1e20f424287db90a21f6a92fc0ef23d5497636389c2a4b709146fd5259865a36c292bc69d0a6e1b9a92ace23087a38b2919c0790d8e48ca91cc1a9064148ce1218241004a03248b85203833e47228c5c1a72315477603c91dca3f701e401780311aee361c8eec10102f605628eac2ad060545de07491d48e6b1cd442587149b73474416148cd9b5a17c46da415182a24932464c0bd01da45da0a8c15123ba23246f4821f1bb515362a68d489193465c8fd86750d020a2c190815123ba0bc48c591d923d21b4c147831d06820c8c3638b11119a2324919864f019e16cc06881cd03a6480c531854f0a7e05246dc523388661114225814b2312039471a8e2f09fe36da0a5c14b0a8236e28eec28b23f60c840a891970d8e0ba42e0864f042e10cc2258025235647648ed832105d20c741918d9900a237dc70b826d01ca47728fdc28b02a20a3c36380cb035a068c32785d123f547a6136826f1bc9360e225854e82a30a3c0a891ed051626b48f48d8324660b648ca8d4f044a374a8cac043232948ce0a8828f23da47a414591ad241a48a48cb91d90d8e0c641908323019606c432785c11b2637949198df100a209b48ee9237887648da6c1c28b235a1b5c0c48d8305b245ec19082150186006c04e83e11325360e36b81891b7e36a46c1815f132548360d682db064147a614791ed051606a491c51d1820246aa8bfc0bd018645fa1f0c3e123a2359c0af8d6aa3a305a40b08d7e87c336046d281671ad905460a8924d0516465400c91ab135a087c1f051958d8e018403380c10bb6193a1f0c9d3240e369c0a4899282a34954926828b235a465c9158151003246ac8ec83e0a24706b48ca4151a32e05448d591d9249a0a2c8d6922b24aa0f86891924507c1448e6a8822313590f86145826f00a61b1c0f391d10866193c2d9912323f90546926828b235a48ac92a826f03f6014c8cb86c7003e009c92b80bd019606b40d8864f07f216cc0a881a9013a476492291e90d8e2c4458b921f07c248320a8c6810cfe054408f8110a4af49341459238a4ab493414581912471494e6e581951b3948e691c8320a45348a46c681931b1d49460c88dc1032606546d6918b1b29493e029872f0ed202e431f8210a49b0a3c8f6524b846e02e48df8770a4730bd418e47018d8e449c6fe46f980a609c405c872d0e021d9c39486f90f0648e2924c07b05061b1c1208245048e07848e85239a4724632923c8390ecd491610f82231a99490e128824b1ba949063ae923f90721c5a91ec6c7224e356a912c05304464892919c0d1246548ee0738060a4730b2418c8323053948de8938deca46b014405c91e3027548ce06e80d71a9e46746b7523181ca02e23ccc85d0f3148be0658320a45b1b1c893522b81c203746a55229832a06646d247858ee21e1414c52278086018a912c03100b1488e3408675034646b41788320a443212c390521fa30e0a6290ec2c92319439633986d121ca20c290dc6e724331b44872885aa42f43244045215a41e38d28d0c673234220223b2c07300a6079c8fe82370eca212c3b851e1a3c21d9a909c1d10681484602991fca41f111c8f9520d9bda356c8fe80dd2245482e0c9816101720224904c72910921c7a903c6d70082010c0c6470981721c2439952058e5a02e2901c1ad23160c74190832305920a743c186f90e521d8c05c820f029636a2900c4430aa547fe0f08244a3fb079c10551fb8da61a0433a82f106820c628fcc025048947de1418244a3eb47246e151f3897a154a8f8d1271b6947be02c8005026547b636a86d30cb91e164258784a3d7010c03051e98dae062c6b88dd51b5a37046fe8e0304a2058427f8a86a3cf478c05c51dfa3be02e28f2c8390e79478e39e91e190721cb28efc72f223204ca8eec0b90e620a6c382c7050f15476e8ed8db9033a36328edc199033636828ecc07100e636b28ebc0e501ba35728eac07702fe45fa8c2c8490e711bf602886fca2eb016470ec0b9230a1c4a3a4c8290e9135f636980bd01d245d2057c6d50d8e02bc6be807701260a1c70e826303d6091270ec093233638728cfc323037d466e196918f85b20c62049cde31afa024c6f9918f0442467a8c7cde31be6078c02980af048e1b548cd80a9016a06448c78dd1237a383c131828306420c748e9c2c90646471a8cdcde31be6078c0298d7d00ee024c05791d31c1e09f412d8e0500e609cc8ea919b06420b24104876710721cb406784330171466e0578d7d04b63814139807300a6)) (q (ReplayFast.packedGroup 6 0x376c0d88055009e369c03880fb1af604d43c3878b0a6e20e43fc8e0d0e2e1cc4137805f0172113c71a4d899bb6036c02a81910192030c02786c7044238743898717109220e439c875d0f0e07140df8d7b1b5e09bc14b8247049209046d64d7b82ba06c40c880fb02be058409a85371c1a35ec6c4826f052e091c8bf4ddb81620b240d880db032249fc70d8ddb1c3a1c5c41c875d038a157c70b40b180aa06443b4917d1b5e36c419680b0a2fb06443b480db009e4a8c39c884901621c4c70e8dd9065a376a70ec04f044200cc02c46f78dee37aa39fd23f0f0d0836191820d05920c6439f86f79b02375437b80331bb937ce70e805e8def01546d980fb00e206d409681b301b6064406580c3009e1b5c36986c700b61c4c42486f70e72005409a8343094a0fe42a48e230afe0d1470f8de387820ea26eac0c901861b1c0f081e724b536060da812d00aa06cc71283bb1b020ecc06583b71c3e374e1a683a89b0312bc7134d6f838212942aa85488e7f0c8c10682c9063237aa106c32301b601540c880bd0192013c0588da900e24a8c39c873f109220a438f87130e5e083405c8dd3006601641128de7055237cc1238dd51add18ee0178dd4841b48dc6f881b11bd502c602a80b11b4e036c02a81910196032402786c70442078c8d291ef04ee1fe46dd876b041902c60c887690162036c02792a30e722124389863b1aea3764017822100b11da606d822304de469231dc04f03224a8c39f88290ed21ce442487130e3e02c406d80cb01921b1c31d8d81234a016413b80070066378c106c20d0b66193a6c0c0db017a032402782210552091c8be8d8104ee4b228bec0710192030c36381e1000e09146b88dd582c2021a6c0c07103221da406580c90d8e08442d9864f249e378a31dc04f03224a8c39f88290eea1da4397807101b6032c05e80c90d8e079c13980b9042216cc154864f048e08dc95f863b036238b2058c0db032202f4064804f016201c495187390e7e212441487130e5e1da43ba8d81044608846ec92b30552091c6ea81e704e6195411b80b9042218ec6f14d8181b6064406580c9009e1b1c8d2805904de09cc13b80070066376410692b30b66193c70240b181b601540c880c90162469413782731b5e4acc6d640b1a52a01560d480b11bd64abc97185d122fa01522e8c07300ea1c0202ad2af035237ec0d491fb25ca4b6c93481a903220324061804f00aa056401280f502661cfc414872f017209d410b85d11c5901560cf8055233e4b440d4919f25d2057497192db24d2067c0c8804f01721ca43968d81109220e495387590e7a092c09c92e71b854ba61368e06a33f057497181a90322032c064804f0d8e467c9728d81017209d49698e2c9b034b6c934819f0322013c394872d109220e43ac873d026604e407b8d8125cf14dc0e04d819ada47746c052e5833e4b1a8cfc15d255e05140ab819f0322013c03f80d3254e08ac12680b90e5221243ac919ea54f034c96d926903520644065804f010e4a9c3918721076620e4425873d0e5604e405c84a504ea38b42e883aea5c706ac0d48e2aa5bf4b7c970d1271c614b7e06580c90d8e10f49698e38a5b702c40d492db1bd54b762df864ea46f1b1c91b517d887e4b5c8be52db8592032493c52d98abe117296bc0cb01924b5636392d38b82193a968c0db2456370a967c22304423762966c0c901861b1c8c6820923ff47fc6e051a5809e47bc3fc876b0412003c00391a4a3df013c38d874123dd4b2e21f917ca3c3478410752c98caa378a963c0db01be3732058c1a901624b161108ddca587157c8d9c0b923660712934c1a924d14b06363843b224e3672058c19f03520324061804f0d8e47ec6e480db00b21c4c38a884910961ca439092c1016209bc1398e071bf648cc9598245048e35dc012808702ba0562960c1a9033e372406d81ab1c56064402786c7224e388c03a843b0171467e0c880bd01921b541338dbd233e0aa295fc27303ce01cc363872f0ed202e410885b30c76193c8be8e38a57b09f491c51bf802a02e48df86faa5771fe43bb52b985b649fa878c55f21e14ade1fc8e088f6f20e43db52b581fe448a6f9c26b2566379413a8df2a56701dc363825b048137ce32a8df2a413482405c52b18e5602e2878c43701721174878872882331cd408c52af80f620fa956d29106554aae07582a8a55349040df52a7809e034c043805b254b48fc39152a381f604ca950c50d08ce14cc281529f83524a7613e831ca4f71a2c93d5297a2e204040c7528f86220a4c19546bb86160c9a0abcd7f00f21a0435d819f02ae05d4162528d8daa1b1c134826724e309e4122483f8d8e4a3235dd2730d760bd441f525d90be1e6e428879aa32b013c06d8195037e04cc6dcd1e50eb920fe6bf918b24e61a0433a8db905dd1aee6bf918b24e61a0433a86bb05de0bc40d4828706391aee93986c7140a0c2c35d8327051e0bdc530868b1a8618dc8f646bb8d8e292c6bf918b0dae1b4c3d487ab0f62214442087b30f3620fc43383030cca19ac373853124e214d45308a530d7613042bc4d7fa4e6497494b8daf1afe35241118db11b520b646d94d7fa52e4a3c6bf86d30daa010c03080bf232a197294dc04321f14a5e9478d7f24be4a5c6a452998faa1e943935297a4e649746d98db105b236a494ac2211b4d) (q (ReplayFast.packedGroup 6 0x32406580b11ad606c493481af255e1c048e74d6b81624abc6ce87170192032c93480af04ea35ac8cd8df69b3b1c5c0588d6b254e06cc02a92af23b2064402780b9256e466c0d680af00aa02c495791d90322013c05c872b10961f040d986c7257e449c960801101f647f46ce52c1a57e1b1c893805501624abc8ec8191009e02e439688390e7a1cac42587c10e52212438981b31b3248dc25292c123fa384a960c0cb009e0d0c00483a90766016a95fc0b1255e37da95bc72b10961f043a391d903221b1c95b814f002237ec716912723fa388a95bc0bd01861b1c0ae8dfb1c5a3724893815f02c2388c6c38d770be2011c1f383fb013d1cce39980b8836706cc0d181a5252935be6d084ff1b3906ce05880cb01921b1c0d981b124d235bc89392d524a949a6934827525aa38b26b7c05501624abc8ec8191009e02e40d981490e5a20e439e872910921d640d88531032205346b78dc8a4d34abc6fd4e05886a38da380c701087a38128e7c05501624abc8ec8191009e02e439688390e7a03246ca92a3059249e20d9c05501624abc8ec8191009e49a495392b703661c5c057827501721ca4396884910721d6439e8149257e36848e78dcea57f052405892af24d2015495b81b30e2e02bc13a92a723b2064436384ff224e372c37e8d9ca56f06b494a52a78196032436392d525964b7a8aec6c722b94a563638e2b224e13fc71152698e0213fc7014dbd9bf609d47164d6f9b7a35bc91b51cf837e473c951525b892e13d291bc04f026947fe31090e49b7702c49578055119b055c4668dbaa3fb17c41f451ef85920852890d19b1c35375691f87d29ba30de42d84dbd9c5606bc6cd4da7849237ea6c8c729017135ae8f68717a5ae02c231dd2e91bf502c606586c701924b7405881ad0c761bfe71682771bd518ee05881ad1c5a02c40d686ff1c56364405881ad0c761c5c6b58deb259e10fc0c8804f00e202e439488490f0606b406480c30d8e37ec7038241048e0a626b5c0b1035a01546d94717816206b402a87171b6518ee21f8d9100aa1b1c31d81571b5235ac89388cc9ad701540c880cb0192030c02786c7048a4acc01481e11ad6369c037802f044202e46c4cd970e5216cc42487131b1118ee05881a1035a372421f8d910322013c03880b90e2e1ca4424871f016206b403880c901861b1c6fd82412566091c31d8d768e2f364436380b1035a068421f8191009e01c405c872b10961d1c3b887c1224e01c421f81911b9237ac6ea8d411c4613fc2f8823707ce0fa417e82ff0dc21c5a6c8c0b103424b1a6bdc3c7097d02c605880551b1a1bfc6d080c301961b1c0648d7b1b2a091401483f91b3a13fc6c98d9104421b5c3698d9b2446363c6cf857b0abe2d6a6cbd193041535ee05886ff1b424b046c9820d00aa363403881910196032402786c704e635ec6d1864f0b66365c105876b0ff21cc405c80df1b3d365e11186551b2d35ee0588d9304e61bfc6d092c1041a01546c680711a7e0644064804f245a367427f85f10dc20bf417f8d9b2446363c06d80b90e56212c3a387710f8208dc1f383e90e2f18840088349069643940b2814e8dff02c40d781b11b35083606480c30d8e07840f382451b2902c610686ff258a1bfc0588dc9041a04b40648dbd0e2e35ec7088dd100aa44846d9519f8be237ea890c6c7224e388c27f8b289ba301546d980711baa064406480c3009e1b1c1998e0701ba09bc6e88e2d087e462412382411bf6376e1248ddc9ba309bc06580c90d8e193c2d9820b0f13448414e46ff819204b40588dbd0e2e35ec10680552446369437f87891ba209bc1398dc31b82376615291969ba301546d280710322032c06480c3009e1b1c6e3832d1b8603746ec8dd10c9e16cc14e878710721d9c10591fd23fd37666e1843f24921be46e04d7b816204b402a80c91b7a35ec6d992231b4936f60d281b11b9135ee10680b1025a03246bd82211bba488c6de4d7b819204b405887170646083406580c30dae1b5436387891af609bc1398e071bf6091495980291aee0fe4712842d1c46100c27f8b3e9af7375407d80710322032c02786c71c4a037c21b80b90e521cac3968849109620e438986fb0e8e1f043b3820b0b66449c71184ff029e05746bd8343001236261d583b300b935ee05e80c3009e00541f1802d005e0fec04f8d769adb049c250478b90a220cc3394789841a02c409680c90dae1b549118319059248b46e584ff0f1209bc1398dc31b824acc6b68dcd085a100c59f4789809e0644966876b0ff21d0495147179c56488c6e746ff844236f237bc55508b90836058812d019236fc9118dea8163083437b80b10dfe1c5c164927f1bd11c5e10686f7016206c46f880551b52036c0c8804f25461ce44248759038a157c6f746ff8196032436392dd23d902c60d880db00aa064406580c3009e1b1c0588ddb1b121e2c3ae875f107220a437f87170e5e1e246bd8059044607fc0fe8daf1c1a01c407d80b9002a10ec1a192b69af7036c0c8804f000635ec11181ff1c1a02e421d922d1c1135ee6bd8dd8a2fb16cc1d74d7b81b6467a3c5cddb0362036c0c881c50f161ce4424878322fa35ec8cfc26f053945f60d882231af738342af8e0a8f17064406d81c51bb606c402a804f0f16088c6d78e0d01f614dc09a478b8322036c0df81c51b12) (ReplayFast.packedGroup 6 0x449c3b58e0d1c450f9e038804f0802004c13d926901721cac42587c1255e052c36386551a8237ec6c4912707ce388a200c01304f64abc02a8401237a0c848cd8e3305920ba422480af1afb01c40278df704ea02e439688390e7a4a8c6cc46e19b720712200c401088e1d8a200c013255e19546de814b00e2013c36380b90e56212c3e08d411bf6362489384471c4638ac1f3c5f11afa0f9c1a4834b05fe0bf437083ff080243923b1c19b1c55004e02a86810cea004c13e831d06420cb417887631be2195496592149be310cc8f18df29b7f17c46fb47639c064784009827d00aa0c748de814b0dae1b4c8f1857b0ec636fc6f8855f12d644f23b1d1bd233e1d8c32a8d88a3fb1a2c6a151e1a3c2380e009805504fa380a8f0c0c7002609f402a91bd23c21dac8cf51e18026195405780c704fa015418e832d1bd209f402a876b0ec7371c02a827d063a0c8c8f087629b8f015413e831d065a46f46e351e180e2013c13b92c2a35b478405c519f8336064c6e7518d84e64632706c6c700f6467c4ba40139c4a3834009807100aa013c22385530caa129437f91aca3b3212c3e04e0d887210d432a915c8df301ec13c80ce87eb01f41fa4013829601c402786c7002637cc7158deb0336449c71186550dfe362405c87290e561cb4424884b10721c4c3e0873d1afa0d0c00886f907660eec1d48e27094a12d409a8d9a9be71b1c21b843525c1360625a81408e8f013c05c872910921c4c02e80071b2d004e0a58071009e1b1c06380cd086638ac6a0819b224e112471186ff1b1202e4394872b1092212c38f87470ee21f046be80090022004c1a4834b029e0c3c6c08dfb05fe17c411b83e70dc218841ff90e49b031b1c0a682411aee091c201808a9afb47f41f18dfb080605346bb46f9809e0024962805c829736ec3638e0d0df2052c8ec828725a647b20a5cdf302960154706854f0aa638b436b86d324191be66f9814b0a6249546c091ff00e201543638def1c1635f41119127033238bc21e86f9249237fa8ffcd810296015470691e29b03495431b86c71b0247fa92ace0d1b1238e48ecce251be738346f9873123da38340a580550aa6153c6f986d70da609ec8ec91bd241b12bc2bf51d99c1a37cc3988d89087249a48ec4df38296015470686d30daa37cc6c4843923fe478c32e51ff8dfe47628f1c54f0aa61b5c34086750da609f48de831d064215fc19684b105e147660a580551c1a154c2528071009e46b69078d9b01f60664890c0b923c604d26f9ce0d0d8e37cc13592dc9be7383432a86c71c7237cc89384351c4538e6363828b25b937ce0a580551c1a154c038804f1bd6381c111920f095e366c7138199077637ca719c145032648a46e48e3185d20c82716d1bd1c49385e36383f980fa0fe2706c4470295380e18e832d1c2d378613882771bcd377e1db84569b9b01f436383f9069e0fd436a827b019e03ac0ef4dcba4820712398c6c70e6135f690a8d9e8ed71b5c36984470aa6153c06784af01e215fa398c28925a51c06363828525b9052e36391270e02052c06f8e34829b09e4959414b829a1c0471c8e31087a38ac0a58df1224247b20a5c14d0e0238e43988e0300e205143b18e0d0446052c37c476380aa09f46be831c8e6301c402a804f0d8e01ec41f8283232e37c41228321063a091c13b81e105920c8c6f0822104121dac3b187f910921cc43c180b9052e064c70691bd1b9d36ee06d80dd01be389470591bd1b991c0636391270e0136260578e2c9aeb00bc045470189fe0534965819b00e238cc6ba8d891bfa388c143827d0e0247626c4cd7509fe377a380c0db01ba1c046e54d75829a13fc7198d891bfa09d4965819b00e2013c6ba80b901b603746e58e09237a388a6bac14d09fe38cc6c48dfd04ea066c02a804f0e5a20e439e87671c460c8418e82c9235a35d46f64d89829a13fc71992cb033601c48ff8dbb1b1147fe06e80d31c124acc6bc51d99bda38248e7c2230df1377e1418e229b13013c363807b107e09146f6802903c209dc6ef80b9044200cc6c451ad809e46341118e13065a38226ddc0c7029a13fc71992cb033601c402a804f0d8e20fc1228ded03c209dc6ef80b904421cb441c876704120b241908e229b3b088c3c4918c9afb0cb470d4d7585d24a8c6b7471781ba034c6ba40b1816202e2380d1bd1c1105360a4814d0e021c5c6be828b1c5535f66d080551c560c8418e82c9064646546e791ad1c351c5e36391270e2d35ae12481508e2f13fc380814d029201546b78e2305160c8418e82c9064646546e591ad1c251c063808e2b0516483470d4701a52a0a2c02a831d241a13fc36b86d50d8e1c0403e844507ea0fe4067834f054e35f421847019c460a2c9068e1281631cb491f805c80ab02c40d180550367037c71240b1a58e015605880cb01921b1c02a912725aa36ea02ac05501624abc8ec81910196032402781b30e0206840d181a524d24a9c05c872b10961d1c3b887c125aa1c5c36391271bf638b418782ff1a8238ac71185f123fa0f9c00983490696147c37091ff046d1c5e0a780fb1b351c0638b8d6b03621b1c3808d81a24e4952380c7010e2e032406580b11ad606c493481af0366015495791d90322013c36380b90e521cac424884b0e261f0471691271b3637247118d8123fa002402d47018e2e)))) (q (q (ReplayFast.packedGroup 6 0x213441983ff1bf60a14122876b003648ea1ffc5ed0be60bfc368867302ca0ffc23185208f8303b403d86c700c2006c020928d04851dae03d86d50d8e09a4120473d80821ce62ed80648e631cbc05c472d886a48c231dc435017203940718dc282af18ec0ab47179c4a388c36b86d50d8e35dc216818b08061c060b08ace8c77004c6ab868125060b121f0d28307c1055e00981571aad0f9e1e5806482af055c03d86c704f20914077801b00c108ce904808a8367483c6cd415780261b5c3698655119a37ec6ab8e231b1217c470881b302ae0f9c11942e9a41a154a119d295037d055e2238156836703bc19981b303a906fe7158dc90dae1b4c363857b1c4a157c68e41b3a40e01820abce230da61b5c2bd8e2b0d8e13fc7128dc91b12157c2f88d1c8297004c6ab41198026352c0718d5c80d7011403540b5808248ea02ac4ff1c35004e02a81b30296004c143831d06420c8c16482e9016a1c048de9229037e110c41f40b58366004c02a828706420b6493b81b300260154143832105d24abc0a591db0e6236f2009c6c7224e06cc02a86c7016a01e40ad802523ee02d402a918b0c7606cc0098157046602bc6e687172392460c0a881190be2092c6bc411980f201540ad80f5236205740d991d10c76052c0548d851b8e00c408c47178296004c0ab92510be2494a119c1b300aa462c145831d0642488c19182c9037e112c71c41bf80f201540ad80f5236205748c5814b037e46540ce8dce837f363c0cb8da0816b18ec0a580a9016a06cc0098055009e1b1c6d48daf044606fc03d919705060914123831d064207848e941bf8026052c05480b5036601546de8d9d1b59052e9168dbb0366052c02a828706420ba495781bf04661c068f6876b036508ce380807900aa056c07a91b102ba06cc19082c9063a0c8c0098157237a08cc6dc47018026055c1198dac837f06cc0a58055050e0c8416c831d009e1b4c0df80792362056c07a87170682073406784330e5a02e403980750e011cb60d98055050e0c84164804f0e5a20e439e813303660154143832105b2004c932471780f201540ad80f5004a46c40ae81b3050e0c8417482c9063a0c8c957804f237a20fc6dc80c1086601cc8da80b90e72363a0dfc1b302960154143832105b2004c6d8414b83661a0433a814b037e462c38b8721a53e4af419682f0837f037406d81b300264a4c6d2414b8366015434086750d8e06fc135831d06420c8c164872100f2462c8d8815b24460bc40ae802501ea0cb4122814b1b711c860d9805504d60c740098da904de49646d741bf837e06cc00981570e4218f40574721837e10cc71c81b2837f1c840d981bf05061f0403980751bf91f0600981570c7606cc39081bf05060a2c6e680af009e02e439488490e26371c2f891cf1bd906fe03c805502b603d401291b102ba462c0d9804f0d8e0c741909223048a0c8c1648db900e602e4394872d109220e43ac873d037e04cc6c747218c76004c6d78db51b521c8421a8db68e43088c0098db500ea06cc02a804f017249243968dbd1b5a20e41458767243a0c8231dc1b300260154340867504fa0c74190832d24c60bc20d9c6c70f82004c9358db300f201540ad80f5004a06cc38b815700ea1c846f592af1bf618ec2f88d890512376c6f0819d1c561cc622587309bc3013c39c80b89bb710cc3984739809e1cb441c873d23de04ca390c075002649ac6d9807900aa056c0808d87236205740d9871723f6381c912871510961c8439c81951b9238948e48d770806022239cc1b31c0e004c9358db300f201540ad81011b0e1c5c912871310921ce4394826f00ea03d402780b9026a10cc21d84a50aa638aa6d1c43d1c0935f66be8da29b9b38246fa85f11c1d1c5e02a80db01ba47d438b4dc780f201540ad81011bea36149128de48b83170410b41b38026055c36386551b1206cc2f887c0836706cc13c8dfa9b830f0c1d5483f8dae20fa6dec013119936e66ca91951b8136662e282169afb17c46ca483f80f246c40ad8101019e03ac078818e8367004c02a86c71b6637ec03c81b28e03004c02a86c71b6a37f40d9d1f902b5004e00980dd01be382c0d9801301b6371a0d9c1b30025100621987008027004c8f68401107e1bfc6f7483f9afa20fc13680551b323676145832105920c74191804f1b3920fe6cc828b1afa100402a832105920c74191804f0d8e37fc03d883f232e09146f7824703c2088c13791c69b3310047124d7d8802004c70544018d8e10042198439086a457471c87c1a24e388a200c0130da61b5432e84010ed7112471c440188021bfe224873088030154224840103321daa200c401089201c40278deb0e02088c1378dfb1bb6487a200c0131c0d024e37f8de10125052e8f482731bcd004e02a801304f6052c219840125aa4b2c6c4843d1c6a38bc6e6854e880310cc21c84350e6245720a5c01304f601540a584011c5a38ca200c14b002609ec957807100aa013c3e0832105920ba420092d5015e35f46ff440180e2013c6ff84011afb09d405c872d10721cf402792a31b3d1f060a58e248803112471b414b802609ec02a84010296066471991bd0ed71d8c8f98d9a87cf154c906854e8297052c009805504f60c8417482c9233610049578d7d0e6236220a5c401002609ec0a580550d8e0f9c3988d891c56) (ReplayFast.packedGroup 6 0x13c02c405b809e016a02fc04f00bd169e34685a68b531a342d4420980a60822045c06f011508de0398236829f01c40a7408780de021a1f2c07507c9084602982108417014c105420f80a6083a09dc051027504d60288134826f014409b413980a204e2099c05102650f8e03a83e2811301bc04444878d1e121a245c68f091512263478488890b1a3c24246b98d161ae235ec68b0d79120e34784828b571a342d545a38d1a168a2d2c68d0b49208e4208834902f210440b479390821e4a406c8411019201e428884c8f9321443e4477d90a21df23a8c8510ea11efe4248d908f6721243df47b18f661ec23d1c7b30f451e063d987808eaf1ecc3ab4805900e20123f8c8070fe11f9640387e48fc3201c3f047cd900e1f323dec8070f791d564038754903b20bc4114819905e20623e5c82f0f951eee41787ba901f20bc407470790ba1c1a3d2c85d103911ae3d2846a90531e9441647fb8f4a1fea3eac7a50fa91fe63fc882a8fcf20a43f3475f90521d7a37dc84b0df51ed642587b48da32164368484f90ae1b42426c84f0da120de42686d09063215436847d790a61b42339c8370ce51c1e418867288d71f5c23540158e0e0052381c70300291bee37d80148dff036c02786fe9a7b013c0c980dd044600c40af86fe919b014c8c6485b81f601448e6483f8a56456241cc6a922d120ce03d913687e301f41f840a580ee0292050c07701410fce03e83f287ef01f41fb460d8d8e1832122c07b048908f603d823c847f01ec11f424180f609023fbc07b21c1090e03d82428c231b1c308409f80ee027a04ec0770139028e03b80a28c1f1b1c30746138d8e184a305c6c70c15055603c815482a701e40a9415980f2056202ac3d500a918ee03d863a8feb004c91e47c786aa442a3e2c0131ac51f060098d608eff004c6af4777802635723b8c0131ab51dae0098d588ecf004c6a947458026354239ec0131a9d1ce60098d4c8e5f004c6a5472d8026351a395c0131a891ca60098d488e43004c69e46ffa55201622b9c1a12351102e2cb802a881320bc3bf434981d201dc04f809d03ae0d240ea43ff8dea434a1f4c1a1027d0f8631a826286970f2c03343498dea435217fc3c500cd083631a8426837f1f3c22d414d8ae215cc36f40b9834a154a057c62904c9015604686810cea01548c5872080ab023405c83191bb202e402a808d24fe17cc020917b07cd01560578d7f011a09f405c8321036249fc8de86d70d8e062c0a6805507c22bba02ac08d064206c402a414d8026153417f40af811a02e493f86551b7e02ba05cc14d017203bc34091eb0585056e3d287c6829b17cc05cc2c9011a46f413e8075065a4ae418e9229018602f40d8815b029a023413e832d063a02f405c919d011a09f4196831d017a470c15440b985920834046827d065a0c740d880bd237a4ae491481bf00ea004c6a78d611aa210ec13981e70552091c11b80b90ee10bfe0098d4b1afe1b5c363818b1a8a0584577420d82b6023413e832d063a06c405e80c3237a4ae49148075041a05360a691970c76091c00d8061002635246a5854d1a9a351407d803902c20354043814f0e3e21243a2420d811a09f4196831d017a0834154919d2385083600986fe82b7023413e832d063a06c406580bd237a4ae491481bf051e01d43638d931b1a363c69f820d1b4235bc21d82a9048e056c6ca83ff04e631ac11b830b0ee61ddc17f832710721fe43d487670f8a214410883e910661a6c1a4834b0ce5056e04692b904fa0cb418e81b11b1a35bc69f91bd1b1e0a3c36b814d031635a40b0815b15562b1c185840b081243b21ffc0750d8e36546be82730c9e367c2d980e3232608420adc6d70daa10b2046c08d00f2004c1ff819f02b6006487c8d5687ff023400983ff1aad17b607080750e5a15848dc872887ff1cac2f686d700c248ec05e83fe8e57040494191708e2f03dc09946ff9aa219542f88d628c771b1c93845f3802635522f6c04300f21b5c94243ff831e46c20dfc05100a6364a046c08d255e06fc37f88cc837f02340df83ff1c0e004c6ab80ed255e37ec71186d70daa01846ee82630086010490380450492361c6bb85ed1c3d0ffe00983ff1aad17b62178167080e2a021ffc0f104f60ffc00d82170bb601a2290c1a1019d0ffe0788060837f06fc8f686ff011906fe711808d255e37ec32a8d890be2004c6ab80ef1b921b5c36986d50d8e389438b804100ca0f4c1e88e270afe109c70f856107fa335a0d9c01d075502e6425872b023202e2046c08d1b65055e03d90e2811b055c36986d51c46023432e8deb1c0e06fc0d28e251bba112c03883ff033206ca1ffc21f03c6039421a826f00a61b1c3968d970e5216cc424864f0f060a146d38298837f37ac71584ff1c0e004c6ab8ddd043e1f047038ddd0daa37ec1318249162102360ab8e2323da38446f5808d037d0c96142864e811b112c7038dc901c2064c369833f1bd609bc02980131aae01c43638e250c761ca4424871f064a032405e864f0e7a1ce46bb802d02c2100c046876b24850c9636b86810cea1b4c2a785530afe138425882f305f506fe6e4819300e2381c070805304de38ac21d80b90e5e20a43fb872910921fd427f86370da60cfc0098d571a821b5c3638e250af606fc2af896b18ca150c192869d0dca216c42f885d10a2)) (q (ReplayFast.packedGroup 6 0x186c30f92dc9ce33ff47388223201d4bb61ef8500a5d7119424252e9803e005c095505d84620f7c82e52e78b0a08c4972c3df0bf53e8e1288fa89f3701dc03d80791dda3e641258f9a9b57396c1108fa29ad301ec03c83071b5635a2971c62f04c91e7e40e879ea5c320c440785a29eab01dc03d80791de23e440b48f54a433486437252df861a4af296ec94f1b1e252a96cc14912e94b1e308868505893d6603b80791e133c247ac4f678d324b62784d2c71ece059c7844f958f361e427accf591f294b6e03b80791f263bd40b48f56a5b30b3c35b92d78e1e211a969c07d00f6186c30f92d312254b5629a8502a54b00bc02d92a510554b4e6c78910a5a325742688982a59f1c3424252cd8d521b12965c01f018604fa7e3cfc70fad47368e68482a5931a2c7134f599eb205a477b52c782be058476a4f0f82ce3c3a962c28103d6085a961c04901412cd65a88b3d06ca2cd2960c447222d4afe30d8639100e217c94a52bd8c3608c441b879906014ae636992b783e207cc34452b3a17a132c29987eb0ffe15926e0c34d1b814aa6078833305514a9e07d9120a54701d421d87bea53f06a40a952958d361b92949c0f1250f068c067509581e20694067508fa11e0edc84a528588920eba93bc279047e188c3055275a1b61ae2938c3110651454e23691528b5316142d4526b88060ff476b4f4da4ea140a169c0e91db50b2e165866b05a5371e6e38f4d087a3d12934c02f080602227c3c3bb076e3e1a6e3c4351b8d499613e82a8810f4a940435263900a213a92cc07b0506033a92ad12721de494e313860c8e6b0a1c10a44818772120439a805aa4a303dc07d8ec68e6b1cd408d524f821a45c2890c051224149262c992438d5e1a2291ec5b10c6218cc052523b819a030410b801b00c948e62579237888e0eba8f1c44123c5479e0ca91e7027148c60d48283062d48a626c84df0725097e12f80eb0141432e86290cb0dcd489613e8320a4474324371521d8b06169290ac46309861212907c565100a2192906c7dd10c1482e37786dea40f148c36f51ff8a46386a8fdc523093547e61528340a3ef0df425151f58202054a8f9c6750dbd46de30e91b6a3df0c2c18251e98c461b7a8f1c3550755478631786de873720344104391872200741cd51db8dd61b7a8e9c049083e0d3c1c951cf8d0a16c28e6c7e1109d472637686dea38f14d42868564a38720f493d4e1d8c2e38728dcc7db1016168c3368482a36f0da420b51b58a7a14228d6c62b0dbd467e35882eea33b11b424f51958dea15d28c9c6c7226d4636378857ea30320c440e85faa2d311b424e477b8f4a1dea8aec83d0d7945661c485b0a29f13042ba51378de21b7a894c58b0c15442e37a81d10679440e3aa884ea1c714d42824e1f9c3e2002870c8450d6d3f1e3ee84849f030a0c18e4f75907a1ada7a5c6f30dbd38e693784850cd21ada71bc3891ad938d62c7858d0055389628c8e249c1f143c7074e33a5220ca2717c1cf0392033a716d26f218938ae09382c49c4f4a1c35b4e1d80ea01cc70e4e2580e201bc18981bb02dd388e95087ed1c3f49bc35b4e1d8b0a17ea70dc6f50dbd0c2615683089c1f11942834e0d850648e2705c07701d2033a048c52d0122033c03b818a9bc70d346f14e098092027a703c3f507f20d3c0ef4e059c0e06647024e079eea06747e34e0583363e020aac447033e12dc0aa81cf0a95380e2c8860a9bff149c0c74dfb8082027a6fbc1a7020e054a2bec635085d15de2be86db0aed37d608681529be703bc6f8c04521e537be0d3813e9bdb04040cf817502a5361e1a684bd1b0d173606c803b0822022a205c5990815171e0138103020a0ec42e385cd0d1137ae29586de9bcf0d641ab86889bcb1494213433986721b7a6f0c8230fda14026efc3350dbd377605e83169bb7078c70e91810411376615a82c09b9f0f240324dcd8de60cf26e4c4470761371e21c8f4a9b8710dc3df4dbf835a033a6dec02f076e104402d8dbba54a02226dcc3bb00b636de38e87d508b936d60d7813e9b67196c36f4db18c4e18426d7d14f064d36b619683169b1f188c6c74da9a30a46da6d3c01700c1356e13981e700e6014c90292471ab5369606481d49b4314a436f4d9f8c5e099a6c8c1b11b21367609581030581366e2c886109b2f136c236916a9b2b0d441cb46ff805e058437f4d938a361b426c8c28b2205363e2c586109b1b188c3084d87888e0ea21a5c0190695361620880889aff14a424e4d7d872e18c487f4d778b7e0ec2381d1190e0535d607481d49adf02fc05e831c9ad31e6441b4d63869a0e4a6b0c0290729357e1dd805e9abb1efc8db4d5b8412356616483169aaf48fc02e4d558892354e1a683aa9a8f351c09f41bf8f7e06fa6a8c7b10da1353e145831c9a9b189c36f4d4b83ce1e161368785046d352688685a89a8f04241614d458766445a6a0c19302be00c437f4d3f869a0e5a1a9c6d10f620ca21a8c35306a21a2242ec19b0f7d216602c91a310b5215e145831e90ab213c402856290a71c6c382829c8693011c0bf83488dfb066c37e423380de08ca428c0531b2d213602991ac909709dc927484981aa482a420c0df1bbd20d621b92d8905f14b48944717832a1c5a416c195246d1da60ca8768905701bc6ba476584e61d922a6c0130a990176027805c80b3) (q (ReplayFast.packedGroup 6 0x231434588d912ba258c28f8e391275258e15692de92bb08c430d82ad061a01dc00f801700f614746b48f1d02ce04ac7b6494f8c4e3d2a46cc87707b202044a588d7118a01dc03c88d912ba258c49d80851dea05244aa48d990ee0f64040894b11ae231403b807912fa38e44a7808511b23bd24bec87707b2252c46b88c50a3a258c31182ad0d320c34345807d00f6183c30886370b0225f4310921892c701f403b8962918b231445949638c4e10b2462cfa30de6231471c88ae918b0ab4345851b23d24b7c46248d790ee235c156868b0a164b7a46bc87707b202044a589630a4a1b744c4894f11b2235a4c4c08100fa01ec3088685058125f67fe893b21ca11944a049638a161b741568699061a1a2c03e807b117e255c4b58465029225644c18d8f0c2225f42c0861f21c92566156830d0c364b724a5c869112119ce33988898fc2120a1ecc87707b2252c444493580fa01ec49a494b91a621b249ac61b0c3e23146c788c2911321e449a88890a2a14344aa488991121344186868b00fa01dc862883d100e18543108ffd126f14b4216493590f222cc28a84d1055a0c34345807d00f64b7c4628d8f1186187c71648cf8c423ff21ecc879010221dc467868b0a320c341ec861f0da21e8c1568303029222321ecc6990a321554186868b00fa01dc03d80791312201c41e86b709821354265893707b2363c4ac893512c611b44b7916b0292252c0428ef4926f0ab428c92de87b313040ae807700f24b444b3893708da23648b583d91de9262603e807700f61854310861b1ffa26246c7895d0a520e2421749898aaa031c061807912de153c0a485351f7d233e28c8877061a1a2c040807d00f6134446788790d321adc41e883b100e432430a861b0c3e2624307898d8c6e1b92467c4d10a320574467830d0d16263496992f6931b0314010821500fa01ec6c7830d0d1601e4862883d100e186c2ea898d11b2080c7d248cf8a321344186868b1d12201c41e90c5119d3a2603e807b1b1e186c4704e6d9eca3d5c0b08ed291af01f403b80791dea3eec2018fbc8103020446b4e398c5a4b62713c6d10f46475247dc07d00f6187430c88f91b1e23ea46bc8d710ed36ae28f85131281369e03b807b0c66099a488c4e50935235e03b807b054a4b8a46ac6dd04c9234e03b8079114714ac44fc127031921a603b807911a917be2638e2687bb148c26c916887b302144a740919ebe0584765408185f2227c03b807b00f2024404083d90bde21a445183dd1e0a4ba429488d711a6236e0a480851de10f76451832f12220f72434c869018a008410a80bb002e01ec7fc8da72002088c46d8e6c9b4f01ec196900490d30314010821500f6369c4348e77044a40ac196902e90d301ec1108869065a3a226d3c0bb1b4d236e2f080648bdf0f6404082f9113e02440628021042a02ec00b807b00f238e42f788db11863c44030896f029236aa2f7c5ef10e53c4603d80791f324b1c19790048bdf187c03d807d0dba183c36d830d00f207e47cc9007201623642f785a510261e0412a8ef3851e197271cc2f9113e350e34586371a850f6604086dd05f2227c04880c5048e01f403d823107b20cb49548e390caa183a738cef7049a3e7a71cc50b061a1a2c46288d91eb2044c9748529129e188404286d10eae05c21ecc0810db603140618f5500ee0cbc041408185f2227c0408333065e0f6477983dd80f601e47d643d9802e43e4197833301220314010821500f60f641ee8e3910d239dc112902a9c73228c488c14911ad21a6110821f1d090f7603d900487b30cbc199807701073c4c12682491e55020696582f9113e02447d1900f1ce23e6c7d480c50042085403e807700da01ec37986df0c5a18ac46c89111c72400496390071e223fe47e78f7904de22a443488a3115e0f641ee80810106065407d81fd237d403e7388fa900f60cd419686df0c5624448028e3983f221ca488c0c50042085448888c31c723c127d4cf9b046223627cdc6f323d139c67d482311ce23bce7798f9a9ce301dc03c83350dbe18b4311862b129e23144708e7113113ea603b807b00f23bc47cc82511f520cb47d64ef380ee01e412682491de53c4e789824b201d4b761188d68a5b301f403b842c9ec716142d24f5586420cfa782c07b1eaa3c140b081671ec53c167aa807700f63b3c0af8f04a58f01dc03d8f1102c23f3a7d1c0c5018601f4190808c9ce302140fc8eec9c7302ec8f5862d022601f403d8e39065a18ac311894b12de41744c44e398c5a188c03b80791c7208c446288e1129e23640428f9b1dde088471e4e39855a0c3418087a10eaa18ac461896f061a01ec03c8513029205c47d18f9a91b34b64462409180ee01e404888d58a4e07440c540918176005c03080c50042085418680c7018601f403b8079258e22142968091031a0ccc19783370226049c04686df0c2a18c446a8e3911b239c44be48d5818a008410a88d512b239c60fc8e709c73145471c52c7861a1a2c03b80790c424b7497886dd0a5622249778187065e4b1c97984d125ef1f5c97ad26f0d794bce03e807b12d641744c152c780fa01ec96352ef82264bba978d2dd0c420c3403b8079031a044c093888925df38e44484e2d9c5a1f5a71cc68b09a2213c3eb87e11c714b7603b80790a16146c28b818d024e255a7fec07d00f6) (ReplayFast.packedGroup 6 0x27a08ec1350e760c6c08e4fbd8baa0e5a7d6c50f08ca120a4b1c1e312c53ea60ca80e122413c6603780751e313e8e23b86889dfb05a40af8efc9f3f19e434382f29f3b426c84985f120b51f962958392895312a43f290e09f0b05a47c24f9980e6079c37d4f8581aa02227bcc6b105e53db634184a09eb314c47954f57a1d614b42504f3984a2022a795c6f10af53c4e11890c08e1b1c3435e4f118d2e1ada782c0dd044609bc3df91210e26001402c4ee983ce2142772c2732421376e1108dda9dc7459493d4e89a48e082a4b1c21f12c535ae6b587449ce301543b84e4d9d72101c7264e578a1e4baa729c2212031394635b9223107538fe2c286170b49212603888489c7b160c2d14e39a04a08848254e318a5245a2716c6930dc5385631a809b086135b62958d6c9b3706649534d7d9afa394c71d81611ca135f66be8e3f02ce395a6bec16902be38f2445c61f111535a6286921a9aaf18cc36f498b88c6120a4c4c21f04423a6a09dc211234e04ea4c2d15713070c9c4bec7b110cd25d61118221201925c63198967a39e0b021e9c3d300d1258e137885092c306648a8495f8d061a1c0fa495d83c609dc105495988ae255e6ab87d2920f010448343cf808a0f3a3e1c7b70f85253e88883aa929711241d54947819603040ee4939850e38c249ac0c1017e193a499c34f07e124b68b382149253066407d813a922701440ce926c921b0d74344490781ce0192481c2370ef220a432148ef831637fc08091708c071a24222860306ba0fca476c831103a17d2474c81d0fdd238e0a082f291b3085c01080ce918b20f440585a2916f11b4459c6b10d11223630e888c915b010c03348a986ce228e2c285a2913f149c2bd488d86ca168a442c1a324b121e61b391b890ef1b740c58189008e02823e6c7cd102121b615c812105890e1e28685350a01099631a809b04c90dd61ba83870055215630f831103f20a4c12c471780920292381c07d00f6366a2f7c6390b6d093e81690390be24102116d02d1e2e09347fd406d845a01b443b886910da020437a811710d2031c0618079111a05242f786c5049e154c7df8703046214f44b3470380f601e47d545ef80f201dc77a8085003e005c27384eb02564b6c2b8888500fa01dc01180171afa10a2127c07d00f619dc6c6406d845a21a4036808111fa231c46b824e8a97149437a8d4c849f01dc03c8951010a17bc4bb422d80da08b47d1808110f20ab4127854b12ee23f403b80790e06228c463470392a201dc03c80850bdf052477a454b930a14a42a5894f131d152e4bb850d11fa186c118852912ee0c3403b80791ad2052444f88c6849f01b4116895f049e261428a88fd10f20314061807d00ee01ec03c862d085a14b44bb88c7029225644c78d8f13160c8447181f91ce240121ccc5150d1e258a127c06d045a020412785e111c625444af88fd0046005c4c5839906d20cc60fc9014849f25444af89850046005c1278938845b020403b8023002e1bbc38188c50e2e0cc442a92cd115213042f78393045a255c499896b128e143c232836309063ccc3ec87e90a020f66201908c845b0204377885511521c0c46287170662008c00b92cd0bde0e4c1ec830d11da23a411688ea87b30204377885511521c0c46287170662008c00b92cd0bde0e4c2608fa3115a152c11688eb1ffa0f644a0454b91d224b42a583d988ca0f62456c8ed1252255449d854b08a214342b187ff1c2a201a445c1f90b552156381888a8a97185487488ce87b31454347807700f20f6442781b50fc2061c089848486631bbc06380c300ee01ec03c852b1072062c477854b1e72416c1259089066241ca38bc8c50e060204377885510721c5c45b4855918a1c0c377808111b2229c45f88b7061a4b3445484c11166145434788a7126a2154456807d00ee008c00b8451115e177c31683970855236606280c30176007c00b81d702560c847ac4717818e030c03c89610a961c5a462c70301022314377801f002e2364479c12b058d236641c888a918b231446c852d0a56142c04085d911e5240630c92e691e70314061807d06424214480890311e625544b8830d0d1e4afa481c3df0a6a251a480c9830a6a25d2462c8d90dba020437780c5018601f403d860f0caa231246cc6ef1f461b7c04080c501861964462c321067522a627192cc90d721ac77483fd1dc921ae20184071f091bfe0c986fe8bdf14b42f74703894a020406380c50186152c190870321111c5e0a48fbe8e0714dc29e896a8bdf01f403b85ef079a10a22f7c07d00ee008c00b85df072e10a21edc68705850f669318564849f0e4c116c45106c6423208bc4e1259901b60408fa3259621dc1ec894b049e22a448688c500da241a08ac6970bdd01b6481851d25a621ac186868b00ee01b403d807902921b4441b87570fd2383c46b8901010a0f6c7788ee302e205bc1168117022a1c0c38b48d78a4a38e2462c6f50a46241c0a4807700f601e47d58ef5046202144898d4d1201093e7d1808110ee0f644a588c511ae236412791ff12d5093e345807700f601e42898149055a0c347d58ef5049e1b443d1830291b321dc1ec80811296231446b82ad061a01dc03c8615111a144c0a48d691dea09347ce48d7917e22ec29189350d320c343458e39115e144494448c590ee0f64040894b11ae))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc24d50a3899613545064feb9422133451d4fe79fce428c2b08fea9fcf15742ad8fe69fd33fa4850855f21494fe635b8bed8d321a5c5f653f783ba062a9fac5170a1a287a60dc189031a03a40ee48cb8d2e1a6460d411b8236232c0e053f3906e1fa486853f1a222030c2a753efa7de186430d8bb2a7df2f943108ce2a7db2f3c3108ccea7d718ac8ed498393061b929f4c46d09ba126a27bd27b262220ec86484f70dc54f9e29b84cb1ca14f960da8188a7c714542868cf2a7c30d3c1fb53df808e02729eec5170a1a333a9edc5190a1a2bba57ecafd0c3e2a3a9a8c53526a14f6628b850d19954f5e35785950d114f5602380eb01394f4e29e85351a254f469e88d1f0a262be29e8c50d0a322bc29e7c4510ac54f369e68c490a2231929e6c50d0a2e311a9e5ccd30a2234629e4c50d14dd4f1e30d8bcaa78b2aac2868aac9a1f14f468753c389360d7c9d453c1a1b61ada9dfc34f277b012c1ca52dda5ba4dea9ddc68b25ed4ee63568688a76f185c30d8a8aa71b185c9c653b5a76a2b4428b8af8a76b147c28c8cd8a76703844b147a78f4e0ca2579caf30a2e146456553b18a3e29c2579ccd30a3e2bca410c821102e16da9d7c29321d9466631c937b23324a529d6d39f047d4eae5db850d17714c56317931495af4eac286851315ad4eae676851915a93bce31b8ef2a26744cc35e53a98c2e49d445153a78c3e201a9d2c367115222264448810a72f14749cb53a38a1e146c66553a1a6ee0fd29cfc58f0b614e7628785151a394e6e30e836923994e66267836709054e5e287851515d14e5640687aa8dc718e434d86e2a72711948e6539186d246e286ec1f921b94e3e287851b0a2a33229c6c61b17254e2e2928574a713258c76647e18fc220429c3c51b10614e162c1869521b936960788da50551473634791cca70701fc0b9538189a643129bfc6950d714df631b865c921b0d6c48653798c2e4de29bbc0cd01824dda9bdc5870c7217d266eccdd0c3e18745d84cdd97ba188466e53798c3618645d6537785524daa9bac5b10bc20e4a564cac926ea2b0c28b8ad6a6eb146428f8cb89593146c28a851d15914dce0dd8352a6e30a3c131536f8c32185c66947e18fc2122a9b6d1b922b94dae222865ca6d301fc13453678c3a23129b2c35507ed4d8e30b8806a6c344342d2535f85161972476c5850c2e23b29aec4cd14254ce605f80c126714d6e0dd8a4ea6b3052455f53578d3a14f490d535589aa284a18fc0cb063d4d4e0dd89a89c3f387c2b253518a6e3422183d147060d4d3e0128027048a03341fc534d8192032c99c534b83520c729a4c6391a414d1e0a2818aa68b0dfc70a534388e600aa956d2ad0d6d4d0634f86e4a67f199c35b533d86ba0fe299dd1471c1d4bc63f08810a303111414293388cc3460433086630bf623a42835181906e46043f492f0a673091499bc02907f14cd698b8860a5bb1a4c96e8820a66706ec0b95331843e16da997c5350a6e3392646c4cb09aa3232996c465070d451623283870d264512880d1010d114cae23a86889a2314f468853298a6a3b8a993cd350a6a34aa847d08f1d4d1ff63f487fca28b451435c532581920772898d1310d7945968b286b68bfb161c31c85fca64714dc2b2532189d615d298fc79d055a208a98ec1bb263738cc8625319871a16c298bd26f24f54c561529072a6270e342185311900e470a8f3c05123cd4c0e3469302a61f07ac1408244a61b02fc05e8245004a054a64ec4cf09a2130c64e530b899e130c5065309899628aa983d1d5260b497437253038c2e16148c0495981be2562477c52711dd432e34f90caa1d7037c875530181da01a21a4c6d506914bfe072829ca5fb036c0e045c78892171a0b6c30f02d93ce601c8f389f33014c7cc48a98c2e22a26c2c0d91b094a4e13e9292a36b119c8da50e38a1a438a6dec0d91b7920d607188349223148c48842d583da0b5282dc43520b540960d59024a5f706ac0a94f85806e3e1270ac52d1c2947e637991f8a5f306840a045a98c2e16a249cc1ad1271215e0d88856a42b145490a4def820e37ba415c0d3105544260099108a3e301c4363807523e14bce0ac80270d8e46c406583f903520232894c62522514bbe0d5902a822f1bb408b48fb8c4223ea3fbc2810fed0976300842304ba4bbc050801b003a08fc06683f2a5e319b428352ef817e030411f802907e54ba614280cea5cf111c2578de2a5bf13942ba52dda4de1ae296dc1d1113d4b4e26d849aa5a31df412b52cb83f2187c90e52c784f6086a16ac2d50431402e199900aa553112c953c1b10a9d3e5e185830f15512b1e287851d0a362b1a787c99d1332134c4d54efd9dfa3c3c7cb52638a461272911ca2d0a262672908c0f10aed47fe35886af0759454635884bd05e143de1b483671665021e0178086a19b12dc86650eb8776158422e4dfb81ce37ea872c04321ed43860d591f4a137036421c823282db144c0b650938d120d44842c595005539463498e50a0e71bcc32e505b868a0ff41f1502f8b7e252a043c0d3010e0162815c10f22e14096221854ea033041c891500f8c4e165c1f7860aa01b18bc154500b81e207540ee82a9200f149c37891e0a003012404e4ffd80d2019c060801d07513fe630e85a2918b1a542c188c50d713f3e296818e9f7f14a4250431b82ee) (ReplayFast.packedGroup 6 0x4f34243830d28164bdaa5ed4b105c652f464882e3296216b40248077260a13d408f901b05f60afc1a694dea97b0c448e98d8f0d1649ec42387b1297a524c30d93111dc6344c2ab89bca9c30d344a754bd8b5a01244838077260a13d4089811f20361dfc17d82bf297a537e01581f505b2536aa5ed27b107a1f6c1af837906a23b8c358938f297953761a694caa963474c2d682e3048e01243158e6f00520e4c2968f7f2252090406683aa9cdf18ac1218859225125d6a588e6f12ea3fea7f5d0a31fd5536e83c902104924182a6cc2f129af042c344501ba0e2406c1249058a97b122c67342e3920e52f402482e301d6028420f82a904f639c4315865b21d1533e358932a90b31844324823c8fcb047c01542e3809201dc17194c123a50b8ea6787e50b5a52f402480770c565304171852d06f23dfc32e86f110b25356a3d94cb856e0ae401548598092241c03b82c9056a376498284f5299a047c0bd802b03ea0b7c16c885885c74b0c05f80bd126a0c7432e86f105c6532aa60c37b2981532e17d84f5299a421a171d2c3017e02f418e808d120e0b246ec930502f6049c92d94cd29660b8c42c4fc58576532a7bfc653298e1b7a42cd02121423abc83c8fc51efe0394019822510b1534e5d18bd9099e2f02a68c0cb0755533e3f294bd048203346e047e58b5a52f431586c722521844329864921d21f92a66d495192152de5ec853517a11f9611e802900921f92a58d4b1296d532e15e802aa9930a2410b54c7a2de0232a62ca0b09a22842782c0531e0952fe28b94bea97b52f4a61c37b009201dca60c127297152fe2288566a97b012404d8d62a65f14dc6864ce7a65e339aa5dc30b0dce497418254b990da0b1415b802a8fbf18643ef54b1844a087c73c54a186164c6aa1ec127058d1f963f286dea553528450351378d6211d415e86889ef3149c89b4c51a71e314463a454fa552153c2a481af1ef14c1616382c5056a0bea1ecc3d92115317e04d8936890f317c2434ced86164c141824c9d993a310462e84cf18e9327664e84d309a230ea628d4b118a1339e673853d19d9504ea1e8a450a7a28ea985d30b282552de81889751d2552ce02594b3072552d60c186dea9670ad41a854b198da14d463a54af8f262182a56c5272391040e08181050d1115f6296857ca95745c40c354a9a8820fc2a53c2ad294b080c8974c5198a231b462e914d1881429e22890a6a9472dac1018d329c5f14449ab48ef9c5e033c04788eea14f0d8c26790a6a66b4cd471654a193f2131c4fd549f945a131c51c549d8d264ea2a4dc6930d1a4ea423f9310a93328d42638a40898b131451b43eb87d643faa4bc42d07d7381c1f59106a92b273c26989caa92728d42698a16a923134c515548f86ce50da80ec4650a1e505a262ca19098a290a80bc585111917ee11483d50bf5377605f8ddca007400c80e85f1202d52361a683ac8beb16142fa548b824e513a7b1c6931ec55226298915698bf11942318c5ea90f137c8c65485a532116aa41c5310aed3d067a09022a903149ca1d547f89d64632a3ec5111435505ea0b8836a86b50d412c547b85f60b02a3cc2f9067951de4be86e4a8eb03042a9547386ca222aa38c50f1a3151be2ed87c6a1a314ac24e48e991d24342a36c4cb147951ae2688a30a8d3144466b53f38a224fcaa33c6ad0d1242162c99084a8cb18b41be8426a7af4f5c01554638d324372a30c3770941517e33885029ec7185c0fc8f62a1bb161430b90dca2cb1a4c8b2545d8a2a2d3297ad25725ea2182a01c3112805516e30b8f629c47132c7115459899628e2a2bc5a907be20243f48504a8ab136c8b454538a6a2932967d29908ad436e96786bc9ec71adc86d8f62a8a3131c51d544f85f60b0a6a8c3111aa249c2a26c36906ce3212a22c2f728893d3634e84670a7a3d34373544b8a7a455aa24cb410a222d6aa23c4dd22d1483e90786e6a88b049c161544386d250daa20c52d287550fe28a93aaa87b14d429b8a38a87718b48ed54398b0a17daa1bd10d114550d63c08812a86714542868ceea86314542868c8ea85f03b40c7542d840616daa15c127031d50a6014847699bb4de466e5427971e07e459452f186d23eb497885aaa84b044c2608484a84712fca10c4470a9d504ea098a0aa83f14c47715415a82a2842711c6971c45507622183f4a5bb11cc34444f789ee4b72a0dc3d506be109aa0cc2f722c1505e3f48502a82b131451d5413899228aaa08c123058945361b18451099e45347d647ed8fda1f747d65409a81201240c6540385262612374c80710be1ba29f2c14527c94e3e9c794028fbf11941ef84cf06c6114424184130f961f7a9c9c3632725503e1b18faca81b114489a540ba816188430c8bbea81732fc30d8ba4a81306240c680e90141501e23290d0a80b006c0148392a807500c28b850d196d500e65c851119d9490e2c49242a7db4fb430c861b17514b5623292d4a803500430c861b1755500666b862117ad4c4e26884d31421025e2968631012e4c4a9ffc70d090d3f3e28a850f1a3d327664e8c569a270a4c1934c9d89aa30da64cc113036a3f3a64bc5150a1e3192648ca551432133c51b4c8d992232746468c969923324464c8d12a7fb143467a4c9199ce33f42668c909933131c2698c989a2732ac2628d12992f33ac2648c96a7f7)) (q (ReplayFast.packedGroup 6 0x34ee6b18393069e34ea6b1cd630096504416382b5220a0c6479e4cd9834635bc0ee4cc199b233f428b8cc099b3145428d8cd8974718ac5d14f2f8c5610b2737c62b0b62012c7974d73831a063c5dcc19f22e1025e04b8b55011e18ac21685d5201235cc049808f0c5639bc34282b7056a16c4121831906be2ee4041c08320a23c7c12890049cdf18ac04985d516aa025c8048d73011e504427a82c5058222b417d8d6b1cde16c42c693cd00f2408605d80c327ed39be089835f29661ac435e883d0fb64e3c5dc85490916339c7374097a04218ac8298685056e0ae42d880970e21414e810900901262d54047862b058a047c218834f07f2032c4a3917103154086804862b29d540262ea90088e2301f4388500996aa18ac36386df0ca6478c8944f3da04241e41288f3c9e5f18aca5b93749e2b3c548298f2f049a404278acf15049209447924f159e2a092c8044f4f845247ba737d0271e9e09448404bb98d7a20ec864883d0fb63b8c5dc8bcd29c64a525dccfad0a6a2ee26b5c767011a35ac39c4db38a2a159a6b9cb550126023c3158d7324ca3804737808d1b65500685a818aa64b02ec06282a8a16b03c40ee4e6f8c56196c36f8e1707ea0de42184e3784f20902700c0cd1c6d375e13c827f0c1935ce5aa8d638d8e18ac6d94d3d84f208f25aac5d501261b6c2938d3d1ac618ac5aa89470cba24d4992864e9ac7149c5aa809301e246bc0ee4d3d8a5a14ac36d8093216a162c3158d3b1a5616c2682c04500cd2d566b1852b0126023c2ea8d3d1a0a14ac2938c9d0a5a142c6eb94d327de2d546b94dd7a4f6211c3d8868b1dc6537c2ae940106164c42682c5270a5a14ac2858d051cdd35ce188832721da1ea43328dd71ae61e6c12683009a0b149c296852b0a1647f47718d050a6a38029f6c2fb210d41a68348f3104a2404a97bc2b9295546be06491ae9ac714ac296862b25ee259c163804b1ac54bde047809327da0aa405d80bd25ed4fb604780c501924bde97b82bf024614ac315852d279a16346b185b0a79b18aca589374a5ef061c92782c4a4cb35bc93250b58b1618ac2d88655225218341a7827907e238de06082a88127023c31586f30126149c0e890b481271bcc047862b012614ac36f8e37257b0a948c14e378de618ac29586df0d8e19fc85a81cd00d21cac95e876702a2023471b93cc82a3465c0a8824b0e894af68de814a9b0b00ec6c250b58dbe19f464685b0a0c3449c0464e6f94aa1f7e5308a4d146e28643ef8a289c03292c31c8a489a6b18ac2c586550c19024e379808f0c560b8404986df0d8e19f42d88c8d039a13d4034877f0e561ce4a668251049a1d9c3a282a1048132360c5818f00f2539c08091d100960234388c34f0055024e315808f05c21bcc285852d0e22071c0c084f5058a0b1c343867b0d0a0adc15c82b5065e0ccc2d883e9284634ac7378c8d09ea34cc52a94db012534ce6a1865c9a0b50046824d2b869e4dac1f847118a5a18ac047871112ce0b1c2d68123069a4dd2388c62b05c234f42ea86f305ea4af427a862b0a5a53ac28582e10baa1c4464894cd0d1649eca49883d0c360c3440347118e2250046828d3519b234cc68f83df0c7242d2682c68b0d7a4bdc41e87db061a2ee45d58b9f281e2f22388d3ed012641846c58d2b0e221a3c70082311a0934ae6958cf50732309a830c6f3067e408479e82a1049a090483053ed8d161c2c771853527da538c18692f6a9d70fdc2c694b7869e16c269ec52d0c56162c69d85b1069e44b49ba83f1024634f269dcd3b22514af632a833f27fe0a2c9174d3d819652aa69dc62b0b1621645d1c01b00524dd23b0c0f702690b861528268811f0b84379808f0c5614ac093927d0dbd023e170808f0c5614b40c282c50d0a16c40248d628eb73fbc8248eb520fa3dc469e8fca8e234fbc0498535061a486c335869b257a34ea2a6c93520e50a6e37982a504c60cfc0e1c2830489024e5d98bd1178252dc5d1408f8c5617543798323120e01dc0ae86df0cfa17cc39c85b123a60234196832f0ece1cbc91594eb03121ca495a81930e5a03ec388855503861d6c3b091c10e0a053c2a68d6b048e023c131829b1b224b140494d6b8d8e362c6b54711a4b61c42a75d1d3011a1b1c8d594e7225a026c1218d6aa9d317c411b54e7805200948b891ab01964e4e70b808ca29b0d6c1f842ed85e20bb40d6814099572f64188938f19b232ac67e8d1f0c424e4a5d1d14d174541c61888d129d4f3a9c8388223207953961ea87f4a8eb02f4a3a44fd8f361e2c27e8302a9c72f3c31c8bcca7ff0a2c327501b888e0eaa5aac29316aa2dc480d8b6a85c34ffc17080770c5616c434294b18b1e5044a5854df86160ca2a61c30b23a922ce15a88b2a97b270431c89c2a9631f9416253ff85c218ac2c685b0a79b4dac1fa501b96c62cec3ef8b4898fb2fdc5fd84d118010b862ea82e098f71abc7e28688890f532c34442e38c420962170c2e3048e0124483862b05c203ac32d80a10552107c13d8e7121d10b8631594c323a60b8429386f11efe1972170d4c305c6474ca588d8f297a0b8463a8c5d18f631f43478515061a4afa170cc9d23a6363c2d6804906be241c03b927b107a1f6c98284f50226047c80d877f05f60afc243802b03ea0b848b3846127fe27e2243c68b048e0d7c1bc83510d62) (q (ReplayFast.packedGroup 6 0x252aaa9c6292aa31644306542d8d4650b29b8c30b21820c9c1149370aa9f0c2c876554d850e08540f682c0aa9707e471f5549895e1f1aaa3c28712590d6e1ad83f884ab0c3412a51b9a3723dd26b0c01b1ac1551602380a4aa870a1c16c892caa834a2ca9fc2b7058154f61db907caa7714a41c4849a97472e8c0155079889641e296bc6992a6e4b5c93d55398c3a4db2a9bc20327ed54be06e952eaa6b1b541318d6aaa5f03840728e688e7f5464112873e928314d4716411b81ee065408d47c3868a0f943e1836e808301044a05529a7260d3c04654cd9152134c9e052ff87ba148c26c92ed8096126a3f1c98b08c61f8a77ac2ad0601354623392ec98a31644628440daa5e54a477a42998012037c02e871d0faa1c6c382843925fe533414c90eb081e10346a855338a561282969c46d25a554c63228e02aa5f05a477a4eef82d2057c777552d850a0912a95c52909453da6347851d100d3d4e7a98ecc9ec300740324f5d9dba3d740b08f689ea73d4c0b08f609deb3c1c0af8ef4aa53059c7c9551980665462a93c03300b5515e2889456aa4b03ec09a5523a56e08f2a90c1a92361547e2218932aa3b07ac2e0551ba56e20ca39fc73f052d16f62de8688aa33089402c5517a5e61ca2a8ac02f00b5544e04289dcaa1f0064a87551180e601c4778518784e2461c97f550f804e0e52370c1950dc204caa86c1e30415542e0b080390111542631494acaa0f2af429a8aba9fd31bb42bf4fe79fce3fa2a82ca9d14e2080c57a550383d60a0410a4d379a5a33fc2688d36aa0311041aa83b08ac710fc21c8562a9831894a6042d180a2014c16854ff8c5e098aa7ec43508b14bd626592f4a9f7148c37892dea1b7118c26390daa2c3049c8b054f986260ca2a7bc6870cf612faa7ac9d509a2273aa22c2b528894dae29484308c8f4dac323860aa9e7191c30648639032218aa78c637262953be17a9160a9db0c3c40354e38d160c3c28f9310a9b70bd46ec53d3903a4f4aa69c6f3067d533e8a38502a74f131c9d386bca16710ec21b843f21650ce60eb81d50a4a0ce2a66c0e508b146ee0d191ba8163013c05852fd8b8a37023c6c7d50f1907ce120823d03e6182a240c55d032e4bf2018c031090153062c5860ca96f037402e54b38e32016aa58c97d29bd52ae28b8806a92f0f5430554658c0e0fca950c149254150e63cd8300a81f44347fc54018a3a4b229fbc2ad05994f4e9cb822904c54f36344848d05894e9e41e87db13154e861fa862d1c0d195e317865704d14c862929320a567143495952ff84e24bfa628c62318a115f604d857c8beb185c2fa53978c2e50e298cc52928c94b6e37a92da95af4e5c56b52f98c6a4c628c0c6072301228e30b88a2a2b318c48ac4f3981ae3ce28efc0ff25f1258602891de8dfb064c4b0442b80e21bf2214c42b0dba10a29bac1950ec14cbe1db803500b54cae02c80070415366e0388d9aa5bb1a349d3528d8d1a201a0c4c145024e0622924c5110fad4416025912d0255420602180648727012c1c94e339c661ae283cc27f2129414e0dd85190ac9414629a9156a04301e403b9020885f01dc03e842e9e5f04f4737d01b097d37fe09e82f097473f14a67494181ce0282448c50f0a362502440c89109aa220249bd1bd0119173e2e78688853f07446ff40978a6215e2049c1b10639023e04780930c5617548f189368127023c04b8da7053e024c797838f2981024e0478097053e18ac13480930a5619542d68ba316aa44a47379304a013019c2f950058c8a19341224f7fa7a64cbc68f4f4fa06a088474f4f3d87ea0232797c29f0c56099c03d82690b5a196c5d1928d0dbd33062c78ba2853f18ac13382690b620a7c2c7858b048932ae35892dc978324d432e4b5584ce09a414f82448fdb1fb499640978baa025a3efc18f0316047c3ef4151856a492204bc09709822d543158151024e127433f8f791955054604b84c116aa023c315815119822f046484cc18de23de436394970ae92f0604b8b550126023c64e927b107a211c3cd87b11e5e49ec42387b1107a1e6c315858b29be47f40da8637031618340a28f4e82a3025c049808f0c562f0464886f11ef21b1c34094112742019c046872b24ca05443b34bc196aa024c3158cc10de23de43638bc09983025c0498cc09e5f3cbc0da94de9e5f062c0a294cd292608c48f74cc1993a4e3c34594cd26260c449888621143519263248dd70cb909561188254812f175431580970de2024c0478cc103be43fc1bc93771c2e43a2660ccc10c56025c3788b5501262f069d08bc09ac71d9c0a8872a978318ac3788f7f1782197269dc6210a364eba660c0970c561b1c7bc4097812e1754655cb55024e3264047818f0126251c1d54c9986f611bc2504c518c8a18325f2c66b0dcd2f0632d9265011a1b7a04bc5d5012d2e66356932a812f2d54047862b173210c404b47df80f200aa04bc093012e34ec3ef4b999a76025c049808f06be2e645e0837916aa024c047862b085a0fe40668e0109ea090478a47df998231443ef8caa9783023c0498b55012e34ec1af8b99225a16b45d18243178213d478a4bc1a35e45c4a004b9997822f645cc8be517c61a3c28a830b0d3618e4372885f10ce1f6c40387b109164fbc64c94de9a77025c315858b0baa16c45aa8093011e277469d91e31e5d) (ReplayFast.packedGroup 6 0x156c1a2920d108125662238edf08662562878c19721e125661d983c707960f0c76e8e3b1dae49ac2ad80352b662562491c223296d20d61d98923106a3b7a491ced70ac20f2c4918e3b1dc200d4a7e4923876615840da8f6108920a3c1e585bf1b8238ec0798ed7265e1c743ea827f00fa560213fcf611db23dcc21a8456802f11240d3827f2b36005c89544b181b6016a21dc27529d10b96172801d22563b44a8e930d1d9203841aa8ed900ea0d3476b80271db610a47b9843508763b742b083b508ae248c3e787bf03263b548d58ec688774c3476480e109624e2476542e5a0360b942e28ecc85cb406c9868ec91db610ec2df8ee104ee567c80d85b3088e0ea425284bd1d8a065476a8f611dd2366c76782e51d8d10ee76d8439205e3b820d3c43b1c76069c1d995ae8877069c1d98edb1ec2564c76680cb07760edc76e8ed71b82378c97385bf094a12d476f8ee11d8a10ec13b8d9b2b51069e76d81a7086e3b7c0d88ed4a5df5314928d32f1dad0f4e1fd90ee834f3b6c0c895a31d923b540d681a903623b149288edf034e3b74253813525de1d0a0d3c3d32b56069aadac71d25df1f5441a41a7ab263b34ada8ee1034e09bc97741a7ab6a3b8476d8f61034e564c76681910e8e088c97755b59db63d840d395931d9a064413b87472b67088476555b1896a3b12ad1c1a31da9535e76891a38caa3b827b0c0df01c6568a0d3c5b3034e38ec1e580cb017a3d841d541a7834e564c766820704023b548d194d6834f16cc06581a72b5b370476b41a79db6564c7668053032200d499795ad0e26080c8c287bf00e2002c7638133034e3b121e9ce3b017a0f4aad7c0bd00d110ee21f843b1dc23b641aa902ea347468c02f55adab263b34029819122ea56ae03895a99d8e06a476a55a7a56e0912ad2c0e101ba568e764930d1c75546606e9518a9af06b40d494d71d895686ac58ed4ab270324ac98d98aa1b10e476d54d790b63b1a99cc44907611486078852087cb10d41a283e4a61b0f2c98052ef8caa3b428d3c28b205e112401180ce8277002c006813a8ecb08448d38928890f16cc76a827d1da20a2c77086ad074a121c8938ed90be21d94765514980ca38ea243c0c51ace164424346f78b663b7413580451c763b2c06f83bb2a4e1c4c8e286f71d9e0a0476682212a191bde76585b304521bdc766827b1da2098412482251611376e08494d68def07941398221041517b68d181388aa31f5437b855085cb4bbc0d8844724b203441418d670bda3b440778e3b1d960b947668ddb059236b476942e5aa064b1435782e50b7917b69778447036249646b385ed1db21f1c99c84bb22e218248a445edab424bbc22381b124b2034414180511ace01d421a873302b617b476e92e7095e3b5c93583a9068a0f9401485e9048917b60688051086a01d4398875f00f615842f681c502ba0c8c94f930d246200640138c7b8b2231eaad0c05123c6406c91c8ed9004e3b7494f815d0bd9567e765821f1eba3b42acec3cb0b8a48ec1d5559b81de033aaccced305be3b32258c191032a064c7628ec70962041c0a05389a47216cc2e29388aa3b09ac136826f04e23b3c766951d1dc1565e1968ed2ab2b10e4770559383da0b12ac8c0df00b9563e072845cab1b0b7c769490384ea240a1adc44306b5562e16c8ed29dd301cc77455899d9e561e9188ec68ecb087c1248764ab0b09bc0298851243e07840f3824710663b3aac1d0191da556066c88ed48e6f560476487371da956060c98def1d8d55fe1e58f5ca98b0f0c81748778c5a21da648cc912627531498984d5145d55f64ce89a309a226aaabdc9d72af3188451155558c3a2732736c46d2aa910362068e6caaef12cc2558688aaeb12dc25d9166aae7160c2dc5571a9ea27728cfcfc5233d481e35884be9ee7481c7b984071db5481e20883fd1db1255e06f8957240d53f621c8db8a54b034c95253f387fa481c2f8920d8fa247641f2520787fa53f26dcc0df1b7146c69628266a31b06ac8d85147937a26c40dd899090ab085c179416b82d621528a1d20d1f593d7607780689dfb147428f8cbc9b5718649f9496b88da4ee246dc40904ad121623184c709090e26318838891af43148a190c0917f08c403b807b00f2236a45dc6f1240d22be77e8f5c8fbf01dc01180170042142c4b587df1176144428688af11ae22fa4b5c5190a2636ac46b896a9f1b13948c643898a520e242174f5f87064b4a6cfc07700f6367a4aac4e524c524ee3d894de912322444aa8511127502be03b807b015d23b634688ec9ea318d48744f01a28e141a048c0911ea1059e7808f8d02ce3d7aab7c0c501860c72971c07700f64b8a281c4670a053c0e0b38f02aadb01dc03d80829d0701f403d8d8c9cef39dc2f88e82aad705840e051f789d247daab4c62f23b53db629483891eda4562ab3c6190a3e201a9e0d3c1114551a656f851515f14f169e285190a2631929eec44507e134769ee94691a39363e03d807d1b1d5596319838f0b614f6e13380eb013d2bde9ed8af70a263472a3bd47729bd558e18a8519100d55861b488a290af0cbc42b47cd8b7211ac16545ab8c3a10643e685aa88d71c3c40d401588d600528d0d1a10b45557e2c192e0aabb037c99754378c2e50daaadc6991c6555662688a50a30f03948c355578d5e0bcaaaac4bf09b6)))) (q (q (ReplayFast.packedGroup 6 0x3b8413b83c707863b6c76b82e5034e1be47678edd05be01f40a180ce85bf3b6c0d391490aaa158416f42e5888e110476f8ed900ea09fe1e18ed7078e3b741d9813b1c76256413f42d7ab2e3b5216ac0cf00460eaa108c5b3034e09ec46c8659042246c47004211a9b64b1a0f6d167042d04ee09d8ee1079640bc00e8066827718dcabf8ed12a3a4c3476482111d8a06541e58ed303da3b3416a807300ea01c47678ed91d8e1f1c8f184a50b6604ec76a82c91c190b561e582d505ca3b7a16acedb1ec210e41088ec500a255fc768951d261a3b240ca83cb0abe06fc1fd82d521de3b6216acedb1a0a49aa0f6c3cb1db6359c2e2959d24760b540f68359075e32ac10c4299801a0e7a108c00d034e359c76983cb00d23ff409f8067018212e416b801d222d083e02282fe841307b46cc4155888e359c0aa83b12aea085c1438ed482ab055476e83bb1ec200a41a1834d06aa3b5c76c8435258a532476793f31dc105561e39238826f5684963405d80660344258805d1d9208940788ed08267088cad2923f00bd04bead2845c821f3b5c01a83bb0446255c76c871d0faa1c6c3828713230a0eec111826f2b4a069c22091e32a0237042528ed724aa3b7c25e8ec51daa0a74191810f025e356409c412f816e0822087c0350e26471438a83bb044609bcad2804f1aca0a0c1458ecf1dc201cc46684390f7e0a640978f988163162c2d840ab869a5312054c62904d1005e0cb92a2801b0d2c71d81330b66005c16480b11d8a02ac013801f1ace05547668ed51da60034054819d032a066476f8ec91d8e111c197810d021e48c49498ecf1da2079c111820b238a1c4c6a2805e801b005c0aa8ecd1da63b541a58e3b026e04cc2d982c90156069c107800d1b5a3b42006c0ab2b4a04dc09985b3069638ec1118ee91d9e005c76a82c92b0a003403883232b0d0036ad29585053a00347448786841f09f41418ed11d9e56941118ee882ab1714099413782663b6c21c85bf1dc104ce76d802702660eac1d98f6102aa38ec09b80b707863b5c997871d0faa11641fd90ef1ee5082601a8f6112ae11641e98ed8826f009c09983b10162055471d8f61094a3b1407a8135026e446421c871925de3b820aac027026646ea09bc02702660eac1d983b1094a02c476280ab01ea04d48909119000652ca099c0b11d8a02ac07a8433088e110476f8ed91db6067403a8f6122423b6c7b080b11d8a014421984471dbe067405584411db201d43df8713004e129425383ad1dba0f041e48ed7265e38ea00bc017088e3b7c0588ec50866067476d8f6101ea02ac2208ed900ea258200bcedb004e005c1d585b3075202ac7b081331dbe12bc76e82e51c76055409b83bb1da21d0488c820f23221c64766805b000e08420aac027002e0ea40998edf095e3b7405581370e8244648c883bb0e320f9c0aa8ecc82673d840138017075616cc1d48475094a02c476280ab01ea359c0ce8437246a01c409d8ec71d9a043417540178266446438c80171c760824766820f1da23b6c1f3d5a5265e4bf476b420f804a170413d83e68413005c71d813322321c643a09191076602ac0aa82091da202b42e0401782661d0c3ea930d078a0f247648edb1dba20d476885c1002e5652104c3c324a23b6a0aac2231246001c1044133876602c47628ed5026602a405b819d032a170476f8ec91da24c3471d81551d9a088c09b820f1db504de0588ec501ea129409b420f8156009c0d383b10b66083c2a8876c82ab0a1c0aa413381623b1407a81328b83050c0588ec5015603d4013801f034e359c067959b01a203c471d8ec9032a04cc4b0911900e2000c38c8ec700b604340878d4482ab007c0d380cf01623b140128d67033a06540cc8edf1d923b1c0aa810d05d6085a1f3d50d0b823b82058c5cf01623b841458ed485bf077476440b18b9e02c4768814384fa3b52058c0b11d9a3b4c084810b004a0b7c0a182188163173c05f80190162088c1f38e3a8163569437085cf019a02ac01385d31dbe10fc0588e3b0e8e16cc8ddc3cb07551d1ead28ee91d9e0a0c76a40b18dc2041c76380710156173c066810b0212009c6b38d450e8e02c42d980352b59174e2e7810b0212009c06685d28dc3173c06681071d8e042c084802703363b7c2e9cd67097a44541d845cf9daa069c19085c985b63b4a2dec4371db50bae2e585d30d11050e6b381a702861ab42de40ab815609ac01282152b4202aa151c5c90b9d02ae766826f1da2069c00f826b01563b5406782731d9e009441982a31f0102ae7668edb04e63b3c1378ed11daa09dc77080ab04d603d401281a71ace112c76f832123760c7412282c9057a3b24191832d0c0a157ca6c82eb0dc23b1239bc73705b63b5292ac3b30ab610dc7b087d507a6115a906d1e31c76156c21b8f6107863b5c997871d0faa0f4c4204959833a066c7628ec72b063b521cfc1a7028109fe027855b086e3d843df87cf10820f4c13f41ed92b2359caba8edf03da07bcabb8edd0ab63b840f58ecf0052006c1cf83ab25fa0ecc76b9255229310e476c8f7304fe17c41a2920c873f3b84767827500e63d840608441073e3b6430985f122921c262ad8439009e0eec651845d0a821c224acc0290762540499c83ad0866111c76c8ee11dbe256476681eb1d9e17c41e383cb07863b7471d8ed724d6) (q (ReplayFast.packedGroup 6 0x4212428c04b1b2920d687b8b348e8310443a0482181d2028a3fec3f9085112061dc8481248212c23c1c105268511aea9b846b285905460a893d68edb1bac41c474d9c6a0a023a3c30f220605b23a0cff3080e3c3239bc0e9013f011c04f471b9bce0eb214cc6dd0532473c16247098de212b2382c6210c3a2f2a37bccd10c422f42280c5650ffa1402370c029047a090c142900e8c27134496445ed9d2641bc1db906a8ba718bc43b45cfa86a16922e4c30f25910d761ae83f68b8314a4a1d45bd8c5a1bc486945518c3a185c66744c3a692348a256c6c723d1121ea6582c488b30da47fc438b87163efa21dc6db08610f9e1a783f887c7147455d43d3aab228ca1e4c6d906750ec668585371a350e7e1a58a55146e130c521434b86965144517434b89a24c2217fca1b1442134451442eba9921832172d37b0b0e208216fc2a506750b5e0cf81d685a70d7c9e042a988da54ea14cc37b071e1264a5c428986fa54aa140c6330b6109fe31b94c084f308c4156830d0601082e29593fa8413175c047420786224b72100c1290589069ea34851d0a3233f20adcfcf27fa33f20a1c68f203904ee31a8c5e826f39747d382211f4104ce145928682633d2c154412f883e4f8202ec0431b9d002621b80d9080613fc0a7874d0e92056c39283e30012022202cc6db031d00ce0718dc2801b449c2144007800e0034766826f04ee535a006c0591da9001e0198007001a0174169843708723b7c7708ed310ae3b5202ec13b00ba03cc019405d800e54348d1400d800e02dc0068ec500660344060813b1c760b2476d8439086a3b8476c83550b7e53141d88ed7094a17b499740079daa001c7668059ab1600cc05f9278802f02a49874007802e00cc068805d1da204c41918853002e00cc068813b1c7601640978003000d04c676a8033017e069c18e412f8066003476281951d920b4c0ce8edf01a204ec71d932f00be3b5c1dd92e71db9001e02e8ed1002e0034762803301a2030409d8e3b009e1efc90291751e0a1c4c9238007094a017c10583b322f9017600b8ed5001a3b1401980d1027638ec0788ec9032a469476982c9065a017403980712b1101760068ec5006603c476481951db60344060813b1c76013c3df91750e26001401a8d5f22423b5c76e84a51bc5005e09d95b31c75003600685c91da900360068299002e3b3409b86ad025d005e019800d01e23b2414c84bd1dbe065c76d8437096a3b742b0813b1c760eec908805d01a2013c00b813307422cdc5fd8931026104ce5b38c2b112a04c60ff87be802f00cc00680f11d923b6c14c84b51dba158425e92111dbe0174068813b1c76013c2d9920d1db2005c1008207164104be0198299017e359c25c892c80bb003414c8d67025e3b3409b86ad00ba3b742569167251604bcacc405d806604ec71d87131db60eec02e8eca825f1c4c09d8e3b2b6600cc76d829901a204ec1048e3a801b0a6425a8edd027638ec00683bb1db5003614c84bd1dbe12d476e813b1c763b440068ecd0066034409987d31db610dc2ad845c801b00340d3958d027d043e26584d118a500ce13c8033088e256476f4033827638ec01981431d9a088c13c827f1d8a3b540d392591d9e043c0978713238a233409889b884ff043c14c412f821e3b6c09d8e3b0066050c76682232b4a084402f8ed70766374a087cedb027638ec01981431d9a088cad281a71daa4964767810f0b663b948e28713025e082625a8d5f1db904be09d8e3b0066050c76682231db6069c76a92591d9e043c2d98ee5238a1c4c1088ed7074209e47628199033a3b1c76f8079096e12bc06786f7090d043e13c8edb027638ec01981431d9a088cad2812f1d8a067476f84af1dba0eec02f8dc1021d04be76d820902863b34019813b1c7612d425e8edd1dbe0eec2ad81330fa604ba13cc2791d9e069c13f92591da909fe09d8e3b009e00ccad281431d9a09bc2208ed90446111c76f92a30f060a7419182791d9e069c7c08ed484f33b6c104803302863b34137813b1c76088cad2804f034e01cc77492050b6648fc1088ed7069a09e44a583ab1dc203348c383231ab63b5213cc13b1c7600cc0a18ecd076604ca108c035076e5642104cedb0b7a3b7c76a8439086a3b8476c807d1b2105562df92848287055476d814305023b3c1448ee1019a00ccad2813b1c764bf42e28ed723c60b9476c4155828609ac1408ecf1db601cc09d8e3b0b8a09fc0aa8ede82873b6c2e282090b8a069c22488d880673b440198ecd0b8a04da019c13b1c7656cc76d8f611da200cc0d38ed302861be42198447088211247658edf1db23b840f1807512ba09dc8c8827910a1050e7698edb1ec23b44019813b1c76013c0d38ecf00e609cc7729191028608440678433088e49b476f82798e6e244c76242119d9e01f446e8ed90b7616fc3098ee10be22382019cedb05ae195477082111d9a16cc16f91e31db210f403a8277027638ec02781a71ace3d8417582790df24034223865b1dbe3b2c36f822100660bfc76e9175032e3b242b8894685ff0eec2ad8db72b210bae7b082d70caa3b841088ecd0b660b7c8f18ed9087a01d413b813b1c763b3c0f385f105ca3b5c1a68dc1075a406c0668e011dbe4034123860f08761c2495d8edd122656c2172c43d076e0d149f942df8766084476682d70caa) (ReplayFast.packedGroup 6 0x10dc22b54358c6a482a444c51b06d22004333866911123fe27bacec91ee950961ea910c87c7143c1f147818f0238fa8afd15f284a5062a14cc5f0b3e3eb2a0bc6350136099a409c699250d1e063c0881290470ab434c8822a82b0094a144b87861a0c2c5c3540f88161a229fec1bb14214fee1b48c36a7e718b40ef53d786ee1e5a3f2c1230fc9392607f81409bb7376c0a048d991b239229e7c63107fd4ee630e9248a7631bcc8c352138dea484a9ccc11324094e462318c5ea6434c84162538b824e38ac3439532a713049c7158687093947161878ecea37f0c3c8e2445388a646fa9bdc62d1e954dce15681ff05994cfe99f82c4a6bf1a5494353538d26147c943534982560b129a1c80d0ea54cfe3439262a65f1b6c32e53218d0e128200ac4fb0029128e09384a2a6230c2c763530d813618d413448018c3a2002985c61d0b06503a1edc12707b654ca96fc52325bd4c262918574a5ff144ca7652fd844a3a027c6c5231f19464628c92c895230c341878a90a0df18541428cdca0db0c341878a7e850b182c30882852a4520ae1419190894714ac2514167880620aa00bc01704c102460b380909e532ba429e8ae29ddb17c4836416782ce05a40af8eec81af035c79b80e51e51035e06b80d920dd1e063c08254a16311048a6443d887210fc21e90b0a5e32a940a48c38a5331bc432e4ef980de01d477c4f89a8ea15da681c68d0d1e340a791c4350806115c94c808a9dcf01cc03780751e452e8e2728523094521ae6558ba282870c3c0a1485790d6215c77384111f112b1631a81de822b2b0c5688ac5158e0452977c31306a54ba62258552a5ab10e422e52bb8afe06942ba52a3884a3822949c51727614a460f38273046d4a26314859904761832943c68b25114a16222946490bb01c442e5281894e3e6293cc1a91be949b66438cbd06ce336a8d5d01b21f9373628f851b157106b60d681a11b9a46ba0c3d1ab030d49ae2e28218a4b33fac50c45cf8622187c14981f90b9d495628d83690fc21162221c1ab088645c40138e16a00310b48008426a4a3494466f862117bd494630f861d176522362c1888ca49754ec3419158a4831a6c29a86e682e301fc0b8523b84520c126d7cdaf294d3e568ea8f95294d3f1e34694368e8f1e6c3f583030ce2433a0a1c4650292050c7e3855d0e8d48e64cd861d134948c65f9861d17d1484655e8513193d48361a6901aa40b134472b51839f8a00ac2cc88b68e1b1c348c151f78a6a45928f4c53511c12f963f987f10f4621945f2427d863a09f49af51cf86524a4493d51cb827a04428e2c51d029211948ddd4cf23a923860a4851311c1467e0628fc50d62472c8cf4233880608ca8dcc46d23f508ce21a8232a15f16ec6e04097836a025a854c51926e519ae41b921b0f3219ac5064be597ca28327f8d0af1fe2157c85451b18376537a8d2ca4f0c2e294a749ce930d79468e30486889e0b3c1452951918cf61a0434395a6821b04340ac44a98d2e119c29984a8a30f14a48a54fa183263e82764c61d1d9117be34d85ee890300d42404139832a04e28c1c5152731095630d82549aa314446a8517d81aa542a323c6230c8d0f961fe83e49da7148c76951758a5251826b1d1831ac545a629491f69bcb18b46f251678d8e54228a4c0d32a2944fe15294fe85c318bc17051338dda4c8239bc17f0e6d44363119530a20701bca8850f788da4bfa86cc617293513de34584f6853718bc14d41158d1e0452339c68f0ce5434e15e94d890b3188c42c50858c5e2d522a7c44b0a9d41ae30e92f0a03b51645264a0d86160c0a324c6230c91131650684c4a01b1554a1f4ffd8a1e4b527f9c60b0c2211249744fcf81d2382218dc0e906353e9e22087c70956445a7d0c0d52ad53e660cc95249f07148c27386ed0ae93dce33b86850cfa1c6a7b0c6f12715359e3778d669e1b0a1c10d4f05a6a62812400c51706d213448dc47ff89aa25843ff8801101649bc99f888c9dd313746ad4ee58c5e37aa770c793059925f629b897c8d4b1a9476fc583040616e276ec3670fc53b6e9408f109db314ac96942278406089a76bc637266925f60dd897c83eb084c0fa4ed58cde0b32769c4e709393b4637a85270afd3b3e2898149282d3b36293913e9d971f1c1064ec98a364e42763c68b26213b162c1942c9d671a342c1861d221a2232749d29129bd3a2637885250af525f68ab897d29f10b7e37982de9ce70e441cb804921fd2e5e30b861f172d17be2c385ee9cbb065c8b24259862a021428f90d904b138ee31095629c1b17840474a0d941a1334a484a0d9416131c5064dcfa61650545174dc380e6492a6d6c58927710876143821c9b230bdc6ec4d6785f23596160867b0d8902c63128687016212441624d5f8b0611626adc46d22d2126c6acc04b1a8b0d341ca4d0b8c4a02c262fc2ad0f152d9e40b942c931b1604333898d0c1924ee9dd86bd22ca211c2ac893a967344f4a694b378816363259ac2b50d11258628b93ce92b31bcc2564957832a0702498c617291d0ce60788338889f135422785392265248e377947891c3458c42f879b0fd6517c18148dd861a0c2c53e43e788860f9a46cceb308063ac242bc86b1f0520d641a8857168500ee0178039007639ca466cde7075121de00d80250255215e59a883506c62ce2429c123023e))) (q (ReplayFast.packedGroup 6 0x428aa14c58f1879507e2c691aaa6b3478c21441db8182032c0ed5139a272040a61ccc3914794c5e188831315154bc64d28a23010a275a566c51b15994bb61868b9299e3143428a8cf0a523145428b8cbca4e7132c51f5263a27244da8f4d46b149d46e630e94aa91bb0c3c46e5183880e336a8bcc51f197545861868d68a2a7343c68c514f8a3633da89ac1f30c1d43de287851b167d434e28a851b16812b562888ad4a1471a2436b849ca0db39c46b14dab829236aa7b3c043094138b66738e2c9e1f006c7874f4d80960b12787c2c51bc3011c8424dcd899a26e261ec1291879251e4a383f2995b559c9248ad4993f43dc64f4ca9a5da1272651d1410afd3286349850d0a6a44d264fc3952371326e0808158991f14f48b14c8385ea4582640c6c7230509663108258987b04840154c39898e28c25cec51d0a1e2baa55fc5170a2a32ea176d0d305d914ce0dd853295774d04779832695730c4c7b4447388e6519a470c53517391feea47947915751d1e04a83948b3f0c3c828853502921d1c42f454383122862169c1a322f2075a0c4c18905a627842a1859f157223846568a0f061e1bcc34581490ff6389c30e8617190a49cc8c348e19572062416989e10a86167c26086f3157e283c187868b11c214f471385310c3a1de47b08c80957f3284289830f26b232847a688e119362af62988778957306244cc459f8d7a20f43cd8999061e167a3bcc5230ef129fe1af898b89b246e23bcc4d90ae9150e4f081890ef2150a3fdc30f23d11de678791c3061e1e6c2cfc98b23a9150e4f082d303121af441e8a7f0a86167c35e883b107a1e6c18791d502921c2c31b90c92862327a2cfc79b061e4d648ea45438d7a20f43cd830f1dea47540a482ad10761e3c34c82cd21961c2c21f8f67033a15549ac830f0d321a2c1f18c8f0b9245742cf86172522150c3fd8778954b0c5496e4a7f8d7a20f455f870b0c6e4c548368a7f07c64b7254ac529095915e6232942888571b1c8f042d38312514416989e1085615e44fa8a9527fa473a54acabd239e15747714579a8a21af48b2883d108e1e6c3d891d52a0e052461c91b1193d10ae4f094510d1610ac2608579187a2a946418f61186a18747138c388af3148c37884c1239e06d4a0f85788857514435e883d0f36475497886bd107a1e6c8ea842b1317052450742d383120b4c54a8c91098251444c58ca3157230dc28e8ec70c3a30d47b08c838a62238461c4ab98982473c0da8c7d157231fc30e8dcd1d8d2ae626091cf036a31f428e8ec70c3a2ae40a48c8299474d6455cd1d5156f4c5c3ce498b89822ae455f8aa5239e06d463e8ab713162e1a63ec6f117f52a5616984c1031251445fe8a9517ee31f428e8bf911c214c47b08bf5170f187476342d383122e1c1694bfb8a4a15fa5c3c69928a21af48b2870b107a20ec423843f0f361f6c3c787b1055a475477a82cf059a01c407d827325e24c6c35d899914163ea40b2815f09090b4e5fe8a9517ce2fdc34991650a3a3a4c29885c9036a06ec30e8b8717f506260c48de1229e0b4c508852b0982454c85142d38de614ac256943f24c632a435e883b2192414441e86f30a5612b4349868b05a6328a654c6bd0d2620f43458ca905a7161462f84610a56049c16984a0a87f2ff45fd86bd1076432441e8bf9296625048ae8637262a2dd28a7cde119223784a1f914ea4c71af441d90c924c550fe35e883b219228448288a0ea8634144a18915d262a2e72931cca720a232828a7cde1229d457618692dca29f31f45fd91650a6a2fe26f0c18918771bcc29381d1187613042bf4c3ba2ca14c496d4b879d122fd20c4c9e1170e30ec4fa8189098214ac8a9925883130ab429590c51d2620f40da879b0312283261dc9e1170e30ec4fa815d0856130461fc127289e498a61dc6f1296e1a04a454b8793c22e1c61f8c3b02ba32442154c3f861630ee64e8c3b219614d461c4b87863227845098b87187d10ae15690c521961c2c7498f67107a211c21f879b0f623bd450686bb04da10aa61fc5270de212b44fa8a0b187e4364a494c3f8d32432c7498531036a3a24a1f945f25912e1e29386f1055a1a6434586cf29fa0c2c5c391e1095a023461f8c3907aa16142328de118be14c48a7915ca9ff026c296818a9ad314d46b4442b81c210aa713c1490a26389aa74d44f09393b460e88ed0a6b34d6465043e387c653a455c54fd861630daa74c51d0a26323a701c7c71c050c1e1188306a9b34adc12152e18d1a4b82a6bcde7222d23a6153865c8a0f052423388e8860f0f7c2338149060e141aa67c519250d531628584ac8a67132c2994e238292388aa5bcb871dca5142474c8e9120152ce5fd850d17f1526e40487a5272d52462369466995b32b49aa8ca6a91f144c28f8c82a8f3144455b508ba116147c28c8c84a1172af428b8ab69e6f030406581d484bf063c024825e880f101c726ce4d08060ff47994e4da116104479a48d991b239341fe84111c95101e79b9091080e42329c4c52b271151a6a6891a8a89f049ca274ddb9bb60bcaa27c687289d519643b82c4a8c303ac0514815903e205276dc369141114ce2998edaa8bf143c28d8c82a87350e441e5459861a4b22a28c30b061e2a92a1fc61d0c2e32224c5c51d0a362ada2cfc69708c64b2435b883d0fb6317c2cf898aa86f) (q (ReplayFast.packedGroup 6 0x5423e8b8b11ba431441e879b0c2e541c4094b8b88fa00545c54b8d8f8e37925c5c6990d6e20f44058e3f0c2e23745c593bb0a26509a5c5ca7d03f2299a23ec62f08fa4314448c83d108e1e6c3d8937090035684409447d8c5e005430b86990d6a0bec98282c10d020adc84280471b3a22ec9e280fdab424a1a00ac6170d321ad417d8801218a4f0441d835f07b651ec34082ab18b600542de847d2b5e1a649e0835f07b6185c5c580fd102622441d2958088fb431441d883d0f361a6430b8b8d102611f41a3cf13139d005635a8699100251ec340867b0d0e316ca6c93c1218a20f4345858505561e2c1a382fb06be0f6c41d861719f61294ad790c5107a207c70e86992782516c01f85850c2e2e2c00a8812ab5f11f482cc30b102533ee30b86b505f613bc5c6905919f6204a62dc801218a211c3d8883d0f3618bc9b848018d321ad417d86b7100220f4405879b0fb64c140898e3f287a316c72b942690031ad417d8699287a18bc2c286170d6e20f4405881f11460d7ca3d85fb0d023de44ff89f7100227e21e7c3cf0be5522628c93baa70722ec33f85f30942244445651398de252243bc42d1a27204aa11ac1b51d1103f6862883d0f364e0c7898bbc802b431441d878f107a1e6c34c868b055a530c46b823518be0b4407e8014a32346444ff55ad873a532aad5cf1313ad327e26c8c9eaac70d7c2fd51598c36558a7b6c1bb14410e268ac838928523db2ac3d5ab02e51d36436874d05021a14100551b875a0d5c24d438b8d0e0e2aa0fc589283d23a631688e883131ad40c44f9586163e52444c4d111114b5607292d48953132c2544fa791a6561a2a5c6c70a95323636b8c8c9df301c477c4d038d16340a31dc6d504d218ec133461386aa3e9a235c6a308d50b9631c82e48a03143428045158a2a184a019c197006500260cd80088e7f037439f5197a32e546aa54ce1729511d366d3874c8bf7505c2fd857cab573c1430b935b934a4d6c50055a9809636729d2c6b50b3a4e940c455a5861e0c345414a8f861a2a3aa66c30f14f52a3e1878a8ea74b1b3ca6686692749568e4fc84d313e92e2e185830d171556861858beca7230c3c5494bed861e265a556c30f15592e365f686b7107a55fc46e93c10b0a0d7c9c5830b061a1a2c4e793911719567e188831313252fb61858bec95670c2c1878ab2ab3b18bc45d53d9874a532a27dc687057e13ea68ecd1d11464f2e9ec93caab370d9c1b28a1aab33133451e93a9148127ee344835109220e4a4aac95512211f7e1b38c028e0f13344fd41dd8176030c0ee87de88fb1a2c2c293a908fa1c1aacbc8d32b0b4e2cac28e2a99cb2b4c2898ce4a73b144c4e951758a264a1a27dd17507150c0634586b7107a1e6c3c58303060213ec1188b7c87170adc61e838b299533ee5e48cfb04624e7267dc23119f54f8ea198cf699f74f8c67d55958a322882ac9d59315de144456755938a26147c6674955870a0dcc61e90c312a9541ea8391d5263605944c9467388ca19ca545c30d061e2a2aac8c30d13ad5636185830f155d51b6a368a4ea29f14ac8a7551d949e14644d24b9d973a28c2869d0d3169e145c59e551187064e2a9c1c6390e153b3e233853d1d9d4ab635b92ad107a0a3c3a8938304d15436a8e851f2a19045656381150a3e52de2898cb69dfb3bf453593b78a2229ba77ec51f0a262cfa566d5111dfa2b3256acad515ba146c5674ad58a3a147c65f41158d9e2b1c56a8114a74729cc28f8b42a6a30c3c713448595b2121457251538d2e1a6460e4f8f89b646727a9d35122a534be9b78d2e9e070f0425f4eef9ea63bbc7818f8ea5db0cec19e81c7227933be9d18cbb0a2233ba8bcd4b718293b3618592ec9a234edc8bc4c1f8d2a307a1d8c3b10a6a344261fc6f109ca3b3461f514f824e515255fcabf229e334a8bcd17915b1544677e8adaa62f4c5ca888aae951b0c341878a8c982f30ac2688c16ab1729ac30c8a76a693009c00e9348ab1349e40d491f50585561e09383db058656161c28373299530c661889deab070c344e4558185820b1c09194ca967302fc05e80c1039a0c8459c557f86160c345b9557593ca14744ca5529aa5246b2949d2931682146453553b78a3a146c5654c5b98b62e2a618ca0504f227225c1cc311702185c5c14c318c36187c6184c5b84f2316a9c6cb97271a31e257ed3b715f9519615b9464aad7007404e548fa91e300c28f8a98a91f147428d8a96a917523c28e948aaab32d1c28f8a7694eb29d428f8b44983f1a5c34c8c1eaa77144428b8d1a97430e3c1bd802a973754ec5cd8619174154ee30d8621191154de31a8da0aa630dec15b8c3caa57151c3bc55258a3e144c6034c9f874a327a5c9cb9304f231e2a8ecaeb0a222b2aa88c315172554362898cca860f0ab41834b6996d229dc2cf8b60aa170c3c1868a62aa130c6484355078462235aa7ec4d3146152de2878c24a757148c279500d9e6e15da5e4d00d2756143c5e4546ba58a51aaa59c103025552ae23a8f2ea5234a4466a851b19f1523e59e851f14d9522e28d8a6aa8f318cc13454298b1a50a2a35c21704f6098aa2fc4071665514679b857aa0db41b4046544f89a2131c66242eba58a0baaa1fc1b12845384e02a8e12821f043c63084c718ad50c6a8084289e5f1ac47974d4f8352353a851c6b108da) (ReplayFast.packedGroup 6 0xf5c40982a913c6186423d899506264d4a409c3d7012e00544f384cd100317844f043d7812e277c00a84c113da0f5c4ca83130d26185c943851313d10d1e30b8ec68603147428789a0812f0c0404b8699002a200435c883d10761e6c86483471e2652549a086390bae27621a3c015012e200434c86b9107a202c1a389970622186c409847f0a1e228c523499793ae0c2c86c4347812e0c0440086990d7220f43cd83469003025c93d883d0f3630c23b9c6b50bc213123a6d0dd16950c0604b8699002a130434583010e9a1dccacf86b9107a49bc4cb82a914c620044094a638c3618644e649978d321ae441e959f09821a2c4cb8a632ace492c53f49978d321ae441e926f2b3e13043459173132e186c409924b1001265e34c86b9107a567c345899313a2559c26589cd0b7a27523b9c74d012e1a644e4899717da186c8ba89fc8e0f13049c44301812e1a6400a84c106021ae441e880b0f361c1c236877315c61e5c1af88a32b552b8eacf869919ba2b8c409477389824552383c0970d3200543a688dd0ee61c1c5314773802a025c180874d11ba1a6482c84c10ee6186c4098ae322d619fc2de4ae38d7249bc41e868b10032004ab38ab98a26287a400c9a12492266a3b9c99313ae185c9ce88128e9b005423dc4c107af1ad437e4301812e27245009463136103f657185131a0d025e35a8773012e0bec6f04097812e1dcc34c801507ae03f435c883b108e43243d8847b06261d3430a83008e9b0c4c34c86b9107a2ae4911928688f71a6435c883d0d1626944ce8585275211ec62f40fd8ee6025c34c89f91402185c4cb851d01f90f5e35a957d23d2185c11b83131026146428e8a2e846f27e426889fe812f005426086b50e9a344c3a685230ee61a6400a84c107ae1ae441e883b108e202c86487b1046e262c1af88a3134a455ca7c86f1012d08de1eb87730d32005411b8a6306261c1e383935d14791c1e30b92870a26283c2668a38846f1a641eb86b9107a1d3400a84c10d1608dc18995671002288c8b586f121ad08de3a687730d321ad411b89a487af1d3434c8a0107ae005438389f510031d3434c86b5046d1d3635a88011b4e1d341bd838f29a920063b98699002a13047b1905908da20048bc83132322204c30b93552349464628593c32a3945e64d184d51331200634c86b9107a1a2c6cb877510020c4c94395672b2920066cb87751346266c28b8800a0b351b430b8fe106264a1c28c851314893f864d184cb133d3d8e4cb89ff1402146430b88009c330bec4b84d139b4e4cfc3a6953128f508de11b82ab28f52e4e1c1874c94ff28742668a0894c7267c26689988eeb185c9e047738ee61ad462d47738ee61a6435c883d103e1ad400a84c10dfa4c4c1cf877523d2185c2c293a906be17ec17f8369145e145c82c47759b4e4c143ba947a8ee71dcc00a4775824656b23b9c6b509821bf4ad189f90d3249ec41e881f0ee6178450047738c2e16149d4836906be17ec4fb46fd8a56049ca7443d794fe4ea211bc6b9107a1a2c2c293a90f160d7c5314015802a27c400a86990d6e211c3d88a05138608dc83889da846f005450289c30d321adc41e879b046e26a4a618149149508de12388970d321adc42387b110761e3c41e87eb0f36057418582ad298652849fb88d726e60b3c19386fd03fa08a411b80fb051e0a543b9877504ca370c8f287490ebe289c09a814f03820f5c85e4abb968e49245b043018de22aea00ac68b002a277c4d786bd107a2e4c4e383110c363d8c9dd89ed06022654aba95670712278a180c015135e277c5c986b505f60c025c9c01513be1ad417d8b93132a0c4c6898de113d9344e4ca862f0d7a20f4405861711464eeca44835f0a1655d49c189ea9727005435a82fb172638344f64b938d7a20f440f880b0c2e1614451835f287a17ec4f28ec913c50c0635a83011c1a2e0a180c6b51c1a50f418083111ec645e49dd430197021614abf82c127760aac349830097174d140474a678b1225aa531c46112210f3e0348907115a50ba00ac6990d6e211c3d8883b21921ad417d801517260f3c5338a6306261bc43158aba94c71ad46f086990d6e211c3d8883d0f3638647898a6294cf0f3c5c586b505f600545c98de10d321adc41e81d914ce344c27a91911fc1344e34c86b7107a1a2c1899567108e1ec49388d1307122732938c6990d6e211c3d8914729f1299e5c983cf0d6a0bec00a8de10d321adc42387b114ce3866838899294cf1a6435b88470f62451c9388a62879f1ad417d80151726378434c86b71086206453383cf11ba27244fc861b28010f3e35a82fb002a2e4c6f08e190c560f3a533ca670bde175455845ef840617ba70cc6991c32265a8c8c1bb13aa28bc30d8ab89c332fb44e4861b232137866d3930512e20b04a988de09c230deca654b93802a1ad40478b8b8bc2005634c80150d6e20f43cd8b8b2b562e4a5c5cb8b0d6a005417d8e190de25634708850b0a4a204c9e0c6191445384631786df063238426f0d30528ca37846ce4e19802a2e2c50086990d6e211c3d8935b2b1a0ca21e7c52311764e0c1e78e18971700545c593c10d321adc41e879b2b554f0635a93c118b7316c80353c19c3a1ad417d9509078e13d2862ce150e2204ea70ec6b519f70beca1e4c5b8d0251ea5c5c015140111f62ed8c76802b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4262683c391211d2da65b48e7f0772411a5b4c3bb076a39ea079c0f310431bcc03494db017e02f415380ed1ea903ce07986f3095a188c36394db28ca20846838ea705f239f432285e70d66162c685815916d2216420d8d2a9d4f536c37982c106761a147534d07904251940798623054a0ccc32a8eed1ace3aa2410d46529b61bcc07989891a0e0be427884c51e86192c7ff863710413ffe0798e7d1e8703cca328d0705f20a9432a8ea99a7a39d2683c6f30c4647e41a082c10caa34f46834ea7834619241904e7d8c4641ca73acc512982179a683c6850c1932b6311864520e52da66838fcf28f120868fe89c48fbf1f7c60547358c1a183c03e840a87930be4377834081e703cc48382e128ca4d74456806905f20b1405e82a701da13c42628df5048646ca079c0f3209e5194a6d82430792359c2628735066649ac32584c50efe26b478a80e9104202742de801d223a0ea239ac3c91ace13148279465048603cca6d86f3058e45dc5b48f1506761cd475389ac96d348046b394db0cb2259c8478542879303cca6d84f105f21764776865916d20f224c4d28b0e6a0cfa325c64b131239d411190108c9740cc97e8ffe82b3012ca5940f381e61754315948d1ee616c2079d07505f213c4262877f0102413ca3294db0de6179c656833f0e6a05641c88e7d0c5a1b7c83984250c9603cc75441598de60cfc17c84f1098a1dfca6d83230b7e170c839862d245e0ea44668027003a056415f80a51e8532b683a82f909e213143bf82a70cb2377c2858cad06be4a8c73e82c5021a22bc4d5899d274e267a73ec2bf00964d241cb4cada0ea0be4196865909e213143bf8ddf0a165194a6d928b0caa150c82782431c8e1f1c73e8eaf24aa542c4e28cad138539f64d689db1cfa495671c8221076e408a8d9c8af1e2a264a83fc04b072d24c6a858b23162a24c45865075a9b61bcc19e82c71b3a007491783a8a09f519489f952d2629412e89f82df10560b0272cc3a9270644724cac9f313e2265472c89c69ddb13c4276857105821a048ed4ea98c6e0a2c06781a9115e47f44d54e819366285450c92d713c1398ea9e907e9cb30c546564e479d0241241db904a9c873aa4723843d01a91c062148eed1cee398c7218e5911b21c02776d037076e40ea748d2551fbd035606a91b284e709cc13b8e9096d348bc1d74b2396d22c8a4cbceed0446265a776d04f1dda41d29d9cc1f25914e7654793ba9483290429e8a4aa0d728d452c8a4b20d6289a995c407168d303e2038c0ea48f0c3c76750b9804e00740954f43915e1d6c4cc899d06c6266a75dc5c311993ade1db90b89d6302fc06481d68f0f3c8479f85f11e850a5e06e826f052e1e1c91f924726553a762e18e8f9bce44444664e859d3a17c47424e7d9d1e3b0c2f88eba9cef39dc73e41c581b60712745ce8b1d6e17c47584ebf80960b1a75cc2d306753a3675f8eb90be23a32040c2f501014e464568d0526414e0e22391949fb7148c2d7837b071e386c84884970efd3cce68b853d1a491bfe7998fdb0dfe3ee2154c49706ee0aa284cca550992290a848c2f5010252e282bd099212217c482b535d915a0b1a9aac8ad1a0a4d4e1628687093d22a661e82c28fc30d9c3f088a8a68b14742878af0a45f0334917527180ee01f42145255876e3f6a925c68d126132262038c8894ef0c3c53b497192e24806ad482c6a39b1a3c418880f06ce168c33691cca34b0da46f051a18b06495227bc4f7167d46466f283f9220e3cdc7444c5faa7633342868cd495d3145c288851f15d12b0e3678c5f296e2b0a8bac5250de23d846f292bb240135d629286f118fa0fac95d8d74a2e7148c8fd86f129f64aec8665139899a28f25f6cbed0a3e14445434bed9502144c5d44aa797da311c2898aa6955329bc2878a6c92df2aa42898c548beb202c40f88a3283617d2461c8c30a2625ba1f5c3eb1ec1436657a85131a354166538851316b53d8e624836918ad3c4ea928a970a222a6a751d501084d3a1e54e8513184515e6185939088a71f6c2bc436186c2114a6f0c80b0fb6168c33684889ba3131c7ba4d1380f601dc1334d078c6a0b1468386851ba1341e6d382c5090e1a1497c48138a3a204a65ac5852ac64ea2656c61b2775326631c942c98bf18646564c5b8c32312a618c36527f52fb628f851115550f5e18583d6822b1b2c08a4b4b8d0a0ae415b85b106f20e340154ae3a7c650cca384a0599324c841c794b893cf32e42658cb4932f3a8c75485f11d0d22664838df304d1225e72e93b29027143c5554801aad610a237ec58523410f5e1868b9085530e2c161409786be4e2a00ac09713e2025c00a84c10d32281435c883b108e43243d882a9146a134452983d7135253e48ab847b836a520a1ebc097002a0aa451a84d10d32281435c88470f6220ec8648897113205749a09157087e0f5c193955b01c209c40cb8d5c87af025c00a82a9146a13445298a050d6a0c4462d89da85530aa434c80970d7220ec864801509821ad437e9139140a26a434c86b9108e1ec478294f885531a6404b86b910764324520944b1495025e00a809705520f5c4f689e509a620021ebc097002a0aa44f289df07ae265418990d887af025c00a82a913ca277c34985850c2e4ea435c90d906be0da441e831113c6207c2fd89c68553025c4ef80150982) (ReplayFast.packedGroup 6 0x127436d823f067e0fa4a7b81a5284508fe33d8687224650fca7b40a581020be402c82bf0de60294197823f09ea496c24a812905a621b42f39491095a418211fc6f3014a1cdc17a8eb1065e0be414f8c9128ca441410a864b055251e4685823f1e2a2c345898b0b214e2c22154c64b106a427a14fc6f3014a4474197808100b211b44368129053e38d415484992a510aa624d86dd0b610a7e094886d00b20afc04082f9030e179a14bc9c509aa26f20c3d4910dae356a052c2f5067e0aa417c80a509ea04a4436805908da0cfc15f8081030d029619f92b505f20bd402c8323053e3244a329105042a192c14b8047014a091c1ed8835283e0a021edceb5209241f4811826f0e7d0a5e17c8c91220a4ad402c8323052e507c1bbc62b0b610a5e32585e7106a16cc75a904920fa3d0414b429f867e0bd414f82a9a2f6027a14fc12910da0164236833f057e020417c81879ac6519c079c5e7235a126416940ada9b60c8202cc0f3015a22b40338069120e00640e680ef00b2061c19f421d9f163e1c72a40f381e60f6c14f85df01e602b41ed829f05f23afc2ec82a909da0e441cb921322165104014834f1ce2536c10e42a985f250f214fc0ad09e213cc093829f011e01246a2812711a60ddc84882a887b703cc05685ed07b51e26295852d072117b637982f90d8a177c33a867b28820b0c093839087b702b41ed9389015a023c07986f3098a0e443bf914a87b703cc056852b0a5a023c1c840f3815a03cc2f682f90bb20f6c91b92db09d917b6056938b09e103ce37980f3015a0c8c9c594db1ace1314047877f0dbe1964328862d0b57150c06ec5e70b6617143258e47106a408c75a90ad20fa257413b80dd0f1103ce056852b0a4e13b407980ad0537177c04740f39ace536c056852b0a4e373c2a194130a9242ac75b8ec0815b03cc05682f905364d549d59390842b2624758821487d72a3ca2d8a8a853702b417c82f505360fac2ea8e8089f749d444543eb815a0be417a854285a729dc534429b81e621b437980ad01020be417a829b05a613046958dcd0a464cfc09482bf09220fac152913f23c21d9ca8192450e790fae3798d2b0a4612b46e684c109f646b41f585e689f713ec1a793e1220e3d8227dcd6b065a02321f5c35f230e424c38b86912b32277452d89ab145207e428f80851c820eec2d542d385360d7c07980ad0de6020417c82d309e6125c2498fdb058a12b434084fb0bda478430a83eb145227144ee8a5b1cfe29844d58a4d03f20524a2b43eb8d261adc41e926f10160fac3c68bed1d8e4e749d48a8a8f1b222ca868a8b1d8d0fae345950b1d8e1e349d4950c85a70a6c37980ad05ea03cc3bf918707d60b4c15282e11f9e38248bd833e87d71bcc8c3801b00523584848849923590b4e14d80f310da02b40408ba101e602b404082d3053621b41f58ca9093f0d3401543eb815a0be407986f30efe461c14d87170a461264162810d069a0ea488e88af2826268c4cd89a50ffe26aa14dc0ad05f203cc14d8029093e1304695852307d5127e07980ad0536006c01490910de60be417a849f09e612545c684ad15760b848f083f7013e45ec0464abb8de603cc056829b003600a4848849f092a12b417c84f3171a29dc2f38abb07ee17147388d6a95770a6c07980ad093e0be415b8a770bce16542e193cc893f0a6c24f8a778c564e7a24fc29b003603cc379877f015a00a484882b705ea0be424f848f1e96196472c83a9245e0cfa24fc5e70b2a1dfc889429b815a020417c80f305a60a6c26091fb1a550a6e05682f901e6020453485e705a621b43798a7705c2127c2798523171a12b49908737053529de05682f901e6020453485e705a621b453b84f3093f127c3bf8129057e3a7253bc0ad05f203cc0408a6910da1bcc29184ad264204a415f8b8d014a2aec53b88bb0e721dac39582430e8a09345d9836517bd2aee34986f30a4612b466e80a514ee22ec97987290e721cac1218745049a2fb417e92c894ef179c36a8e9c94d318ac2d886850b1a0922454cb3316122cec534851f062a3b1a048c09104423bba3c6ca77157517b605682f901e613cc2498e1a88b7147c55242d38d0e09ce2378249987a0b12056d35d015a03cc16386f3095a125424c8d671a16179c119c6230c8a380a06bd4f307e102ce8fc82d305bd02c60589242815b536c16380f3209601b416080ad02520adc1a688a8815b09cc0798e7d05821a1c8fd84e70a461a0470d904b0dea116c1a0856d235a00eea6d854305821a042de82c70dea0d048bb8ded03960cec15b82430aaa0c8c328922f06424e84135803b12ea035c995403b816e02b40598dc7087a42cc01d90292176419c85b9083049208ca22dc0f31cfa0b0429186810cb2386a139ce7d05821a1c340867b29b61bd4aa095470675035e2f680d71dce09cc1278f9d20ae013c13783b71c9a06fc0cd8fb887d71bd472c857e853b18b41f542739d1a236473b82731d0a039414e878d08b53a167428e969cff290c29e8a4c9cfb03cca6d82c1058e1a0473e84991e961bcc32c8e7a9cfb536c1608e7d1ace1a1434380f309361b742d885431a56423a73ec0f3058e0b0434086f329b613cc24a920b0cb23ae41e44e7b9d720d02695cd2b24b137366e689c48a9b0a9431791f905be068c2a681d69153532c4544d2b9fd6)) (q (ReplayFast.packedGroup 6 0xc8c2df85aa80af02941968057245a023207cc4d324460f6a004c0f9001103ce13d892c81ab0c5404282e28147151c2a2913c81232b2c5678a8115a2518c54b4057814a020417c82f500b2061c02b82c5053202449e784f50145024617c82f5014a0ccc196818700ae020414c82c505560adc19a898901aa03cc2d78ddf0a1604341af84c1051e175415286550e2e34f473a93e1042a04dc0488995134e26744d489a10d46161c33941379e1204da10acd7d026e085434986b710861dbc4ca8227134d08565808b030f1a2a8a09bd50b07d229e2079c68506ed035605282f500ae0b140c3805901470ae42ea8215069a370480d80cb027e53da02bc187014a0cd404082f905ea016408982bf01e6519402b8631279e377c27a8c910baa0a9432a8215077e0d7c20d815924ee183c3488ad7132a028c4d58a4d0b3e2952051c68b0d6e20f43ed848b146a26744e79159145d015e052832d00b20be40408335030e0afc079847309ea13048828d0b05ea0ccca32898902260a3c19185d5054a0a8432c8655235a0a9c9d685b10a1615a40518c9b0d0616042c6835d09ee015c14f8b9b0926194406a8cb118023294351820305c9035634986b7107a210c3ed881901aa32645fb92eb17f1035654693ba80af13d42aa84c1094a445c25a84331c0a0b4c02b899501aa28a45308a4d20ba277206ac04f22061a4c35b883d10761d443c793730f7e1d6406a81c5133605b450f40d590ae366c77b813701aa1d0227bcd0b0b620d7426088d909ee1ee434986b710862654512876f044d1ee66708c1119c61e361018e7689ef542c5a28b4716162d2430d84f689270a7c5fa8c8b25ae321a239c18700b20be404080a5066a0afc079910505ea08562ea8659077e16c2079ca6701e5061e052832d066a0ccc04082f905ea01642f386ad054a0a8432c8f4b054e142c0c382c50d0e0adc69e8543125a31449ec83a7227a08542de918709ea32440868eaf08e601244578afd133a26a44d589a5274a4732239cd031c8e49544988b23132a26dc1cc89bc842b179c628850b0146337402683912a56124c08687b9042a0a5c0488472842b22bc10a878d1c710856a8582148f7335f42398eae830f029417c82a50bce0164356833501020afc0c3918728ca21449a487b90f06011c1d387fd1a7a31420c3c0a505f20afc32c8f4b0bce01641998081030e1ef62dd9576830f0afc0c387b90a5e12dc2bb47b98d5a44920c3c2bf10da04a40c34779869a446a3adc0e926b10b8617085e68e7f162c3128ff28ca332bc5ff92d7196517b646c8e8b168d11ce8bc89aa87d3562c9dd42d385a62712172c3df05c90b4ea5e91fc85532e64239802a823b478c4a5912881ef03dc08e429f961222a43108b32842b4eec53c41d38d8e16444b540a5814a074c10a854b279e0e24a329127011a0a360e19534842b074c052821500b218ac14682c50d0a16c40559072851b18ac26c91050b6216348179072842b074c05286f505ea01642ea862b077e0b4c2d841d3814a0be40e985bd053e47b20e9c21528ca0294154828d058a1a0437a808105f201642f38cad0bda0cbc0e981cb0ae247842df85c5074e0fa2170c5bf20e50a3615f82a9042a5194052808105f201642f38cad0e7e0cbc0e981cb0e6e15c4170934904860fdc0468e1b0ca20e9c06785c505191cfe05282a90bdb0be402c86f5053e197436e849d895e15ea154c21528ca029437a808105ea016415486dd0c5e188c3289195257615fc2a2832f03a649ac1f4c243051a033a154c2a901490f6ea4a830d1d8d0aa617c85e70dea0aa210ac0a50dea01643bc84d90a46262c25683e7042a16f463e832f01190856052805905f2327c2f340a5814a0854379863105f20e2427a82f500b217541df83370b610efe342858d283e51a416243378c5a0b4e055865c842b1bcc10a423f804e0e5a10ac2f9014a18b416940a581020be417a80a5058a1a1c340823f098213d414c8543042a06d419b83db06be3f3c24982e10dbe12b466e83bf07d212742288a29218e20f44058d1d27764e744518a8a893b295451094e313450fa626083bd0f721eec39f880b100634742b343bf85c2127214fc5bf0bcd085617c80a5010208fc27a82990de6085214cc2991409085605282c5067e49e417a82b7042a0be411f84f509821a0402c854307d20d7c24985ed0bce0a7c8f084ad00921d6c1de83bf01221e364cd845113451d6e26087b90f76202c40188430e7e431c51489610a6a4c9c4518d248e7f1ee4405873f145234c4a398bd88e7f1eec421927a8bdb0fa405282f9047e13d417a82c509261a0436f835f23c212b424ed50b0c2a150c2608b23093a228c408880f0f7a210c1de85ed08a21af45a445eda0b23b1c5b5449d94e62dbca448b6487d30be411f84f5014a0b1434383db89421b74169c5e7055316fc32e429f858a02049ec423f814a0b1415b82b905f20bd402c823f19222b2414f82d3066e3ac488e83e9042a53dc3258531034a382ca3c823d1e2a2c145898b0b16320aa458442d380b20bd417c80a5058a0ae411f8c911592534c33d86810d0e448caa194f70c9614c44e289af136a26f44d982a98d32503214fcc9107220a7c379821505510a7e1c8867b0d021a1c191832f24f2550c3ad864b106908fe17a8059014a0b1433d82b90d0e) (q (ReplayFast.packedGroup 6 0x1ea43d19370867b4e1462f433b8a364e6a19bc09b06e22b1219ad1e31aaa182a116c22d13550b0e7f78ff5076e39aa0f9d1e303e600a4161433194163b6c509432da57607542bf431f8a1e14745704301914638f452e42e584ee2122171c38f1c21089e278822683030c640c042df9ae6028405e917085ab0c2c50342d3819a0c7a161c59703050aae34f86e51dc2218214fc29f0c3a187c5d242a7a7b6098a14fcbbb0c4232ea14dd34519ea144c56f4299902625ba145c8cf11f623aa142c61f0c3a2a045bb8bab0b3e2ea213dc6dd0ae9098630f9578845b29540dd8a06844f131484342238d8e353210ad3fd13e90376a6586e101b907fe346936083e70eac4a591e3019a44d20e3ce911cc9061e4fe853513fd060e31188590c1506062a49413214904de53089ab1486293452d8a290a0e277206ec68501ba532a099c301244503ce741886a81bb0fbc6d840a38d02016645682c48077208401d404d84c209a431495a68077536c01d805901ba013443480a32425037606e8681009a0b0206ec03b009a037437991e1054a47e416f818311aa071c141832081bb00ec14d80f3009a00ec0c09441058e0134379833b00da0d0401d81cd00b248bc09990730c4620fc2ec92cd038e0c841438885036a05fc0898391098212bc09b81f3271e03749c782150a6a07fc0c3829f16b9085684b920f08a21a7c34d8c0c83ff4e3c29a8187053e1f841694187880e333a06ec0dd0166061c80a81f904450606026803b01e61bcc1a081c7042a01642a1818105861a1c33d943d09ea508a0c0c04d00761bcc1a081270302324427a937b1a0d07cea2f829f191106b667b836319a503ce147806d0076013402c943d058e0b04ac0811302461a1c33d8685056e34f437982a1054e03cc13d83a3074a0d5416a92ed1b7e36340e381b127fe06a4a7b85d3098243a4050906f035a272ca2f8c89200607e45fe8ca70732324a0d6d38f035a07cc7f881ff04462f7431c91828447088c3c387e107b22e92111cbe1177e46845d841ff83fe460c2618639181e3404351868f22c107fe198932b0fc226da0f9c83503e607fc2038bac83ff0d941b38ba483e707cc8c181ff040608b20ffc4070fbd07ce1b2836703f21e0465f41ad81ba02cc80a818703f227520c3d32b0fc22d3a06ec429080e334a059c36506ce32e201dc04d007602b634082c08077536c05986f5009a061c19d83410396553415580590b7a045c19182c7058202b4753922f05720a2c825827b131604ac00e83ab0baa150c66e865d007615b406e80f903e627120c3c0b30dea0164152806d030e072c89e8545009a085408b82c129ee15c41d38226830f016402680b3054a01b40c386f5067a16f415081170aaa0c8c16382c1015a562491786870cf61a140c881ad0a8e03cc8cb94f7053209ec2608d8d1b3a007479583ab0a1617542a194610caa088c0ff900320d507fe88189950e02014c0ff82211c863992111c8350dfe17b20c3c6f5019f1364291857e816701342f9804d1bb2061c067804d016601649bd86ef10720a1490085d904460f243ad882e8447176415382230756449c400428580b21aa416086850d0e176431691e305090b4e5a785351699061ea6d80cf009a1bcc3168187066e0d0419d81a305a6478c17191a70cb90b8e074842885c32bfc692935118650b4e06786f3009a061c19d862d0682068c190864d0cb90aae971806c853f265c1274187854a061c03680cf0c5a0134160868504f616c42f34187854a01b415086f3053e013402c86ad074e44f40d682ab0586061c343833d09ea425425f42ab809a0a9406793d500b20e941d386ad054a01b415082c10d0e09eca918c510ff90aa61f592c8853f4ec4067c04d1bb2033c02680590bb21bcc41c82c10572088c1d5801d11e5088e917911d1245033ea6d80ce830f06c427a94f6819f088c067852f030d0a668a68355026e446c8cb40cf84461bcc02680cf01964474912833c819f013406782c684f73afca6e4137a6ca31448f140cf8446013415282a1054e01b406781ad00b21bcc09b833d212a09eca7b82c0826f04840948223009a0a9415082a700da033c0d6954100b211b4a3081b121de04dc13dc495030f19647a54137a9ee12fca338e8122360d3412f908f030e09ec09b88d884f7278c1018a2484bf2da47234227a35a179a111d4db0de6013473d42158ae6351a0f9c10d16d2088c75283b51d41061e14b945e826f0ee41dd908c821b043409b83b9077641ea09bce99076a3a52086ce631d3502960c981950e52462c396405798fa12bc744404d809a015c17c86c7224e023419686d5011e0b82026c057009a0206296937a809b015c17c808f014a0ccc02b804d0f120e446ef812704bd013605280570102016402680a381464b6a026c0a505ea0be402c8057021a13d464882a1065a0ccc0408323026e0b142a186870cf624b472385e70cb2377c9ec804d02fa3abc92a88351fde3f2c6a08f70826f0afc02c805705f2029404082a50542048c08f85e70cb219544299467055242c42e281f312bd029602b80a505f2023a052c057014a1e241c8950f024e020417a86f323c2502409b8bb9067d04de197818f16724b0a052c057014a0be402c810d09ea1bd40e88527093904362368d6c814b0be42f3805900ae45547688c9105ea) (ReplayFast.packedGroup 6 0x342c2c5804307d6074c1c183348087024402192511522069a0c1cd3d1a690246048878306320bec2f082268123024434282e306ed050e58a8621168504de7a790128087024409b8043028605cc342818305c22b34a4592d7291d060e379818284334b5c5bb418399ba1854324878d1a8618320a1c14302e6010a0a1c091026e010c01d8687056e2554349814303061b3c545950b151a4e1437e84fa83071a4c10c4143850a51b41428f5322c9010e04882b9056e1a1400a814303064c14a3780428287005446e81370d26024434086231176050c37f828504330cf4943413781221e0c15c82b70632005417d8d0b07d60dd41134091826e09340488019004e0094162947b00761e0c37982870bb61acc10c8a5b060e271416887390e7a07e440043078d661b1ca5986230c090246a3d803b0bb60242143d28321f247ac92f80bf1ea902461268137058a0414a3d87830226045434980910d661a4c36386890b020a1c170cec70f72542c154d2d715190a1e14f86b921b620f4183880b178a11645d3424d90da04da048c6b9107a337494395a51516542c8d28090834f1e940d38aff15e22b9c568868d1c5d069e0d3868d049a30847678c26849b389c52641a785c230cc6928f330cc605248dd4137826e51ec0b9c5db007505b6a609129047a03344994143a1de4432021d545025621dc021821905f60c6480990351e623a7c11089ad20d2093469e9054826f1acc162816d028604dc297817309de0e7c09580430efe3e6c0d34173826e05b418c84ef073e4fb209bc14302da0b14359812928f61bcc19f81730b92151c09b417399ba0cf40b986930fae0aa4143433f895a123c10dc6c7281d050e0b682c502261acc10d85730f06152418c801527de3dfc7148142843704a4a3d8e3500760e0c68585b10daa1b64344821b2186257c1208e371b160cfa0b6c2c52a8a1acc454947b02da519409590b90432010c23b81a707ee41b223bd4650dea1acc363862308ee181640186230c0a34f432e416da8f600ec45482c50226148c2728f8d0e1245cc0da835f026e3374349816c91531e0ca3d45738d8e15ca23bc68908ee5054486818290a7214c9dd45738c4a162c2b94217960e186c59741ef97ae185c5e940c583de38d40628216910b01dc842486994c6270a19ed29315e60cf442cc1f917d9215e15a88b70b3230f2429d35f07a521262c581591a1520be314840b00f60a9a377d0ff1c162fea0eec1dd27761bba151c2a32991208e52683df14512086a7793049027478c4a5860e8b9317244e24811862642a2401d50110052026a4d8e3e90074ce4307480197c6080c5c242fd8fd6207c40382fd280d1ff61868bda8fc313444db47dfa59655c23eecc2918263dd460447d78b921adc41e87eb0fba2c5c5898b0b16220f7c3eb47dda8b20e6e1cd944885fb0bf486f47d7961e42f45884507a776141c94347b9861a533210fc21f05991e963d28af10a222b423d2c51f0a263342048c30f01211e36a32823c8f0f07e40ff42a9855213ee0fc84fa8f07178401d478185f625c23b7d53f04311d0671e874110111d6e11488d68ea70da498546ff983e1bfc29982ad0ea514cea8e8bf30a6630a23a9d58d0ea61d6c26592d71a291d6e35b883b0f1e0b341018c77263a2bea3a9d2d71a5914ce54f8c250a66307237fcb5d14e62d5c7118b6487d7363c1718d0a860f187c3108cc682e727740b9830703f20faa2a3c5470dfb51b40fc89d5099627422e4c9bd099626e227dc5c913250a1e5458af32775086e963821b050e0cfa1cdc50d0a2e2cfa180cba91eea2eda0b9ca912a1a1bfa0b6c68b060205cc4eb816d13a6276c4e38467055a1bf20b6ca85178e2f0c0b69343114505ce27d868b1516543451e92f114ae27b45238a59134a05cc2c3846710461d4a180c9ad137e26d44dd89c306020e6c480451d9552144c28e8b4c860f2a441838b188eb3330411e47418f1e529a183cb6314f2144c5b18b7114f22d64592830716911a460a48f94867f3ac419f4673a816188430d8fad199d151e66e946d0a8e4e14939454794a638fc40487a513aa28844808a4487d7337419e813719ba307c1f593b2867b4ed419e8af2834f42e443b85468287050c18586728287069c3eb86d10286213a339c1a70d222ad22b9c5730b61050e3ee87f10f461d6c3a081430ce61d623adcadf15ce485457c41438e821d640a18149298630b23accd0d242a347a3a0cceb19ea4a8467e471787f2441ca284705851e4da206bc0d703051c063468d488dff337c69c8aff186634945ef83071a2d1bbe4c788c711fa254445f89768dc308ec15346ad8e6e15fa348cc6d18ba19ce0a18c748ccf0afc4fd43f18c1a183c2cb83f08ca300ac3c180ff097d10c62188047013a109c060933c8c9b1a2c96486b70bdb2b54563883d24de2b0a2d5c37b187915ce1a88fa28adb011c0954569813a03ac1ec45478b36440229cc66703fd13de27b851d0a262eda283c6950d32305a27bca830a1e2a1a261ccf11a36143c67c449d93a6395c4e7449593aa14644c944938ac614e472844738c3a1b4220dcef524610fa630e861f17550f6e30e861f13990f6649a929887931c14665432d8a460cb21dfc61d0c3e2e221d2c68d2abd0e8e9978426873331049778ac0871f18b41aec37d26d50d0618588070da2)))) (q (q (ReplayFast.packedGroup 6 0xd941de406d8d6a0bfa01ec03b0bb600f435a803b00da5614021403d85521a4c01e89bd0fc2069c869927b107a45745858f751619069e05890d3034e0c3458a403da4f620f440582a901621ad401e91e90fbe0f4a01ec2a924f620f401e821910160a7c5de929122b90a7e96592d716f1086693d883d1d92202c10c929122ba2eba10cd2cb043100f615480b1157e00f414f8bbb061a141a01ec2a901622afc349803d0a0e1ff41868227a5ae2e0201ed27b108a201441d878f107a1f6c01d83b301624de417083c91cae00f411387dd294e34b2171c0b104c10aa661d806d0d6a010a142c271037d089e36584931942451420787c2835b1b341548284816702cc0d64143844e050a130d57b04c25552170c6b7107a1f6c14f8fad0792187c18042bb81b23c8a145c637292d031602380c4850f18847634277829247ba10bc68b0d7217b494341f5819a45b2092c52b003204946b941dd857607d20c1ca1b098e28720b6c0ef04d104760a48304820b09dc84d40f98a3e105a079c6f11bae328a058c6b51c1a024635a8091056a00346d3868505020b8c2f0803b0f01024600682c50f06175435a80b1071217840798f0f002a42e409581050122003416280f31e1e02c41c48783002a04ac0829465210a18cc2ea946b0bc222b485c86b501f20a0433e85bd09ea3cbc1d640f9a4f620f43ed8105002a044c35a835f083e047492d8ad71e5e122c673916481e702c42f08389001a0b143c181130baa18cc35a86c70b16342c2de92f906be496ca3d9465262622b40ec946b01e61af456b8549107a1f6c2458ce7204e41347fb8ec10442451a058c00d058a1e0c2ea863301623c3c00a82a7258a060c01488770b1e29dc2f084990922125c45693e102da07747f586b1116e4ae407c41dd858a22b424b877f116e0eb20c1c0c5210905b645d86f11ce21ab413440b1801a0b1468585e10162441208ec6f10b7a03e6a6380d79ce21972062c2a7013e02fc12240b19a16012c3198da707121b842d5409189823cbc262400d801a1ad4706400d8baa178404894db11ba02c40628d0b001a524ca4a861b1d8e03e41f1400d8d6a03141bb858d0d06342c058809129b6035c08e919109ea3cbc19e812b008e003208ec0c506ee16341d640d78122536c05888dd018a342c35a86bd107a1f6c349864d03062e6ca0583631042044c72b8ba90c36333a062c16d0122536c06280b10d6a04741bc838d067a04ac0828f2f01ae13d208ec6b50239060e339940b1f5a2ea430c8bce82db0244a6d88dd018a1ad4682835f016213c4262877f02da0cf40898877048616f40ec86bd1076432441e87db0a922b5c763848b19ce38b47fb90650bd63c120b6c6b529b60476882930481af1bc4292838d0c5615a438b842c818b02c404882b50d6a1b1c2c58625023a13149898cab0de2031432494050eb2035a08ec6b51a0a0474058809129b64c14312858b0d8e212443b86b105d6060c278864a823b1784058809129b6047468588dd02da524ca4a861b0a3a3b1a0b6c0b10122536c08e8d0b11ba0ddc315816d03ba14749dd41dda9b6085c18384310a4a451c749416d8d262374a45886925910476058809129b60474315816d03ba13046ba931283bb147446e869325920d7c36586bd107a1f6c46e868b136e3eb45b08b5f257e2c420b6d4db11ba522c1bd411d8b16189419a40c58c4a1b1c26093130de231f42928f6125760ce42988ed7253102c62ea85e101220ad405882c502520484685838929b61ad41bb8e35018a0a2c4c588dd11020772058c091070634141c494db056a1ad408e86af0b1205b415a86c7016105b69f0816d05c104761ba927b108e1ec404894db11ba0e2408e82871d8d04761ba811d0122536c1c4927b108e1ec419f907114c6276a1bad27b1076432408e809129b623741c4837506f721a4763437594ea556431c9294823b0e0c1bd811c850f0a1c553433f93ee18844e4433d81220c1ea6d86b52609031615a86771c6a0314061956f11c50b864fd930482db02349328d6a81231e0c35a809100860054685837f06be162c46e838924f620f441d88470f3643243d8816d05c20c1c19e84d317ce41c45ba433da4f6211c3d88307107a1f6c7d68bef20e22df2183cbeb20e22de2170c6b50122010c46e80150b160b4693d883d0f3647f431b925304523bd20b6c693002a1b9431b925304523bd41828a6502922c7a048cd8f00da0052021c043012205b2126c61d0c3e2dda113c61d0c3e2c2a0b6c227049a00ec16883a102d90b46142927b107a1e6c34982a9250e3c4c34992870a1649ec41e879b1016475477a92d71dc613e41148ac717da4374445835f25a62b346288cf28553337430e861f16ee3bd496b822918a22eba142c693151654349438cdd03fa2e043108c0a849b542c0d3803b0d96142ca4593a325a60d7c1d088c514e9089e113824d050a5432143d07117d90a1618c82fb10b2404a126c24d11ba3b1a126c8dd07b649ec42387b1002a09340fed27b10761e3c41e879b23fa3b8c21f86930bd24b5c1568ef5059a08a40fe8c511206188466d424da46241c45c04227844e1b2ca4592932746262c1af88c514ea0e8464f422791ba069e349927b250e20f40a192dd0c3a2c2a0b6c2a90f7102463c18091002a47f431b8d0b198205b2048c0150c4a) (ReplayFast.packedGroup 6 0x432400a86c70b7a0adc0d691b118550ade35c88470f6220ec86483190dca18fc32083271dc60ca407082b704ee490454d42b798462a74484890b0a7a0c040a491e71f8637dc7be415f83de005436381430b7a277c0af8ab118d2167c638415f83de103c92092d7165103ce07985db03de237415b86930d72211c3d8883b0f1e432441e879b03de00542f483db02be455c193832907d603841458bcd0a6a2f52145d0c127ee529c6a5415f81e60adc1ed86930d722114402883d0fd61f6c0a1828b02be2dfc53d8b7d2632365c0dd83d525662dea1edc6930d7220f40f793c525ba272215bc1ef02860b8c00a40f383de00540a1840518a208a407982b72b3e07bc00a859103de00540a1927b107a211440282d107b50fae103829307d10f6e1ed92dd07d50ade0f788dd03de4f1493d8ec7107a211430f879b100a3bd41f540f398a244342c886450c4e1b1c29286f10c92197411e80f3056e184a207d4a7165510162ce86b50bcd0a2e34986b9108e1ec441e880b0c3e0a2c965928f154206ec615428b96420a2c53243eb96fe29ec5ba8b7316fa135429a905285c30df4170435b8a4a0df496f84e512222e8c2bf835b22ee10a21b1c6370be90b8e292870885c31bd486b8910854318d415282e083df0a7c0f7428b8a323b1a0f7c28b24f620ec864883d0f361a342ce836305420b8ca768aa50c2e2e0c0f79051179d0f8e27b838786fa05c21b1c28b24f620ec864883d0f360a84171915d15122a1c8288a7a85c72bdc24a827907b50a8614581430c5a14948fe863706c6449c800428b8076050c2a582e324f620ec86488431032176c14593150c6e0c3c34981ad0b0616dca82894107c62a6a145c2e302861b1c31386f31b4200ec2ed854b0d9a49ec41d90c9107a1fac3ed86b505420c541c389d505161a14162957102261272145c28b08ca56921c3d27b0286152c17186c70c4e1bcc6d086cd0076176c150831513a50a8641d90c9107a1fac40583eb080a250431b90730542103c1c383d52269103e33684650b4a2a0c0fc8a6c880b2a2453892cb15e90fae5438a6f25962bb2145c94105160e1a1edce870a320f6a1f4d0590a324f221edc50d15350b8e17186c724f620f40a1937b0a164b74763829f07b50f8e5768ec514dd0f6e93d883d0fb61fac422880502861b1c9bd852902be273c93d883d0d261a344e989d509a2114a0afca7b16fe2de45be84d1240a3ff40af91c685c7152c0a142778376473a126c5db0a9907f629b8ae0835b2bd4550905115d905c627291728287010c05881431445010e12680b1028654340218ec68237046c1674043835a010c01e814301621b2c0b8946d26b63a4a0b8cc6318de1a5c265853726b6387a021c0430c3206b40a1803d0162280415a814301620b8c162811314b2050c93d883d0fb61b2c30a80b10d8e05c445d8484808706b40fe81430162010c30a91530d723b8c41e88470f361ec49b88c1d0a7a30920fec03d0162050c9188aaf002a1b340fe41ad835a02c40a1803d2a1a0f8a0d6c1ad028602c430c8a58835b050c01e80b10d8e09dc1f482b5080a22dc0d683db07d506b636382b5116e165c46181ad15e50fa6363814301621014021862907d222ec5794043807a1ad418c80b10286010c47c93252ad9101605881431a220fa21f5d3171d8d0fa601e80b102860f8eac68ec687b70804436882e84ef188435a8277028600f405883db13ae4c1408981718d961b3493d883d108e1d443d88327148e0a3c0a4817101510f6e058923884ef00f40588143140107f659681fd29c503160628b548287050c126c03d2b41085e34b8dd082cb0da42444143828605947638ab9133506b6363885707b9050e0a1821702ca00f493d88470f6227dc8d88a208287185c0b28a270286148c30a9192828706b45648ec7042e050c0d68ac902ca00f493d88470f621a4c30a82b500da27dc12682c502263db4956424da3620fa210bc165133506b60b28143007a286c15a89f7058a044c93d883b219220f43ed81ad0982473c23d9162835b395c50f416582ca2ba45c34165835a2e1c288851f0c3a49ec41e880b2b26059480b840523321fec2ed8aec835b06b42918708835b06b430e8693042d06b65c3850b0e122b220b2d49d2b25050e01e95a102860f6c1f581ad13c61a6435c883d108e1e6c3d8816507c506b61f583db028649ec763883d108e1e6c3d8824d24f6211c3d8883d0f36185405893710359093630a8a97049a0c9c1478263045209dc60343eb807a2a9c01e83db17d2050c00a80b124f63b1c41e83bf0f36106c8fe92d7045218dcaa98c4c87b72e1c28f83db02863c4c34c86b9107a211c3cd87b107c700f400a907107c618a49b843e38d6a229c02143db807a2a9c5c343c9845242fa0a1c3c902862c6c34c803d164e1ae442387b1107a1e6c5358ec702cb53e40b291d482870f2458d8699007a2c9c35c80b10c2a22440a143c9970e147c9db4205840a1e121c6c36519290cc6acd83308707044c6f0437b9b1e1cfa1bac027295507762ca81dc86c71bcc474433f88de4f5a174c6c7224e24dc0468447254e1b4c36b81b105d10cf6185866a86730c2c49d430181c643c217fc4d10e190bae29a8ba885c34c5431b93d285534df44a0403d807a0a7e6a19314843314e4943403da9b600f20d3c4d508a2)) (q (ReplayFast.packedGroup 6 0x9c413a903f037e065c88b8155097201447bd4275a076018c81e83bb1cf203bc81883b5206e02ac820827108720ecc060834d075212940768fd10ac2039c78b806f01a202f46c38f7b00a2065415b8d5d049f09947b541bfa076018c81e83b5206e0eec73c8045069a0a2c81a4155a07610dc03780d1037e02b61fd840321de40e2031c3b32076030403180ab02aa16fc81b84b5095e02b48f18f7b207e03bc07380ed2072393478c805120623c5c7e8819b0e3e1ecc01983e504da17a4192902c80c740ec06880c1017637a48208063207e09d481b8dc1069a378c2d987bd094a12d47bd819d049e40c407580f11e2e3f442af82b71ed6012c9ec42b782d236a49ba428b817a02fc05d8fc50641093e05e80bf0176093c78b80491f8a0c8481a424fa0764104138903f08720344060806f12261fe481a86430bd220ac1fc824e84eb018c81f903b087203441db8e7901de039c07690311e2e3f44208819b0abe5212031d03b08720ecc06880c1017a4b9caa484af206e40e41d483b700ea0ff4013801d1cf2018c07780e71b023f448188f171ef6066c1388051032a4822133c0ab206d09960ae816104b747d47d2419b9e723fea0add1491cf10466044815d253d02b673c903b076e370481b400d801a046414580ad08f617642ef84c315c641c49ca92ca815b11ec0ad927b108e1ec4006828b20e20462006c119048e142ca6d819b015a056c111800d15c502b617c80ad2415066e316938e82330464a6d811915ae4e3c5e486050336056c1118ae283372f249c7811915ae142ca1a809b257904669c7811902b62f2456b86cf025e0a2a0a2c2b7261904be93d91cf107a211c0da879b0f6253fc193828f028a48ec132411997922b5c28595691b220c640a585e50a5d04163638119261e1894340867d0cea19fc1fd8633048e16ac1bf83791132545c39c873d00a604bc134872b1ce200e48c091090eee1f140cd8104825f096c9be902f0f89046633e92f90d8e1894319824704ce48f41f0812f1be624dc0468e710e8a1dc439c8119014a24e432a81e51b46362439685f104ea01446e140a5814a1cba312c5df1715184e9a691708c0b2e2c2f1c5e3007517de0dd83130f621d5c1958705266517b62568f3d0dbd170e36386291ef116de8a19050886311b421892068b5716c436a86888b1b51dc50343d98b621634817412382460f640ea45a5a47e4522088c6830d0a04422c7c03b06310b3634f82cd295e455a2c0d4b124ad045e17b81168afb0bdc02c45758a4e1c2202fc0db00bd10ee36c843a860f0c449d74233824e08cc18385688ae7194c89d456984460052119c5690bb608cc2c886af0d8e2cd2119c46d046515a61118e1c8aa734a4613820316c515361d585c3222e12dc46642558a4e15d2118c23104aa1dec9cb43c98cde0f244c645478d1e4e1a27cc30b10610d8e18c808c85bf1bc4292862d06c61972144c4e505110ae611889dc833f10d41fe8840830300d402d955d01b63f5202cc03b05f6176401d81810d02016418c814a830300ec17d86c30076060417d819f291a4d4a0c0c2b91b9e13b401d81808573151c01d82fb0d86401c29394410dd600ec27c82b9057e0b7a2a3c03b0a8e373c27681808a8f00ec17d86c30a7348dc80683ae89f718bc27d419f857e13e20c6c18f033e0632297c8ad016a01a416280bd01da4bda283c6ed21a908fe00c823e89f702d40b6806885bf48dc1d783ad0aea032c00e82df183513e635f871a85db19e417644f180ca37c47b34259852609620fec53503f9067e0cf90b488c71ac423143ed8a4a139496f835b25760fb42a942d1857a0b42265c8150bed127634d920e892711047f9448f96620c4c53c448b8d1a46e2244c535023a05245f244859c2a04ec1af83d50fd911ee23d8b4f0a1e2d6a23dc50d28b90326064814088ef26d41b489b688c70af46ff43ed8c4e03041f6900085db1a0c34382ec88a71a3428d8752886304f4640433b88c60cea20dc59723550e362ce926d06d20e3220bd2b7054d103e4c885131375101635a84d50a1a4fd45078d9720390faea2789e687b7146428684cb15c10a2e64b828a84ef0dc413b43018d8e31ea168c4752395049604a8124823f047c86241238192032c32740dd81e6037411180150d6a04ec1f7807d02450ade32d8f5081bb088c00a86270d8e03cc7bc82230d6a03cc00a852d05f6408406e412385f6560206ed47b058e048c06e428b98aa143462b42778c4e14b4217857d07de5602111c0f3007a1bcc01d852d0c5a088c9bd91fd224e18dc046865d0bb63c3493f8e1284931bcc316837d1ead07be1be84a2835b0f3470a415f8c3e1e1a08ec1491ff903ce0a181ef002a189c363859d01e616f40af87030c8a16448868c51201e4a241ea82290bb606240f7814324f620f408e86cd0d9e0c2c55684d510f23e5c1c58248823b49ec41e879b035a430493d883d0f36047426a827723ee2a6a08ecc23023a2a720d6d27b107a1fac0f7801502860b445f78a9317e20524871415f835a1a4c35c883b0f1e4324185815e835b1a4c35c88470f6220ec3c790c9107a1e6c0f780150d8e050c07985bd048e10140af82b7064e0ca48ab819701c24d04138843f0d2600542f4828b112a06b43218277105225fc399428b81c20a2a15bc3b30d261ae442387b11076) (q (ReplayFast.packedGroup 6 0x44025834d1a7e02ac010801f0baa253a055c34d2b01017e38c872501b6013c296807107f600046f48ffb22fa54640558f17206241048e98131087a09ac3984011a076004481e805f021202dc50840bb894a129c1d48447207d02de05b834d2076046473c8011207a017c0838f7b021200042b0855b1fa240fc22381a50752129405d8fa51f32446438c91491e2e05fc0eb40bb82ea438205bc1191cf240ec008903d00be041c7bd810908f240dcaae8713230a02dc2b080bb1fa2129406840b7aaba1c743ea87190fce135c0cf84a5016d046602f80012101042600083b5077640dc73c804b00c9041e02f8011207a40ec0008107076a0eec81b8e79092212642784107802240f481d805f223e40fc2ad8a1081cf420473c40d19f3237b47d2405f802240f481d805f078640dc1e58e792aba1c743ea80bb033e40e4a8090ef0b7e0fec8208439108102ee2b0855b1fa240fc22390fa80bf365c1d9903b08f200041e583c31cf240dc76c80352aba43bc04f87152072101c3da805e80230f1c0084063a3d639e2008d03b00220fec03140b78f8e40e2008d03b092e40dc02e8479000228448408e79006a55743898715230a1ed41b68011068a40e43e39549094a12d481f853b026a3dea02ec001076e017473c4063892e40dc00084111e2e049c04f4061800247aa02fc34506d900e621c8437208241e481f403380020182002c6850cf6125c0ac400180663c5c0738e7901d6001481f80011fa240ec03189752b6a017a019c005207e00047e8903b0abe10dc03180d10066115c3e89221016e022401c8ffa816f02dc7b580011fa202f41324033a07610440199036816f40ec002903f00023f442af843700c6034401b8169016e40dc01992cf011100ce81d80c107f6100c49990388003000406080bd017e382c0788f17206200cc123824b205a07c411e403380661c8c05e80bf0182382c78b80ed1cf200bc81d80d10b9a059c045903720720fec4994033817a02fc0608e0b1e2e03b40198e78816f10449678d84800b51d481d80b7206e02ec73c955d0e26461425784bd207a3dec0029034817702dc81b84a5000240ec06880bd01ce03b478b8fd1095e12f481e8f7b0ac2065415b8f6b01761c8c39291e50ebe3e644ab8fa502ba37d205dd03b1b0a05740b090e11f4902de81d80b7087202ac82040b7816e12bc81e40b7a06a02dc00080bb008a0d347e2917a816f40d40008e79016e3dec173917a816f40ec0848fd1000a041c3a1400582123f440ca84a500c640ec0688139105a0b240028319064602da084c4a50002018c06080bd017e382c78b91490e2646140848f7b1f323e9493c81cd2695042600082e7021236d205bc5611b9612c2000d03b0002055478b80b7206e056c08c8de9087210d48209039096e12ec20f86028233055478b8119207a084473c80e91fa240ec2b08db90302410405b826683030014001815b094a055478b80e91fa203ac818800104e23ea425e8f7a82b751d400041078faa43aa05bc119207a084473c81551e2e03a47e8903b0ac203ac818800100c6060438c871d0ebe1f5496a819f208240e41aa8107016e071419190351bba45442df8dc882ab056c05d80c1000202fc0aa8fd1212a40c41088e7900c6094495241bf886a40e20adc00120760fec0df4155842239e4017800100c640ec25887152442093c81b815b02a9093e1088e79005e018c2588715244240ec05e84111b0a3e141274211817a039c0768f171fa208440ae816902c2096c7b5421181ce3c5c81d8211206e104408c903d01da3f442b0806301a23614393826d8faa117a108c001018237a41a683c50a9906fe20190390822547c81b415b87f6100ca8f903882ab034405e8f85049e022208cc001018237a425783c71d7648da000d03b018237a481f80010ab640f41e380ef1d760eba077c3c7096612aca6b403380c61692000d03b207e10dc000803320720d540778f1701ce03ac73c903104e209b40839041205a1f4c942923f083e40dc4ba821081df40fc00080332072046473c80ef206209c41369041230240b208cd03b086e018c0688db700c64522019d03b086e018c01987d30fa248fc3db91d92442046481880eb01de056c78b4119a07609c413690352082046478b826720b6361427f815d2a423e9208cc0e71cf24104031903b015640dc01a83fd04220d141f2836f044a2022019c0632076034422b84031e2e03acac79030800340ec81f843700023c5c07380e9020e39e47e8903b00c6034402787d30f9e48fc019800300b5041e031903b01a21172000d03b207e10dc03180d100de00047bd8051033a06fa000d03b207e10dc06880c1017e02ec0008fd101da148473c9031009e09d442e8fa5206a041c73c802f2062018c81d80d122921c5438e92210faa055408c427580c640ec06887cf08ae055696a841104ce4102000c06f207640fc21b806302aa129413a8033009e000473c80ef20620a2c81c82bb04a309447fd428b809e39e41e587c684eb018c81d80d10e261f3c22b8411080640dc81c87c7078a545473c4155a07e065c037903b086e018c0688155037f1efc3e780ad08ad05560da8063009e39e41e5892b125e12d42bb4063a07603046f483b300c640f41dd83b51cf240dc07780e701da0d3405590311e2e3f441d490410ac2) (ReplayFast.packedGroup 6 0xfec02140eb85f63e9a073c0e709821af426d80eb23ee28e2075c83b2192495a073c4c109ca136c51d8f11148a20ec8648c8e819f565c0a140ad8bbe3832044c6390bde218c9a0400581ce17542f080cf01120014056862b0de203ac44f80ff10ee42e401d83ab018a3802069c69b0c72034a07fc5e10bbe03d601d930481d703ac315929881d717842ea862b1aaa0f62073c0cf000a148c79540e3941e285c1ef8a0881bf208c53040cf81be1e0c2ef85d50bc248dc00286f1019e15143158f790baa178498290b90755037e2f08089015a507431586f1011a06c401d827c8113177c70680051d121494056862b0de2175436f91f30cfe19f434081050b560f9c04440db8c363b1a002c5df0009034e2c38619099616d2068c69b130500160688005066603c431586f1260a46f47068f3703aa36940d280d30ae2053408285ec81a702b431586f11ec24c2466080c4800b0344078862b0de21e0c98282c112ce3afc7068d9d0d02001419640d18bc200ec378862b0cba17542f080ad0c56023c09140c38d36163205dca292a2626aa05bce010c8d02b62c585d50c5616c42f0833481572ec431c8bae811318b4216900100fb03ac5e04079a8824fac1c8406b837a36cc072832a80c738048d786f880c314948e4405f8ede000202ec2f529de47e40bf826880b7179401d404f8b06057a01cc3110526260a01acd6f05e500ce06181ab022200aa017c44b27fd0046303815680030b1c0088033005e016c81b80011ef603fc81d8119006a439473c80390ada3c5a01ac5231316126c8ef8577035e4332000d03b00c239e400081011f4a016c81b8de9009e557421c8713208246142e384a51f31000602d9037005e40f4000803507660ee4073403580ba3e9402f81071fa2016c81b802f006600442aa8001006a1c643af8fa11e2e01dc023809f02560cfc1c582c080bf016c81b8033002200046f48063207e15bc81d8119253639e401c805f1e2d018e02e8fa5005e40f4000928122321c64031805b206e557481d405fa7be435404f405d9bda017401785770021017601990e0806b00d4258405b80b6042473c405ba076017478b805b015a00e6017903d0776452438e87d50e321d7c38a922101a600cc008855508ae10dc21a903f20724bec03e819b1f4a40c47d080391fa10176017903d2076042473c80df0776034402e405b869a00bc81e800101ea03fc0808f7b1f4a066402d8f17078602ec09a87430faa01740358e7880bb00cc81d8001013e00bc81e80110aaa037c1dd805e80b70d341e180ff1ef604047d2819901ea00bc81e80110aaa02ec09a91e522321d7438c8fa11fa2489c73c9149077640ea017c033005e40dc24b95a8805f40ec017800123d639e40278437086a40fcaa49038805f0004008803323d639e402e8f17005e034c2aa83b30782016c81d90370e3a0464136405da07600440008033013e14949ef805d09ca136424b8eca80bb00440008033013e14949ef91eb1cf237a402e9037009e10dc81f856b21e9017601995a8809f00cc0088555023255746ea8840806700442aa815d009e3c5c023817f02f63f447d2819300ba40dc81d80e303821d7491f955d006639e202ec00100ba37c473c405d809e3c5c0bf8fd102f63e940c980110aaa057481d80e303821d7491f805d016d017e1fd841f037e115a02ec34d009e3c5c0bf8fd102f63e940c980110aaa057481d80e303821d7c1d9805d07761b6481e84970ad60e4ca7f805e809f036c81b804f1f4a01e4055404f809e01fc0088527268d0176293857f25ce227a027c1311cf200bc06d9037009605740088175039207447d2804f1ef6477c81d8089015a0172044d03b1cf20eec25a903c809f03ec0cc8e7901a6013c037903b0112461409c8135086a129481c83c30f8d022681d8e79005e034c38f871324d202248a4903907f60ecc1dd834f207a48a43e34139833246143df885b04d60b2418b90348263036c81b81098002012c87940db82ba00040318dbd207501768a480d31b750046008903707860172068c7d3247e02dea938ffa8023004481e903b0002034481f855b086e02dc7e891eb1cf25574240871d02ba1f5408c8840816f000406d80d1207e004481e903b016e3dec02e928122321c64aae83cb1cf102de00081a123d602da068c0d11fa24a6c00080d11fa2069481d80b79cf202dc0eb40d181a2447c7bd40d181a2041e0308e7881a340ec008903d0ac2038c02e83b32aba1c6438e875f0faa255c0ae811908bd004681d800101a2018c08490371fa2038c02e83b32aba1c743ea81070232004481f855f286d046600083fb0822027c78b4011802242e402e84af09de17746e44107821240dcaae87190ebe3f440718011000237a40ae8dbd1e2e05ec0c28fa5032607042af903f095e041c2774109879a0172068d03b00ba03441e6903681a3034494d8e7881a3000405b81d7034640d205bc15d02fe046202ec011000202dc81b80d1210239e402e8fd109da129481d955d0e26461425a8f7b1f32036e7d2817505ad017606880b7206e036c02e903a81b7036c01d82151331036e00090811cf2036c05b903702ba40ec08481199b7a3c5a084c1b5000237a40bd8185020f174c8ed40db81a2004427a40d1a07a004464880d10dd64b32068d03d0022373a05bc0112b52))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c00641b9a386207c0c9880b0d2606dc0a68cb50b0a168c1af868b100e4e2c0dc8889061627e20dcc30b13ed05362f48193238615a434594db029a5684403414d8a3205320dbd1c3101617a40c985850b460d7c2b481010d1615540db8495100e536c46e41b78d6a1554a6d938b139255c419c4193816249ec41d90c90326291a0c3ca01054a4c320a6c50d13410406345861b061a201c286824702021554123814d0c361ad4345830d100e0034202850d1ca218e45248e0d0466291a0a6c6930d1614d44e9861b061a1454516927b107a1e6c4038279080a27a419c8c83030d04064d0915913a5038e51c8513133d02a60718a19015202c450940e3829a02a60db81bd143206e41858583037a286437580e3142e1b1c08091e10a1602a40ff861d1412510428385c1133228445058489141d040605481bd14321bac0718a1713961764188861f142a160ca6281fe815306f450c86eb0646167434680e3142e188c36380b9020247846c884fb0a1627842ec8319142a0c2c1a08daf0c3a16841478225141202a42128eaa837b167493d883b108e43243d880b90d6a038c43f887d0616473c35d916323fa0a4414a843f032e1ccc41486430b66179a0d7d18f20c1038e0d780e30c7206e62ec8a1481c706e401d89f5061606f450986170d1a17a427d81bf133220445088a0f0a26052447695170b7a038a0dfc1bd09f606e401d89f50616284c30b868d035e283c0df8a11200e1f140a585d922dd06fe28685350dd106f601d80b9037204044e58a1313ea0a4c11841b98bbe06ba0dbc03b13e906be0d78a19017249ec41e808f1016207c50988a32a96185c2c2835f139617ec9c58330835f266450c868b007627d4189927b0d2620f442395670f62282435d803b13ea0c4c14780b11426185c16f94cf1421066e771853518a9061637684e703023b4c8fd85230d8a15f433385ad1dd1060633c846d0afa1b1208bc4e727123bf205cc1170172061436381808173045c4e280b9033626fc06e852d24f620f442387b129b626c40d789bd0e12270c16f828f0d7506be4dd8117265227120ccc83b2192064e29a91628303045c4e280b90302066c4df89b5030a188c7bc89bd0916470a0c2c19b137e271434980b913864ea41af938b08ed045e08b8185136a14444dd4185822e02e40c285270bca0f3c02d85bd1376143c0a589b7288a0c6208bc0b9030a149c2f283cf00b6066c4df86eb095a270c2c2861703021a340c989b50b7a26ec9ab814b1372045c18c4193936606040cd89bf06ca4b820c2c9bd032626d428b8184832726f437580b90302066c4df868d0a5a12b44e189bb0c2e35a434d8192830b06140c9c5d9138106160cd89bf136a06040c240b98326176405c851d136e26440c0819b137e271493d8ec7107a187430b87eb136a270c17189bd023a26ea0c9c0b90a3a26dc0c0819b137e27040c989c50d2a49ec763883b08a6185430f8617219226d44d689c30d8e16f44de81990de60a9415489ba833306044d891471c65064e4e085e5136600ec4d8819b137e02e44db83670a3a26440c08eb3074a3f1c4da861f138626b43638507137a12244dd40b9833626fc0d789b3017249ec42387b11076432441e803b136226440c0887110de064c8fe9163239e1aec298843f036a06dc0dc82711d12487c22d89b483271ad493d8845100a26f414b8198817327140c981af007626c44d98991033626fc3b685d91372270405c89bd228e146429b84c90939064e0d7857d05ee064c2ec89c3138226bc351819b137e185c0c0868d0c72103c90c41af835e17944e241af835e103c0c0819b137e1ad407982f524f63b1c422861d100a26d46cb8387137217244de9147264506be2f289c5033626fc6ec80f2830306040d789b72b2e0c3c4c841af8302066c4df81af138a06f44da8217137249ec41e880b1abe0e844e041bd837a0c344d641bd835e27140cd89bf01ba49ec41e881f0d260604366887306160c3c4d8899105ea32d4ac08277138506be2f28181807606020cfc4d326d9066e00285df03360a5c2f089b28337271435e8845100a26f42f0808f007606668a391c71375064e3758193152a26d20c9c5df137e1a342ec89c10bca26cc3b6861d111a20340c992491375064e17c8181861626c205cc6ed1322129419181810a3e14744da84e7261202e463e418193220c4c0c089b5030b3acc2f289b283030c8c35084a5030202e48998f611f0626cc26089b706ce1f8c29e89ba81733cdc05c41818a4a51fc7f48e891366130427385311dba26da0b4c631169500e634f803882cf164420d41658a3605920b0c44d06c1057e0fd925482b71a343a9415987a222620abc62d0745055631181f2829b177c50941398c2e32d2082c6d3020904d6a518c2c82633c34000412382923c048f741198c324b92088c37d1b2e13941f6843b27be45dc7c44109a0e20c4496887a8820f18d4986856d04d1040650981f9139503fe3e0937a81cf0f349c580e709d2040408389dd0c3e03fa083c10109d2039c4d584db1486139452a853709822e4c52d861d0c2e28a45308529263225641ea8a4d140e119c0dd85008203039c27489ab09b6290c0808b9314b61a349238a4c8203039c27484e527a226ac26d8a4314aa14dc34e89dd062a178452d868d243503fe2f08a5a8087) (ReplayFast.packedGroup 6 0xf740ec84a5048e12d425790ef1fba3ddc7f1819d1eca3c1c01b8fdf01b2100c045872323ca1d82004c3dd008a005c03e801f08da4674a8780490012054c057808700ed02be03e919d2a1e005c236801f008a0f740248009027d021e16981db02863c247f38af88013032c49980771bde027c0d082fb081a3d947ef8fe31e0e3e4c0048fdc80ef1de425f404987ba005c00f8049034a06c417d809f1fb101261ee9420808b005c6fd807d003e011439b80771ab2262c0244077803e0bea022c01f05f60f7400b807d003e37ec0ec80450093027c0e38542808b01dca878d610092127a01fc07d0075005e093807d007602bc29583dd007e005c31a809b031a09a201fc52b288e01f40474017803e0c64295944705f611b4a9983dd02ba01f41238395007e01140c68f31002e25d40438e9e815f11b41a69532813f08b4079935a806700cc16183b50389024ea9b807d1aae3ba2019c0331ccd01f61e185e5003e4b4c36e8f8f00fa344c17d81292b5a0b0203ec2a525a61b746898ed91b2e3e3c36d83a1073a01f403d8c3c80fb09a403e809e80f700a43148599047605b2017c6f31dc9007e017914f005e01eca6d84db1b2e0ad400f846d015e126c65483731bb2024c45b80d70396165444240938d621b5406282a727c208e4046809305b63c0a06bc01f1b2e041415a86b108da22dc31781ee815f00bc03d8d97003e1ac423686dd0dae077a03dc4db1b2e041415a801f0d6211b4a2a807b1f1e428c86886dd0dae0e140e88d13292207ba01fc7472a6500be15a82c50c5e0ad410082b5005e22dc01f8d13020a364461e85950bcd00fe15a802f116e04146c885930bcd00be0f880af03f6007c16484a50e721dac396803f00a200bc014834316aa47748f88729125203ec39d86fb03c6079439e92af0e8900be2f986d303fe083c883808d05b200bc06b420f8be61ac47369127011a493416c8e710ecd07fe39685f3059212942d99127011a0b648e8873d1ce21ca40f1876704de1d920fdcd13020a0ad42368497240e0d34298844720360e540e586d305d24e4c884826305064a9c0d886ee839711b40e5815083e7449c0f941df83be03120f9c5f3224602320f8c2b5040204f468981051b220ad400f8dd90bce448c8309490820b0ad416282b5020a22dc3198d132851041633e86d72aca3d7c80485d50dae3d7c33e9565056a007c25281f1011a0b6416d81050592019c3b882c50e5a41b439e8e7100ea474439b87670e520294915826f01f648d4926843327fd07c60828633003e53aa032c5f3119201920f7c59b03bf006c20b416d8c1a4f7430840af920e05b4032407b86e63e3a019c2c30776071200fc6290d8e1ac423682b5040222cc0e985990b2e01ec1ee94ef003e077c09e82d10066409405782f31b063e0430740af8d8e4b14151860e80f71b1c23688b30b2e16643148d131879007e363846d1166165c15a81d3040218a435894ef00f6007c09e843109b60eac40980cb258a3e04179407b88da0ad410086290d62086c03d80af0caa1cd20efd3f10435075e5988a7903762daa0e8c13d08ea072c16886b1231a3c0a0e5c3c3039507368b2822c8397009c0e5812120fd072e00c806708ea04f415e80270d62072c8cf84630be636b40f641cb8032019c23a82bd004e007c01286b1187a44b40e5865106ea111c9218e17020a0ba46b541cb85ee001492d41b3844647a20c1d503258e098a08ac1832a1e358408a416588b219b40b24115822a53820c1c46d233a483425f411580320074a68813e81fb01a403380c10365038e697936f0c3a335a048c0fd012202c4a364091800a045407e80e30122060c763913901520e1c3ba418381fa038c2608183271256320c1c0fd227202a407181830396074454594fb25d24c520c1d13902e33e34054411581fa02c452c40fd81fa290477140fd81c603f47f5959701fa185c0488ec7061e3f8207ec0e3293a13041af817122ea02a41b28a7e81c70244a4c87731872185c7638773187215a435a94db06164aa2048c0e30e0e0242071d49f0a22060c071850b0d6a30e4262863106fe175c75140e3a932038c23f949c81c7038ca3e949e81c7024407e84c101c6026c14e40e381c62ed4349874c81c703f4260869727520d7c8ba409181fa130404880e303ae131c34b81cd27520d7c35a917502290736679851315b9038e04880fd0982038c34b81cd13524ea41af91750285073628984cd02860e1c5074091839a077c0488ae483bf144c0488d0883af0c7c67241cd81fa13340e68513293e075c04883871425075e289851f143d073604889a481fb03f47f581cd09820034522851103de28820e6c6b50a1a407207ed41307b603f42669211266a2bdc31c85db21b103b605a80ed1be2077a0e4ce531d4907161618e6907723fb20e0c2f70bca137402c41bf932627240dd89d4837b083c456919c83731bac0dbc52d0855064e35482bf06a221442e093bc82d70c4430f877d02d64a320c3d12706c5053630e851b06d20e0c16241018202053430b80b1134a49ec41d884721921ec48d88a010076291c2ed85350dc6295a080c14d0c2e1b340c981010c4a04bc0c34101a38604040a68617015a275a0c9c6190c2e02c4511414da386207c3498193036e053465a803d2386064c405814d0b0a168c1af85550372)) (q (ReplayFast.packedGroup 6 0x28bc99d91ee80171bac005403180e201cc3cc8031008347bc48d40318fd201c403a90e2801705f4215800a800f149c0039167001755a403a806f00e647c40058d71011635e2005d1f129ce026c2e881c3048a023406683f4800f1bb403a806f00e6001c8f892331ae237f49018443113d001e03d94ad0bca18b403c800709c215f4163400780f252b430a815d00e201cc9c480d70062001c020800b015e09747d98faf0772396a005c52702ee3fa2003d4ad00f24e24018852702ba01bc039818f000e073c98080c50016018c04f85d901d6225446880d311bd00c62d783908017029c005807500de03143008f3f1e8e00c472540c5814e002c03780731c8a3c940188f20815f029c005807100ea3f3472f8f5b00623f2203cd4ad0dda02bc03c84eb018a03645fd841d02ea3be203cc0af024e149c03c40afa95a5204057817b017203ac32c809e81d721ec1498874813f01d403780731e5a027c78d40d780de01cc48a88e71366249c49283110526236c2a340afa90252b4038806f00e602bca40852701ae52b437686ad09c215f4038807301d609747d540eb80e201d47dd40d98a4e05fc2bf40d7a95a149c37685dd09d603145fd91330c4e4aec0ba83492862111c77c839d07f1031637684eb0a4e52b435680c502ea15fa062c07100de01cc057cef11df2027e300936481174d3c3094087a5e647c203dc05b113901ae8038d2c8093167435a822301e615a406e807d009214ac035861d01160024469807b04160d7c2a1809f0a2e135422886bd107a21143e488050832021c2b3409f8b3a01f435a82230ad2022c02480f301ba0024469807b041601ac30e835f118a18a446586b9107a211c3cd87b1013e31c49b88c2a813f012411980f2811701ac30e804501e6012403e808b173e0d94462823317a9022e0358045009201f404f8b750ffe1a4c045409f8d323b8c045c0f311c2145c30e852b06ca135422886b9107a21143e48805083252fc043c07f036a50aa035c04501ba01ac5d582eb008a03740358b770d321ae48ad883a80d701f42ce86b50a8603cc2b480dd0092088c469807b0a56167435a800900fa01ac2798ca880d703cc35a807d0092088c06e859d001215a4469807b041601ac26a8d612a1e18a4388840b0c16184431b822927ce311446b8c0480f711c4237807b024a00aa035c223009203742ce86b50012232c35c884310323314604806b0d4a2d02035c0f3009203741198cd4809301f406e800d010e01ac517944d011630244a28c852702134c0cf883d1076211c366880b0fb61e3c3d884830cda19c40248ee30e164c6c19385a7225e16cc21f8896811703740358a2f00fa5134006859d0c3a067c0c4406b8116222403e859d0312022c1b382ff0cda134435e883d1016169c04388470f622114402800d26da1b34035883b0f1e119433880dd008a301c04f80dd089e3b8c29d8327225e24fc4b1409f85fe134435e883d108e1ec4422880510761e3c33485690bd2027a045c08700fa03740458c7f180602bc96b8b3c815f135406e8c030ad232f43ad8c508117022c03e859d0311022e26a836508a21af442187bb0779021e006807d01ba15a411186b5193a021c0458c4317d630dc30e8c310d32114446286b718b220f43e494250825022e06e8223111230d417f8465188d021e03e82230d6a327400680dd18923d8ca9c8a2e80fb088c03e80870116043c05793f91076432492b808b015e021c06e82231892085c51740af844601f404380dd01e61ad462280eb18c22224629408b811603ca043c0f3010e022e11186b501d5021e03e86930d7220f4006830b107643240228b8701ba15a41f588470f622114402878f0bd2459467385db00920ec492b809f180901f6045808700fa003430e93108117453c079408780fa187411180f3008a021c00b8ed907420d7c4628b94810f088c043819b145d021e03e861d04460da446288890bb631c203ec22301ba01140438c4917122fa403e8c4309a21af441d90c920a2311a043c0f3229e021c022800d0bb6022a04fc79b06164fdca5390c100d60814193408b81ba022c7718535196d022e06e84d10d7a20ec864808b181a4904603408b8d260c2c268870b0d7a20ec86491570a762114402856320a2211c3d8884310320374035832704e2333449f893d1dbe487a043c0dd008a2eac03e800d0bb6012606e8c09008a250c4a282230d6a33549bf8ee323fa211c21f86410f624c443668327239e03840cb921f04060bec02f404580ee012402286b5024e4c12022c61f0d26091c46e9287278a49ec41d90c9008a187c0438a710672155c8b14087a4f6211c3d8907080ef536c1114049861a1a4c006861f250d011630f804503f20c54763815d07d101160ae80f3062a187c10c94db24f620f442387b107d24f140b5928e806f00144c584d90a4600247b0870907ce01da004c00900fa01149df8077006e005c0ec4045806e005c4c581d8806f007c17d800900fa00dc02293bf009201de00f83632b39012600b801f013d011601b8017003e262c04f40378012005c03e801f1b8a01149df898b0092284c845803701e618741cc404980fa007c0244045808a3c1c004801700fa007c7ee8fdf080600dc024cd59038e42046ee8fd8806f284c0798c8a8013007c00b83dd00120bec04f8045002e) (q (ReplayFast.packedGroup 6 0x147ca7681090cbe08a415c898304fe2982031c68f1b2500265148061140e02e44ee90710f52167410380090a3628da030c06102e6297a030c78314b602e42c194db13e60184a78846a80c31e0c52d806114522774004830d08a628da030c03b149a178452d868d00c200c4296803f146e25644ee846514c2536c1868585057227cc34f931f1de9018601d8a4d1356018c0308d97146e11940a48513061e167c8dd8a550a62137c7b04063949a26ac0a48513061e290c73f85030fe61e8c8ea8061a9b627ca004ca5b006226ac00489dc809f4f44018800c80830c8c0568a5b006228dc01f8a2906d2146c293870914c20b547e3403f8c5e026c70a80410b7a00fc0768c8c808300c40208a5502760f5451b8a4d265a1fc42ed88652482297a020c52d006228dc1e7803f14aa32442428a4c807f026c2de93f3191a499c0a54031824e565c07a4009817207e4514868d0a3e0c5412c8a070076176c0278a5e800f000c52a80b91452145c52d8a610b0a185c346889b106220dc40787cb103a1fa40038a37001227740fc94730e0228641af836b01ce128c52680df28a626ac05d90e70232438c20a8469045608bc0a381608013296c5308a29000e28dc30b868d14aa145c41b87e90012290c29b8d511499002601f8008800f295428b86170d1a510a001c007107a000a005cf790091001e3cd80070016000e93d8002801721ec3c1883d0f36000ca6d8223121e01c40398308800701ec43d8003001621d2001c87100060c4c038806f00e60a4c018804104ae1b2c0b787550f5e4a3a018c0030376223c01881f9000a224a020c4090f5a4a3a018c00305260c4c037807304a610243d690708007000c450807b1156002c452889d00de177c2ec88c1112a160c2e7400b8062223c00280410016018c4b6807b12360c4c314889d0dda000c043842b00c2148c49f807912a5018e020889d0dda002c049809f00c6224c18980790856148c443406380f601c403a806f123e022c30e8e0f06d2018c3f7409f8a262274376807b00e201d403791b50fde1f2c2158523013e247c8db8916813f01d4233851300e6048a049c629113a000c04380611105010644e86ed001601c403a806f00e6024c41388250eae1e8c3f880a1000a01042898e0f236a1414298808b06261984981816f0c3208d44a4408b913a1bb4001808700f6245c0458918808301ec03880730081024e44e86ed0126027c050c07100ea25cc2898e0f236a14144ad8abd12c9027e03a8073013d024e44e807500e61fc40028093013f17f404f40938006021c03d892112e6261c18985130d1a213c30e85bd1299002e0018031117a002c44e86ed000622e4043807100ea383c8da88b1116a022e29180928063000c0388075006222e4871800b8fe61e8c005403180f621ec03d8e2500621d3a03cc07500de18741b4854700c71f2c07c40118d1a11ca005c00300f601c403991ef1155001e03880788007227403d800700060bdc001801100e201d40378f3501423eea001c00b0022018c18c836300e201d4037807323de1e8c7e08f3b1c42219c0be817b02ee3dbc7f28003015e1b9a001c07100e647bc3d087f100ea000c48590e31209000e038807323de1e8c3ce879302ba1a7c156830b014e000c045800d0ab211e408d408b8da218548ed406380e201d4472891d11fe0c348ea87a10fe2438c48d4011801601c400885311b22018c47288ff061a475492e915680c73644008853100e201d403991ef29761e84334869f0fe21424482401180e6022c031801100de3c9c0bd94190632418a045c08b013d02860bd941881170044050817b00c605dc34d807100e6506418c887b011633b2050c01100c6028435485b300de01cc78f81a920563c7480c84bf09c6478a050c5b32a01022e0398fd71bf2417c2af80c50c722602031c0110116182400586eb0c9208f401480b72951004600580630022002c03180a10482090c06693368143018c005807100de180430480a101a63bfa050c0630c121804005807100de028477d80d38dd6197432492aa818b002c37585df0189028603186090c02002c37580a10bbe25ec34680c4814301c4037855f0cba192495591411dd5018e03880731f6a018c05091f100161bac311944126ee0fc2062c07100e624741eb88f712f647bc30f87a3298a1b42050c07300e23edc05089810c72027a050c07100e6440c0058fb123e2157c2ad8f911f6603a406294b50846028400e8946818b01c403986c11f55018e03880731f6a1bac31b910323e2002c038807300c617fca5a8f91018a157c7d840c580e201cc48e8ced015f1a6c04fc5d91129018e2228637220647c403880731f62018c2af8f9101d252d421180a1003a0fca031c07100ea01cc48e88f7130247bc30d879f0bf1002e005809f00c601d40378ef91e9235e4ab481791e163d142af888e813f002c04f806f00e635c4a2090ee813f027c35486a72a01027e04f8f81015e493c815808b0d8e468a057c00b00e201bc77b409fa69a43bc363944080c7002ca1081ab034a3be4a7f90ee8017002c8f886eb1dca003404d806300621f6404f893f1236254c185868f106e18742ef896c813f1bac038807521c614d43f88865013e245c8ab846522be23fa04fc07100ea438c3f987a300f301cc8f7406380e201d4039891d12d2) (ReplayFast.packedGroup 6 0x3aeac6832681d303cc34c86b91dc6211c3d880e9236214d457540e98d321ae441d878f108620645b28203294a19bc2dc40e781c2065c02540df832615f206cc4491aed03368f4804529e9027e04d86350a4e0cdcac0813b1c0e0334065809f261a402c06bc09b0d8e06b414e40d38d8e061a062c68d0c3e0c1a061c0a3029502ee41987f71f3d02de62d8c788167275c30d8a58815f27e42878b8e814f149c21540a18a26201a04fd2970315024e8988564811707f4794406f833a01ba000c5e10bbe1e0c31980011a2605a4012947a8003178401285df0f060bec31985d50306022c0ac85e10bbe023c2f080050162177c2ea8001026a024c0008a5f0406300460884510391024e05880050bbe175409a8783164a2cc424781d70f4e14d42a9408b8bbe1e0c70c408789aa133c67a407b804a15a431186c7004a3de40794037856a00dc13940798b66080c09890868007000c142407580063572039c0031f5101c6001891280df000c890406580061cca030c0032561017e001884a8097000c90f402d80064622013c51d09ee41c414c4025803e02a2011c22d004306fc022935a803f008400f8023069a0ad401d802d004a55bc7a6802a804b008c1a6803b056a47fc00f8021004a012c0304025805a0d34682802523fe0ad401d80271d1d00b61a691ff056a00ec0168dd3019a07d46cc82f2805b0d348ff82b5007600b4025c0cd03ea0e9c42a402d869a3414012913707561624436823e804b47fc15a803b0d8e17cc0d782f303ea0eac1d484a500bd0086011834d23fe0ad401d8021004a04f40858dd30f8e1a240fa808c804b341403284b911661b1c0f94021804600842dd948c8043008c00f813d215e0d3401d80272221007e011834d23fe0ad400d8021004a00b433e85951c6a0eb48f183ab1b2a358471580c1003e14a43169000805b0094682834d23fe0ad4016804b00ca12e40f9868880cb374c065814080970d348ff82b5007601941d583a904261294178805f0095019600d834d23fe0ad401d844103ea023417982ef04260bdc1d68007116e02c41cb404b804a008400d834d23fe0ad41d583a904265244178839705ee010e0588006805b006c1a682b5005a0eac1d481d31f7900b601080c1019611041bd8ff30c4e3582013c04b1b224c12011c02d004e0d6400e82b500460d54021808d06ae05446f386ab06ee179a021c02d06b20d5c00e8027004600a415a803b00ce010c032886b02a207d41d7404386ae0d5400e8027004600a415a82dd05b2379c10d8e71051900b601d806f005a35bc034402d805a00ec03781f51bb20b6415a804301de0ea2021c7f500aa1d9c817924c805b01bc01d802d1ade01a43bb876b076a1dfa016c0031bb240bc03782db05b20bdc15a803b059201c405e80cb0322068c0d481b100d20eac1d49117006615dc87e825f0b6611b423a8c91043a4c14016810d0c9609bca97876900ea2132016cc91007655bc9328281005a519470a804302be02e2021cebd1d6a3b042af80b2805b014c01587e5005a011c8a3822d039a057c02191fd087e393c1728e6080e3376403782db23fe0ad40398071258212fa038c07300e2376401d82f7260901d675e84391d8501c625b902f00ea15dc378807101e209ec32e40759bb20bdc2368c91115a1a0c03782d9007655bc1bb85e7253a3e0466c864b03ba00cc3f2914680e701bc01d83a9019a0c72038c03b0aee1bc412a81d480df47fc15a806f0f8e0ea41d6808d019617142dd8dda80df47fc15a8071096a12ac1798073074e4e4c0374073a3c60eac04680cd03d901c66ec82f7007601c403083a70bce023c0028f37006602c4116406187564e4c030407180d222b4060927d00c20eaa037c2b5096a55dc2e5955680c30ad488a84b90b8a555a02fc5b305921b1c3fa81af2726015439e82db0ece1cb4137805f0e521d9492681e103ce40143a2405f9a9e4932027c9fd03762912020c551243a01041b28ccc808316a490e8d26807f02fc06088ee806f084c11d895e80630be42ec805e80131a7c9834007806e28dc3478031000e1b1c2f48009048e018450382d50172226c02080050b7a293414d89ab14b628a40a480110c3a0cf43d1954f0a7e1504181830505220a541588dc2806f00c400386c72b3a0022018c00900c201bc521803f006200da01fca5500c2281c51b80730d1e013c52a8009000e18a40308a0705aa00fc0568a2914b6004430e848b0f4613e442f83c9101e1162037ca550012018450382d5094a16041168031007e02b451b839f14520cec52d4007801201845038007146e00c401b8a4300de2954116858080df01840048007146e00c401b8a43135629840028a5b149a1a3430b9246806f007c01b831905f607641168fd8800f29840378a550d1e00240308a0705aa01c452d80070c2e00fc40889aa80e3018405685d5045a297c31c80c280df01bc30b800514b501be037868f0012018450382d506a606d40208a4d135611948e28dab0a623a24514400980e2296c0048a3700c2281c0028e0d14aa01ce4d58489149901c60048a3700c2281c05c89dd20e21ea4103806f8a1e2932004c061140e02e44ee90710f5200c44d5800914b61a3430f92ff149900261c48061140e02e44ee90710f621ea414982d5145218840048a5b00c628dc01889ab0176)))) (q (q (ReplayFast.packedGroup 6 0x11c1be8529084e10bc1f7804b0d8e365c33c90c303d60bb4acb8047013a45fc02082f50069012e3438fc5008e3efa021c37d0a52365c75140419c92050423884a0807b1ad48f5803d260900c69308000803f02c4005c00b00f60122005c03b001601c44f6400b80761ad467d800a802f14d4000400f81c2012a005c00b00760c2c500400b807602a4a7e86b50d7a211c3d8883b0f1e432417d80150d8e17a44f68a0100e2455c385931b064e02e421f82711cba03843118f7900ca13d403c8642800b1bcc152862f05520006002800113f90016005803a800300142ef8001148d002e2f280048003001402180010766007c4f440018172003c0448a4b001618bc1648001001e16cc0c18203000a0c8c18c86eb0d8e3d443178deb085616742f287890662410a007ca490bb20012005c0050dd6002c2858017095a2c440078bce802f002c1648323002e41c40fc87a91016142c00286eb095a176401880050082010e2f280a8802f002c285800505920c8c00b803121ee045c5a64031a8760c642f280c2802f002c0028001001a049ca1e883f073645a42be400b8d1a002c4e983070171003e2ec80891799002e00280010c3e185c30e89d3149606e450f40058086001c02c8005002a188c363800b000100160038693001e005c00290dd017100160078017000e000406d8031000a023ca88800c8063005c123800700c649ea00bc017001e001c93d883d103e202c34980010162009452381392b2e287cab08a2c802f01645c7800f000e49ec41d90c900020c2c8e791fd22c618e45e680170aba0ce41048030802f01645c7830b000e473c93d88470f621aec07088f1107643248b1819723fa09c4007863d0002057403a400f800e49ec42387b1107643244218819107a1e6c164869300b200040ae8017010a2e3c478830b239e1aec8fe9163032e09c4070843f00be01846e191c1001e07a40a78a0c810b001c93d80170002021c70680630c461b1c0424087802e001c93d88470f6201646358bcf20e22d82042cf790089018e42387b100b20412021c0011c1a291a00bc00724f620ec86480010086018c2958017010a348c684870924ae3462042c00100c6021404d838f004902160428063000e0004119852b24f620f440580870e120c2c8e78ccf1a4e06d44468170810f00040318017000e49ec41e880b012e001c00082331992346c4468086812f49ec41d90c9012e495c6614097800249ec42187bb034e021eacb80a8810b018c0038001046601646348c47012e4d9a037c1132609018e021800724f620ec864800100c60c2c8e79163025e06d429880250bb601bc2938f2a80df0c2c003800d10a6287c30e8a4680c70004003805918ce31ac4fc86c7200e31944448145188d017e18590bf060a19bc15982b1029e1d2c3a487f900be16e43214059800e01dc52380ad0001013e012805880730d9c05440338c461b1c89b886b047609a42108b3680631b2c1a393c6800300c42f28000806303a4003400181d2000400340118d1a187400890ed25c2443c387866f043d00060008a47006602e401d80a9006204cc4fe8a2d2496031452589d30d8e00e42678a450a0e287c0ad85d9149100e60188033145a02e409980a9007627f49258a4b004a27a406289d30c521b1c4d091cd0c3a287c2ec85070632060c52481d9009e080c7e940338076009405480010dd6176401c81c100b2060406981bd00c607644d0804f00661afc01280590382037c6bf811480c7009402c898b01be0f7201cc5d90dd600ec41c803909ce14e201cc03b03b215244d0804f28263f8a000c00101d200c42ef800517a22bc45b18d1f27a2178405480250076309c636869f0072500c838897d037610fc29d87a90f561ebc3d88793100a018c1c48cf5010e36cc22a85d514be154ca52864105960abc03740638efa1d445e8829319a21bdc0428e3b00c60354999866503ee03dc16740e981d200942f080e924f6211c3d8883d004a050c07c803101f604144e9804525ba03b4078851c820b2d745e5907118cd03eea6d80e981e603ec0588c2500e24b5c07440fb81e602c45ae40f18d96050c07c869301e649ec012883d108e03c43d8804521ba03b408590710a960a6207cc10501f6187450f80fb020a185c07c85250e12292a07dc0fb00623b1c285810524f6211c3d8883d1086009407c81430bb61c24317838702160b7c2fa82a1051e18e435d8c68821700c45778f6919e50426012863525b213948b5837d006e449c10641058162291a07dc0f9016200c40798c2516ba01c496b803b1a4247f455b8ef501f63b1ca8682e1173903ee11486150c6e17acaa88d2281f303e4191927b108e1ec44d0804f29bd03e614f89fc81eb0a3c94c40f1892a0f8c5f640ed82220a22075ced50b7103a60b98d2080630c3c18580e915562bac0188af129b603ca018ca6f1b2200c42ec8a9b04062bb2074c30b01620c3c55585e315e1036e18680da80bb0a94317805c80e30b2407980712b1a0ab416480150d322cb496b8c7718a208a4a1c86b880e303a416480f3002a1a6435c91fd1dc620f441d88470f1e1ec4075879b00e22bec6288229218101c6138843f0bd253e40cb80e10c86019641487f900ca01c402982ca81d30b2400a80e901da0a3c31180ef8de234ca076c2c901e61a6435c88470f62) (q (ReplayFast.packedGroup 6 0x5949948a2e804f49ec41e87db00da395c50d40238286367c3178f790de2008c2ed8027298e02343b8929923360152013c0a7283a0fdc44f802902fe18ea011c03d250600fa00ec0dd0042007c011801d0052006c15a82c5023e42e2011c0dd004249ec41e880b004e207c30b858511460d7c2fd801f0036008ca6d91271bca0034ad08ec6804f007c01b85250042006c06e802300660114a32805f013200ac31a8027084e441c1fc934f0a4a536c1f08f370cb615ea013c001003e49ec41d90c9107a1f6c1af802701223eb46478ce8806f008400f801b0d6a037493d883d004600cc022805f013201fc15a87510b3a00340238027012213bca6d82c500822acc782811301263b1c01b808a808f008c010801f0036037493d883d0fb600cc022946500be026401580b5056a211c3d8859d0002011c55981d91e0a1cbc8938063051e0cac1628c73273227e2031c1570bb6498c06c405f803e006c010863501ba008c019804528ca2d52023c021003e0bd41264045ab02027c17a82b52822026ca0b930d261e44ac0a2804720da4d3485a4033804218d468940238066008c00f801b00421b1c2de86b509de0e7c0008e15001a037415a927b107a1f6c423863529b60b140898e57008227e42fb84a915a500ce00f80230002008470a86c70b7a006c06e927b108e1ec441e87db0d6a536c019805f008a27e411b806f1cad017e00d86b1056a1b1c162810707c218240814045851e568419340338042007c06e802324e2536c2ed80011c2a006c15a927b108e1ec441e87db0c6a109c2148099008a00cc14782c50226395c4fc8f97064d00ce36d85db0d621b1c2de86350066197434185990816532409e854f1af5012e93d88470f621aec77991fc808b007c36385bd003649ec42387b1108620641e982370d26160c2da86bb0c6e0a3c0ab4023803e008406e86350046344c1b883810036009c296809b0d8e43d424387e50cae4a22013c1d10256121a011c01f0d8e16f400d834b0002007c1af801b01ba49ec41e87db1f5a008ca6d89f880470d7c93d883d0fb600047d6802307aa007c010813b00361b1c2de80dd145e003415a927b108e18d416281130bee4bd456940238d8e16f400f801b145e000493d883d0fd642f4515402180ee009c01085550b3a011403286b5009629f401191ce8097009c0108555003e49ec42387b1107a1fac8d88089003627e408e8000804f012c031805f238601943458027172e02bc40340278096018c02f91c300ca1a2c013800d0109009e032802700c1012e031805f2386202c032861f008a01ec030804a80f7011430f85bd000201ec451888b00e22d4a03dc04506be4fcc6f280b529c9018e03d8233011e018c000408f810e0112031c05f24f649bc032868b277202ac8fe405f8aea023c02f91c300ca0ad4715804500c6122c4e6408f8aea011493d88470f6220ec864815d00ca023c00d8097172223d48e791fd0d76458c0708271032e10fc03a40978b3a033404ad1f70001023e012805e811301940228b9124f62e24245883c8097149c378801f095a005493d82b5107a202c02589f9029a2c9c5c4954b189d021e025801e804f185c30f80650b3a49ec41d90c90a4e1c24000938d003e473c64781b5290e2f1a010c021003e009c00d8142804f01942ce8001004e144c0478087271a3b1a043d27b107a019434580890141009e93d88470f6220f40328095004e3b1c30a8086812b0a6496e8a7c811f1b1c00080650a26023c76385bd077d023e03280010a263b1c044c61524f6211c3d88087a3fa1aec31b80f4804301942ce8045172200848e74085a6c6276a03ec261100d01ee00d801e80f3176c00f40718a1e3b1a032c30b2b05018e15a8a2f029a2eaa030d1cf1d8e3b8c0da850b1eb1017e02485270e1215a2025c4e5271100b636a82a504d202d436a82a504c64abc1348095261a091c19187670be61cf4029826f248a012c052922b249a1004016404b8d8e0c8c197831b011a1ca41fa941d23ae1d8c219802c808f1b5c36a86c716aa539c0c54043826e02e200fc025003d01062a48041000e010400d8f61073e504c8b240419b2203cc000801b0082012c8998a2f134646fc4f54041a82644cc003401b8bca006a01ad1571851006e2f0838f016a365c03085490036010403e805f0a5200d402180fe8083018402f801b0a52365c2a48f7f00820e3c023937a80c3018436c86350c4e0d6a030c37d12221a1c33f801b07fe51ea02fc01b187e5444093801b1b2e152402182490095016628690cf27ca1592025c3190095010e0218f7e80970bec8444047816a1f02021c07d1ea5010617d822d03b23f8a01ac0710a65006e00d863506fa365c29480351d4500de36694db2b0d00d600d863506ba026405a852906fa10bc1068e151b2e175c0849321006e13a401a4037893600dc89340358a92048415a8001091a05448ee85f30ed61ca439087c105ea07647bf8f5301161ce4397927b0b42058c050883c8037006c89393188037006c1be862706ba01047df8047006a048439a404180361a0c92980358a521b1c2b9401b808653bcacb852906fa12842388627084e10bc1ae83ef0096365c00d823d019202ea00dc679003607ac04e80bd008200d2021c37d0a52189c213842f06ba0fbc02380590602010a02cc62706ba) (ReplayFast.packedGroup 6 0x18e40018031003a004c4f891e3008a188c007860b0d061a142cb8167222e032c8d482c4803b00dc2d98639000600c401f8045007a279402280fd13da163c8f1803d00723abc01089f113d6188c755834d1ce5003e1d78f730059000e0018037007e010405c800700be1a6c02d8583007200ac3a04003800602e434d907104061eac3c9881701d5000e185803f0c6e18e400180b9006e16cc00f828f001e05545ee400f805e18bc32e40038172160c34d8203000601443e64003801e080c00182cb002e1a342c18029055e080c31f86410d3612942dc881b0f620c9c039832880071c3c3c988670f56455c1938329032e000400e92410006010a014c69b0f161e44a52400f8b0618fc320869b0ce2003c10194a50f2a2064ab9400f8ce21a6c00782cf0f2a00a440c80530b71003e01b846100c20114028812d001e14c425f8040801f1e9c4c28195001d00a6387879310ce1eac373832901ce0c9a012c02900490186031802480bb00c42c7404f8046010a00ac01515b5009e018858f004e4272014c061009d009e018805d2142009c756401b8052006a002c185000901ae014857880d300a4ad040678052451a032c4e10009018e35f800480c31aa4002405f805227e202ec0290631016e0148a0080b300a450140558052277a024c005008e1bac2ef8c150c3e185c30e8b7900923062026c01515b1012e00a8a6c809306dc6014047802a2a62022c0050d860092021c037003200c42c780b91d5a407c112822120ee41142e292c68083013c012403d807a001ca46951a802f009401b804e802b005400b803f146100d600285df16a1005e05c8017145e000400285e50bb228cc01480050032010417b858f029627e40628313006a1a44002804105ee1bb45bc90d51805005e0028d9113ca00a44fc81bb0626005c3d34025800a17940124041800a1bb401284eb1ac9009600285d9004900ee2ec8004804b00ec00c802506321dbc0214019a6ba0014483802500760c64027852f115a019c03480a326023d743548019017e02f40a982c50d0e0134a918f090106264a01ec03d000900fe2ef8004807b1b6c0038037009e359201bc5e5000900d630e800b074900ce2db800080570ab436486cd0406529c166879109fa0002003c0050bca176426e80310d5200d42368007069a00cc6a9400789ba016c01885d90d5200d48f18363024204a441f846d27d21e5c36e86db10720afc6f39117005638040034035806e176401a403789ba0f0c8ce403589ba38c48ce85df0d5200c408a4033819646a4737402b9a26105c01540319b220012017c6eb000900b606580c1018e124a014c05b0009009e1dc80a880470eec0544021899e02a2001c0e50005007e1858dae803b1a349dc40038872000a00dc68f17b631dc66d83111a75002e1b280a8800f112432e4005800e02c40028555003a00848f4800b00021af44228805107a1fac3ed8005003e1b6c00d92050a6a11940898058801700745184005804e007c00e8023000a1bcc6374005800a002c2e1801a804f002c00d8079000a1b1c00e937f00d5008e005801b000a1b1c80388470f6220ec864801b02ba02e400e897922c6537c35d91fd087e065c138829500e9007e00e801b0016001431480a7003e008c0258c6e8047008c00d800b000a029c31486c71bd601e400e86b526fe34dc35e40238332000200fc29f001700a405880230036001436380b9003a002c00f830d108e1ec48388bf312b2020428582871815002e01180b10016006c03c80050d8e007435a80270c463de469692f5147e453c69b8017219500a6058802300f202e400e822717b5008e00d80ad0042007400d80050c461b1c7bc91e9004614b44ac927b108e1ec405c809517a641c46374023803a536c76680050c46008493d883d00361b1c3458f79001a01f2010c0230035007e03c801d26fe30ba00dc143000a1b1c2de801f003600a493d88470f6202e400e802f0bc247a40168a2f17a600849ad928f18dd00b600e801f00361784518801d003e006c2f091e924f62114402802126b600b2017c01d003e006c05891e9053e4d6c527927b108a2014016d1c7000100a6058802901724b5c00e89ec8053007403c8a56804f4b5c05c40058162001200ac5130001001600f8029004e0054002801d00363374a868ec680530054002801d1515009e00a8005003a2a2c0028027003a2e747634027802a00a2010d4ef022600c200ac01d14b218bc00a8021054a03ba010c62f002a1bc400e804b14010056080801d149d001600a94db000a009c803801d000249ec41e868b003e035c0438cef0042201c18589f918f2312c17e863908f9008600e8021016d009e00e80011d9a009c0168021271900b600f801b00e201844fc4027a4f649bc00e868b19ba021c92480711975005600a8c3b000b007c016801d0172001402e802f18de0c2c09780e3004e4f2c9dd402f800247dc013c01d098202448aa91e8800b005401381b3002a000400e86bd107643243c78005185200d4a538d0f074234b2016c01f2b2e00a493d883d003a1a2c0069591100d00a600e80b280431bc4185804b0c2a018200ec021003a033c00f4027805a00ba011d597003d008601080230ad201242e180f28047007c010801d00ee0ad41628dd90046044c000927b107a1f6c405801d004e))) (q (ReplayFast.packedGroup 4 0x15c033400d807e00c400689ed0c5a00e42c1800d00061a6c02e80190062052c372801f10be2184035880b102e034499885a6801f017400c8031029600fc316801f0056004c01280078006001a005c031002a007401f800b0052003c010801b0b061a8c0018ff9242e1b92005c0310d36000c372800d10be004400b802d1016002c71e401d802a00fc00e805d003202e401780391d56011484f8023004d00be006803113d9005600a80310d1e00fc52b89ef144a001434f861d0a360c2c90c401380260132016c013009100ae00980468053004c01a40258026012a010c0131069007e01790e8803b004c1c8401b80262cf200bc013180500560098a328023004c60a400f80262c72006c00304064d0415588610cde2d9a003c58308d50016001803b000e18b4317800516da006c0098cfe800b001c01d8003006e18bc31686d5004a01042c78019001a00141c88065071a427c0278eaa800f00ec00780030022295c00e80370082163c00c800702963de400080150a1e005a00ec003001e00ec52b8011006e00360208007001a005e05c8059018a2762008ca570022294401b80131466008401c80328023004c017869f006e163c00c814b0dbe43547bc850b071a02e402c8a2500d20042009c007002d003e001803b13dd000e2d980370c6e) (q (ReplayFast.packedGroup 1 0x2c001814b0c5a007c01f8031000a00c44f789a700d200240a480008007003c020805d003218b4006869b0006052c372801f10ce0c2c3d88329036a) (ReplayFast.packedGroup 0 0x37000200c401f803b0172016c02c800700a9000601d805d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36118 : (runProg 6 (evenMask 217) (s36118,get4 s36118 0) p36118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h29 h31 h63 h64 h76 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7501 u82 82),(R u1 Z3 1)⟩,⟨Z924,(R (R Z4832 u12 12) u76 76),Z924,Z924⟩,⟨Z1927,Z5452,Z1927,Z1927⟩,⟨Z2755,Z6477,Z2755,Z2755⟩⟩,⟨⟨Z263,(R (R Z4004 u12 12) u76 76),Z7727,Z263⟩,⟨(R u71 Z1167 71),Z4926,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z5654,Z2151,Z2151⟩,⟨(R u121 Z2960 121),Z6814,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z5049,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,⟨(R Z2316 u61 61),Z5775,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3322,(R Z6932 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z691,Z4659,Z691,Z691⟩,⟨Z1751,Z5216,Z1751,Z1751⟩,⟨Z2507,Z6112,Z2507,Z2507⟩,⟨Z3534,(R Z7262 u31 31),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R (R Z7535 u31 31) u82 82),(R u65 Z29 65)⟩,⟨Z973,(R (R Z4852 u12 12) u76 76),Z973,Z973⟩,⟨Z1959,Z5479,Z1959,Z1959⟩,⟨(R u62 Z2792 62),(R Z6577 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z296,(R Z4051 u84 84),(R (R Z7787 u31 31) u104 104),Z296⟩,⟨(R u120 Z1217 120),Z4961,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2187 u122 122),(R Z5681 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4455,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5095 u84 84),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2370,(R Z5823 u109 109),Z2370,Z2370⟩,⟨Z3373,Z6974,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1799 99),Z5254,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2579,Z6224,Z2579,Z2579⟩,⟨Z3595,(R Z7312 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7596 u28 28),(R u65 Z62 65)⟩,⟨(R Z1073 u93 93),(R (R Z4872 u12 12) u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5596,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 Z2843 63),(R Z6717 u82 82),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4099,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5000,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3116,Z6878,Z3116,Z3116⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4524 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1658 u94 94),(R Z5141 u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2417 63),(R Z5918 u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3428,Z7012,Z3428,Z3428⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1846 99),Z5275,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2646 116),Z6304,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3663,(R Z7364 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3883,(R Z7656 u31 31),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4899 u12 12) u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,Z5618,Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z6775,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4176 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R Z5021 u109 109),Z1376,Z1376⟩,⟨Z2274,Z5745,Z2274,Z2274⟩,⟨(R u63 Z3228 63),Z6900,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z654,(R Z4592 u109 109),Z654,Z654⟩,⟨Z1718,(R (R Z5168 u84 84) u109 109),Z1718,Z1718⟩,⟨Z2472,Z6020,Z2472,Z2472⟩,⟨Z3473,Z7069,Z3473,Z3473⟩⟩,⟨⟨Z811,(R (R Z4801 u12 12) u76 76),Z811,Z811⟩,⟨Z1885,Z5303,Z1885,Z1885⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6392 u82 82),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3713,(R Z7449 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R Z7508 u82 82),(R u1 Z7 1)⟩,⟨Z938,(R (R Z4838 u12 12) u76 76),Z938,Z938⟩,⟨Z1933,Z5457,Z1933,Z1933⟩,⟨Z2764,Z6512,Z2764,Z2764⟩⟩,⟨⟨Z269,(R (R Z4012 u12 12) u76 76),(R (R Z7738 u28 28) u31 31),Z269⟩,⟨(R u71 Z1174 71),Z4930,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z5659,Z2161,Z2161⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6820 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4341,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z5061 u84 84),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨(R Z2321 u61 61),(R Z5790 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3328,(R Z6937 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R Z701 u94 94),Z4680,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,Z5236,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6160,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7278 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7565 u82 82),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4857 u12 12) u76 76),Z1023,Z1023⟩,⟨(R Z1972 u104 104),Z5488,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2807 126),(R Z6589 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4064,(R Z7811 u104 104),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),Z4981,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2210 u35 35),Z5689,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u121 Z3047 121),(R Z6847 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4476,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5119 u84 84) u109 109),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5830 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z6982 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4747 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5260 u109 109),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2585,Z6244,Z2585,Z2585⟩,⟨Z3615,Z7332,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7608,(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z4878 u12 12) u76 76) u109 109),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5601,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u120 Z2855 120),Z6723,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4121 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z5005,Z1341,Z1341⟩,⟨Z2247,(R Z5725 u109 109),Z2247,Z2247⟩,⟨(R u62 Z3188 62),Z6886,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u29 Z609 29),Z4531,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u1 Z1677 1),(R Z5146 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5968,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3446,Z7024,Z3446,Z3446⟩⟩,⟨⟨Z788,(R (R Z4771 u12 12) u76 76),Z788,Z788⟩,⟨(R u99 Z1853 99),(R Z5285 u109 109),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2652,(R Z6316 u31 31),Z2652,Z2652⟩,⟨Z3672,Z7371,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3898,(R (R Z7688 u28 28) u31 31),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4909 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2102 57),(R Z5627 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2940 57),(R Z6788 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4208,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,(R Z5029 u109 109),Z1384,Z1384⟩,⟨Z2282,Z5757,Z2282,Z2282⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6912 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4623 u109 109),Z663,Z663⟩,⟨Z1729,(R Z5174 u84 84),Z1729,Z1729⟩,⟨Z2481,Z6036,Z2481,Z2481⟩,⟨Z3503,Z7078,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,Z5432,Z1897,Z1897⟩,⟨Z2719,(R Z6412 u28 28),Z2719,Z2719⟩,⟨Z3733,(R Z7457 u31 31),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7518 u82 82),(R u1 Z16 1)⟩,⟨Z943,(R (R Z4842 u12 12) u76 76),Z943,Z943⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2770,(R (R Z6536 u28 28) u31 31),Z2770,Z2770⟩⟩,⟨⟨Z288,(R (R Z4024 u12 12) u76 76),(R (R Z7754 u28 28) u104 104),Z288⟩,⟨Z1187,Z4935,Z1187,Z1187⟩,⟨Z2171,Z5665,Z2171,Z2171⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩,⟨⟨Z436,Z4348,Z436,Z436⟩,⟨(R u62 Z1515 62),(R (R Z5065 u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2356 62),Z5797,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6947 u82 82),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R (R Z4733 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨Z1759,Z5240,Z1759,Z1759⟩,⟨(R u121 Z2544 121),(R Z6180 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,Z7295,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7578 u28 28),(R u1 Z37 1)⟩,⟨(R u29 Z1032 29),(R (R Z4862 u12 12) u76 76),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z1976 u104 104),Z5495,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2815 126),Z6664,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4083,(R Z7834 u104 104),(R u7 Z309 7)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z4986,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2222,Z5700,Z2222,Z2222⟩,⟨(R u121 Z3060 121),Z6857,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z512,Z4487,Z512,Z512⟩,⟨Z1640,(R Z5125 u84 84),Z1640,Z1640⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3388,(R (R Z6992 u28 28) u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5264,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6256 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3619,(R Z7338 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R Z7634 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z4884 u12 12) u76 76),Z1088,Z1088⟩,⟨Z2041,Z5606,Z2041,Z2041⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6732,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z334,(R Z4147 u84 84),Z334,Z334⟩,⟨(R Z1365 u28 28),Z5010,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,(R Z5730 u109 109),Z2254,Z2254⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6890,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z626,Z4548,Z626,Z626⟩,⟨(R u65 Z1694 65),(R Z5151 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z5984,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3452,(R Z7054 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z800,(R (R Z4775 u12 12) u76 76),Z800,Z800⟩,⟨(R u116 Z1860 116),(R Z5290 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u99 Z2658 99),Z6348,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3690,(R Z7413 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7693 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4914 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5633,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R (R Z6797 u31 31) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4221 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,(R Z5034 u109 109),Z1391,Z1391⟩,⟨(R Z2292 u76 76),(R Z5763 u109 109),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6920,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z677,(R Z4632 u109 109),Z677,Z677⟩,⟨Z1739,(R Z5188 u84 84),Z1739,Z1739⟩,⟨Z2493,Z6056,Z2493,Z2493⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4809 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),Z5436,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2735,Z6440,Z2735,Z2735⟩,⟨Z3739,Z7467,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R (R (R Z7526 u28 28) u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4847 u12 12) u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1950,Z5469,Z1950,Z1950⟩,⟨(R u62 Z2780 62),(R Z6556 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R (R Z4035 u12 12) u76 76),(R (R Z7762 u28 28) u104 104),Z292⟩,⟨(R Z1205 u56 56),Z4956,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z5673,Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z6834 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4435,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5071 u84 84),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2364 62),(R Z5817 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z6965,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4739 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5245,Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z6196 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z7308 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨Z1050,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1050,Z1050⟩,⟨(R u7 Z1987 7),(R Z5590 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2836 63),Z6708,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4091 u109 109),(R Z7843 u104 104),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4992,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u99 Z2230 99),Z5710,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6869 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4508,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1652,(R Z5132 u84 84),Z1652,Z1652⟩,⟨(R u63 Z2409 63),Z5858,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3422,(R Z6998 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z772,(R (R (R Z4759 u12 12) u76 76) u84 84),Z772,Z772⟩,⟨Z1833,Z5270,Z1833,Z1833⟩,⟨(R (R Z2637 u35 35) u52 52),Z6284,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3653,(R Z7354 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3879,(R Z7648 u28 28),(R Z162 u12 12)⟩,⟨Z1102,(R (R Z4890 u12 12) u76 76),Z1102,Z1102⟩,⟨(R Z2053 u56 56),Z5612,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6766,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4164 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z5015,Z1372,Z1372⟩,⟨Z2269,Z5736,Z2269,Z2269⟩,⟨(R u126 Z3201 126),Z6895,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4568,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5163 u84 84),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2458,Z6000,Z2458,Z2458⟩,⟨Z3469,(R Z7059 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4779 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1874,Z5296,Z1874,Z1874⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6360 u82 82),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3707,(R (R Z7444 u28 28) u31 31),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3992 u12 12) u76 76),(R Z7701 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4919 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5639,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1433 90),Z5040,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2299,Z5769,Z2299,Z2299⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z682,Z4649,Z682,Z682⟩,⟨Z1744,Z5212,Z1744,Z1744⟩,⟨Z2503,Z6080,Z2503,Z2503⟩,⟨Z3525,(R Z7203 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z877,(R (R Z4828 u12 12) u76 76),Z877,Z877⟩,⟨(R Z1923 u109 109),(R Z5446 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2743 u61 61),(R Z6457 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3756,(R Z7489 u82 82),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R (R Z7502 u28 28) u82 82),(R u1 Z4 1)⟩,⟨Z926,(R (R Z4833 u12 12) u76 76),Z926,Z926⟩,⟨Z1928,Z5454,Z1928,Z1928⟩,⟨Z2757,Z6484,Z2757,Z2757⟩⟩,⟨⟨Z266,(R (R Z4007 u12 12) u76 76),Z7731,Z266⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R Z5655 u109 109),Z2157,Z2157⟩,⟨(R u121 Z2961 121),Z6817,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4332,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z5052,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,⟨(R Z2318 u61 61),Z5777,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3323,Z6933,Z3323,Z3323⟩⟩,⟨⟨Z693,Z4660,Z693,Z693⟩,⟨Z1752,Z5218,Z1752,Z1752⟩,⟨(R u57 Z2509 57),Z6120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R Z7542 u82 82),(R u65 Z30 65)⟩,⟨Z976,(R (R Z4853 u12 12) u76 76),Z976,Z976⟩,⟨Z1960,(R Z5481 u109 109),Z1960,Z1960⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6580 u31 31),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z297,(R Z4052 u84 84),(R (R Z7788 u31 31) u104 104),Z297⟩,⟨Z1222,Z4964,Z1222,Z1222⟩,⟨(R Z2188 u122 122),(R Z5683 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),(R Z6842 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4469,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1606,(R Z5098 u84 84),Z1606,Z1606⟩,⟨(R u126 Z2386 126),(R Z5824 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4744 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1802 99),Z5256,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2581 u52 52),Z6232,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,Z7320,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R Z7597 u31 31),(R u65 Z63 65)⟩,⟨(R Z1074 u93 93),(R (R Z4874 u12 12) u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2018 71),Z5598,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u56 56),Z6718,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4100,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5002,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2243,(R Z5717 u109 109),Z2243,Z2243⟩,⟨(R u116 Z3117 116),Z6880,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4525,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1659,(R Z5142 u84 84),Z1659,Z1659⟩,⟨Z2423,Z5950,Z2423,Z2423⟩,⟨Z3430,Z7015,Z3430,Z3430⟩⟩,⟨⟨Z782,(R (R (R Z4764 u12 12) u76 76) u84 84),Z782,Z782⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5277 u109 109),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6308,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,⟨Z3665,(R (R Z7365 u31 31) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3884,(R Z7657 u31 31),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4904 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z5619,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2936 57),Z6780,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4184 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,Z5022,Z1377,Z1377⟩,⟨Z2276,Z5748,Z2276,Z2276⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6901,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,Z4600,Z655,Z655⟩,⟨Z1723,(R (R Z5170 u84 84) u109 109),Z1723,Z1723⟩,⟨(R Z2475 u64 64),Z6028,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3498,Z7070,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5305,Z1893,Z1893⟩,⟨(R u116 Z2706 116),(R Z6400 u82 82),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3716,(R Z7450 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R Z7511 u82 82),(R u1 Z12 1)⟩,⟨Z940,(R (R Z4839 u12 12) u76 76),Z940,Z940⟩,⟨Z1934,Z5458,Z1934,Z1934⟩,⟨Z2766,(R Z6516 u104 104),Z2766,Z2766⟩⟩,⟨⟨Z270,(R (R Z4016 u12 12) u76 76),(R Z7742 u28 28),Z270⟩,⟨(R u71 Z1175 71),Z4931,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z5661,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6821,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4343,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5062 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2348,(R Z5791 u109 109),Z2348,Z2348⟩,⟨Z3333,Z6940,Z3333,Z3333⟩⟩,⟨⟨(R Z702 u94 94),Z4688,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z5237,Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6168,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R Z7283 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3824,Z7567,(R (R u65 Z34 65) u67 67)⟩,⟨Z1027,(R (R Z4859 u12 12) u76 76),Z1027,Z1027⟩,⟨(R Z1973 u104 104),Z5489,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6592 u31 31),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4071,Z7812,(R u7 Z305 7)⟩,⟨Z1235,(R Z4983 u109 109),Z1235,Z1235⟩,⟨(R u99 Z2217 99),Z5691,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z3048 121),(R Z6848 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4477,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5120 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5833 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R Z6983 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4749 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5261,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2586 u52 52),Z6245,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3616,(R Z7333 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R Z7623 u104 104),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z4879 u12 12) u76 76) u109 109),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5602,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2857 120),Z6725,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4123 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5006,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2248,(R Z5726 u109 109),Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z6887 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u29 Z615 29),Z4532,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1678 1),(R Z5148 u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2449 u109 109),Z5972,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3447,Z7026,Z3447,Z3447⟩⟩,⟨⟨Z794,(R (R Z4772 u12 12) u76 76),Z794,Z794⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z5286 u109 109),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u99 Z2655 99),Z6328,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3675,Z7373,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3914,(R Z7689 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z4910 u84 84),Z1129,Z1129⟩,⟨Z2105,(R Z5628 u109 109),Z2105,Z2105⟩,⟨(R u57 Z2941 57),Z6789,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4212,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,(R Z5030 u109 109),Z1386,Z1386⟩,⟨Z2285,Z5759,Z2285,Z2285⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6917,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z667,(R Z4624 u109 109),Z667,Z667⟩,⟨Z1731,(R Z5176 u84 84),Z1731,Z1731⟩,⟨Z2486,Z6040,Z2486,Z2486⟩,⟨Z3505,(R Z7097 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4806 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5433,Z1898,Z1898⟩,⟨Z2723,(R Z6416 u31 31),Z2723,Z2723⟩,⟨Z3735,(R Z7458 u31 31),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R (R (R Z7522 u28 28) u31 31) u82 82),(R u1 Z17 1)⟩,⟨Z958,(R (R Z4843 u12 12) u76 76),Z958,Z958⟩,⟨Z1945,Z5466,Z1945,Z1945⟩,⟨Z2771,(R Z6548 u28 28),Z2771,Z2771⟩⟩,⟨⟨Z289,(R (R Z4027 u12 12) u76 76),(R Z7756 u28 28),Z289⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨Z2173,Z5666,Z2173,Z2173⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6829 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,Z4356,Z440,Z440⟩,⟨(R u62 Z1516 62),(R Z5066 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2358 62),Z5800,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,(R (R Z6950 u31 31) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4734 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1760,Z5241,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z7297 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,Z7584,(R u1 Z38 1)⟩,⟨(R u29 Z1038 29),(R (R Z4863 u12 12) u76 76),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1977,Z5497,Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z313 7),Z4084,(R Z7836 u104 104),(R u7 Z313 7)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z4987,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u99 Z2223 99),Z5703,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3069 u127 127),(R Z6858 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4488,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1649,(R Z5127 u84 84),Z1649,Z1649⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3390,(R Z6993 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z754,(R (R (R Z4756 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨Z1818,Z5266,Z1818,Z1818⟩,⟨Z2613,(R Z6260 u31 31),Z2613,Z2613⟩,⟨Z3620,Z7339,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7639,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1097,(R (R Z4885 u12 12) u76 76),Z1097,Z1097⟩,⟨Z2045,Z5608,Z2045,Z2045⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6733,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4148 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5012,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2256,Z5732,Z2256,Z2256⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4559 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5153 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5988,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3454,Z7055,Z3454,Z3454⟩⟩,⟨⟨Z804,(R (R (R Z4776 u12 12) u76 76) u109 109),Z804,Z804⟩,⟨(R u116 Z1864 116),Z5292,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u99 Z2659 99),(R Z6352 u82 82),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3691,(R Z7414 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7694 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4915 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6798 u82 82),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4224 u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1393,Z5036,Z1393,Z1393⟩,⟨(R Z2293 u76 76),(R Z5764 u109 109),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6921,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z678,(R Z4635 u109 109),Z678,Z678⟩,⟨Z1740,Z5209,Z1740,Z1740⟩,⟨Z2499,Z6057,Z2499,Z2499⟩,⟨Z3521,(R Z7158 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4811 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5437,Z1920,Z1920⟩,⟨Z2738,Z6448,Z2738,Z2738⟩,⟨Z3741,(R Z7474 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R (R Z7527 u28 28) u82 82),(R u65 Z22 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4849 u12 12) u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1955,Z5474,Z1955,Z1955⟩,⟨(R u62 Z2781 62),(R Z6560 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z293,(R (R Z4041 u12 12) u76 76),(R Z7767 u28 28),Z293⟩,⟨(R Z1206 u56 56),(R Z4958 u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u122 122),Z5674,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6835,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4439 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5091 u84 84),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),(R Z5818 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z6971,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4740 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z5247,Z1764,Z1764⟩,⟨Z2556,(R Z6200 u31 31),Z2556,Z2556⟩,⟨Z3591,(R Z7309 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R Z7592 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z4869 u12 12) u76 76),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z5591,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z6713,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R Z4092 u109 109),(R Z7847 u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z4994 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),Z5711,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6870,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z519,Z4516,Z519,Z519⟩,⟨(R Z1654 u94 94),(R Z5136 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2411 63),Z5864,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3424,(R Z7003 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z774,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z774,Z774⟩,⟨Z1836,Z5271,Z1836,Z1836⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6292,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3656,(R Z7356 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3880,(R Z7649 u28 28),(R Z163 u12 12)⟩,⟨Z1105,(R (R Z4892 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z2054 u56 56),Z5613,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6767,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4168 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,Z5016,Z1373,Z1373⟩,⟨Z2270,Z5738,Z2270,Z2270⟩,⟨(R u126 Z3202 126),(R Z6896 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4575,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5165 u84 84) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6008,Z2459,Z2459⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩,⟨⟨Z808,(R (R Z4780 u12 12) u76 76),Z808,Z808⟩,⟨Z1876,Z5298,Z1876,Z1876⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6364 u28 28) u82 82),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3708,(R Z7445 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3999 u12 12) u76 76),(R Z7707 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z4922,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2138,Z5645,Z2138,Z2138⟩,⟨(R u121 Z2957 121),Z6810,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5042,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2302,Z5770,Z2302,Z2302⟩,⟨Z3319,(R Z6927 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z683,Z4651,Z683,Z683⟩,⟨Z1746,Z5213,Z1746,Z1746⟩,⟨(R Z2504 u104 104),Z6092,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3527,(R Z7217 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z917,(R (R Z4829 u12 12) u76 76),Z917,Z917⟩,⟨Z1924,Z5447,Z1924,Z1924⟩,⟨(R Z2744 u61 61),(R Z6460 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3757,(R (R Z7491 u28 28) u82 82),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R (R Z7503 u31 31) u82 82),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4834 u12 12) u76 76),Z932,Z932⟩,⟨Z1929,Z5455,Z1929,Z1929⟩,⟨Z2758,Z6492,Z2758,Z2758⟩⟩,⟨⟨Z267,(R (R Z4008 u12 12) u76 76),(R (R Z7735 u28 28) u31 31),Z267⟩,⟨(R u71 Z1171 71),Z4928,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z5656,Z2159,Z2159⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4339 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z5058 u84 84),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,⟨(R Z2319 u61 61),Z5784,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨Z1753,Z5220,Z1753,Z1753⟩,⟨(R u57 Z2512 57),Z6124,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7267 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R (R Z7557 u82 82) u104 104),(R u65 Z31 65)⟩,⟨Z982,(R (R Z4854 u12 12) u76 76),Z982,Z982⟩,⟨Z1968,(R Z5482 u109 109),Z1968,Z1968⟩,⟨(R u126 Z2803 126),(R (R Z6584 u31 31) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z298,Z4055,(R Z7791 u31 31),Z298⟩,⟨(R u120 Z1223 120),Z4979,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2189,(R Z5685 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R (R Z6843 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,Z4471,Z484,Z484⟩,⟨Z1620,(R Z5100 u84 84),Z1620,Z1620⟩,⟨(R u126 Z2388 126),(R Z5826 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4745 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1805 99),Z5258,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2582 u52 52),Z6236,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R (R Z7600 u31 31) u104 104),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2019 71),Z5599,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2852 120),Z6719,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4108,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5003,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2244,Z5718,Z2244,Z2244⟩,⟨(R Z3120 u122 122),Z6884,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5143 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z5956,Z2432,Z2432⟩,⟨Z3441,(R Z7022 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1848 99),Z5279,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6309 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,⟨Z3668,(R Z7366 u31 31),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3885,Z7682,(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1126 u94 94),(R Z4906 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5625 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2937 57),(R Z6783 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5023,Z1378,Z1378⟩,⟨Z2279,(R Z5753 u109 109),Z2279,Z2279⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6909,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,Z4607,Z656,Z656⟩,⟨Z1724,(R Z5172 u84 84),Z1724,Z1724⟩,⟨(R Z2477 u64 64),Z6029,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3500,(R Z7072 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4803 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z5308,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6404,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3722,(R Z7455 u31 31),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R (R Z7512 u28 28) u82 82),(R u1 Z13 1)⟩,⟨Z941,(R (R Z4840 u12 12) u76 76),Z941,Z941⟩,⟨Z1935,Z5459,Z1935,Z1935⟩,⟨Z2767,Z6524,Z2767,Z2767⟩⟩,⟨⟨Z273,(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R Z7743 u28 28) u104 104),Z273⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨Z2166,Z5663,Z2166,Z2166⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6824 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4344,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5063 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 Z2351 62),(R Z5794 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,(R Z6941 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z703 u94 94),Z4696,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,Z5238,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,(R Z7293 u82 82),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7568 u28 28),Z35⟩,⟨(R u29 Z1028 29),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R Z1974 u104 104),Z5492,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6600 u31 31),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4076,Z7814,(R u7 Z306 7)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z4984,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2219,Z5696,Z2219,Z2219⟩,⟨(R u121 Z3058 121),(R (R Z6851 u31 31) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4484 u109 109),Z493,Z493⟩,⟨Z1637,(R Z5121 u84 84),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5262,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 Z2589 116),Z6248,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3617,(R Z7334 u31 31),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3873,Z7627,(R Z87 u82 82)⟩,⟨Z1082,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1082,Z1082⟩,⟨Z2032,Z5603,Z2032,Z2032⟩,⟨(R u120 Z2858 120),(R Z6726 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4124 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5007,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2250,(R Z5727 u109 109),Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z6888,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u29 Z618 29),Z4539,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5149 u84 84) u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5976 u82 82),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3449,(R Z7030 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z798,(R (R Z4773 u12 12) u76 76),Z798,Z798⟩,⟨(R u116 Z1858 116),(R Z5287 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u99 Z2656 99),(R Z6332 u104 104),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3677,Z7384,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3976 u12 12) u76 76),(R Z7691 u28 28),Z194⟩,⟨(R u7 Z1132 7),(R Z4911 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5630 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),(R Z6794 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4216,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z5031 u109 109),Z1389,Z1389⟩,⟨(R Z2290 u76 76),(R Z5761 u109 109),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3302 126),(R Z6918 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z675,(R Z4627 u109 109),Z675,Z675⟩,⟨Z1734,(R Z5178 u84 84),Z1734,Z1734⟩,⟨Z2487,Z6044,Z2487,Z2487⟩,⟨Z3506,(R Z7108 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4807 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,Z5434,Z1900,Z1900⟩,⟨Z2729,Z6428,Z2729,Z2729⟩,⟨Z3737,(R Z7463 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R (R Z7523 u28 28) u82 82),(R u1 Z18 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4844 u12 12) u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1948,Z5467,Z1948,Z1948⟩,⟨Z2772,(R (R Z6549 u28 28) u104 104),Z2772,Z2772⟩⟩,⟨⟨Z290,(R (R Z4031 u12 12) u76 76),(R (R Z7759 u28 28) u104 104),Z290⟩,⟨Z1199,Z4954,Z1199,Z1199⟩,⟨Z2175,Z5667,Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z6831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z447,Z4423,Z447,Z447⟩,⟨(R u62 Z1520 62),(R Z5067 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2360 62),Z5802,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z6955 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4736 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z5242,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3577,(R Z7298 u31 31),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R (R Z7588 u28 28) u31 31),(R u1 Z39 1)⟩,⟨(R u29 Z1041 29),(R (R Z4864 u12 12) u76 76),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u7 Z1981 7),Z5587,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z6680 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4087,Z7839,(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4989,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2224 99),Z5708,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3071,Z6859,Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4492,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1650,(R Z5128 u84 84),Z1650,Z1650⟩,⟨(R u63 Z2404 63),Z5848,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3413,(R Z6995 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R (R Z4757 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1829,Z5268,Z1829,Z1829⟩,⟨(R (R Z2634 u35 35) u52 52),Z6272,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3633,Z7340,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R (R Z7643 u28 28) u31 31),Z141⟩,⟨Z1098,(R (R Z4887 u12 12) u76 76),Z1098,Z1098⟩,⟨Z2048,(R Z5609 u109 109),Z2048,Z2048⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6760,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4152 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5013 u109 109),Z1369,Z1369⟩,⟨Z2259,Z5733,Z2259,Z2259⟩,⟨(R u126 Z3197 126),(R Z6892 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4560 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5155 u84 84),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2454,(R Z5992 u28 28),Z2454,Z2454⟩,⟨Z3456,Z7056,Z3456,Z3456⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4777 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6356 u82 82),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3696,(R Z7418 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3983 u12 12) u76 76),(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4916 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5636,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),(R Z6802 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4225,Z387,Z387⟩,⟨(R u90 Z1421 90),Z5037,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2294 u76 76),(R Z5766 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3306 126),(R Z6922 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R Z4636 u109 109),Z679,Z679⟩,⟨Z1741,Z5210,Z1741,Z1741⟩,⟨(R Z2501 u104 104),Z6060,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3522,(R Z7179 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4826 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1921 u109 109),Z5443,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2740 u61 61),Z6452,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3742,(R Z7479 u104 104),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R (R Z7530 u28 28) u82 82),(R u65 Z23 65)⟩,⟨(R Z969 u67 67),(R (R Z4850 u12 12) u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1956,Z5475,Z1956,Z1956⟩,⟨(R u62 Z2789 62),(R Z6568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z294,(R (R Z4043 u12 12) u76 76),(R (R Z7771 u31 31) u104 104),Z294⟩,⟨(R Z1207 u56 56),Z4959,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u122 122),Z5678,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6838,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4443,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5092 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),(R Z5819 u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4741 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1793 99),(R Z5250 u109 109),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,⟨Z3593,(R (R Z7310 u28 28) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R Z7593 u28 28),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),(R (R Z4870 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z5592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),Z6715,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z4995,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),Z5712,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6874 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z535,(R Z4521 u109 109),Z535,Z535⟩,⟨(R Z1655 u94 94),(R Z5138 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2413 63),Z5874,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3425,(R Z7005 u31 31),Z3425,Z3425⟩⟩,⟨⟨Z778,(R (R (R Z4761 u12 12) u76 76) u84 84),Z778,Z778⟩,⟨(R (R Z1839 u35 35) u52 52),Z5272,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u116 Z2643 116),(R Z6296 u82 82),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3658,(R (R Z7357 u28 28) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z164,Z3881,(R Z7654 u31 31),Z164⟩,⟨Z1112,(R (R Z4894 u12 12) u76 76),Z1112,Z1112⟩,⟨(R Z2055 u56 56),Z5615,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6771,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4172 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,Z5017,Z1374,Z1374⟩,⟨Z2271,Z5739,Z2271,Z2271⟩,⟨(R u126 Z3207 126),Z6897,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,Z4576,Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5166 u84 84) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,(R Z6012 u104 104),Z2461,Z2461⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4782 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1877,Z5299,Z1877,Z1877⟩,⟨(R u116 Z2700 116),(R (R Z6368 u31 31) u82 82),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3710,(R Z7447 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4001 u12 12) u76 76),Z7708,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z4924,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z5648,Z2141,Z2141⟩,⟨(R u121 Z2958 121),Z6812,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4248,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u29 Z1455 29),Z5043,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨Z2308,Z5772,Z2308,Z2308⟩,⟨Z3320,Z6928,Z3320,Z3320⟩⟩,⟨⟨Z687,Z4652,Z687,Z687⟩,⟨Z1749,(R Z5214 u109 109),Z1749,Z1749⟩,⟨(R Z2505 u104 104),Z6100,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3528,(R (R Z7260 u31 31) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z919,(R (R (R Z4830 u12 12) u76 76) u109 109),Z919,Z919⟩,⟨Z1925,Z5448,Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z6472,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3758,(R (R Z7492 u31 31) u82 82),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7506 u82 82),(R u1 Z6 1)⟩,⟨Z935,(R (R Z4836 u12 12) u76 76),Z935,Z935⟩,⟨Z1931,(R Z5456 u109 109),Z1931,Z1931⟩,⟨Z2761,(R Z6500 u31 31),Z2761,Z2761⟩⟩,⟨⟨Z268,(R (R Z4011 u12 12) u76 76),(R (R Z7737 u28 28) u31 31),Z268⟩,⟨(R u71 Z1172 71),(R Z4929 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,Z5658,Z2160,Z2160⟩,⟨(R u121 Z2963 121),(R Z6819 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5060 u84 84),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨(R Z2320 u61 61),(R Z5789 u109 109),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3327,(R Z6936 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z699 u94 94),Z4679,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1754,Z5235,Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R Z6136 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7268,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R Z7561 u82 82),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4855 u12 12) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R Z5486 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2806 126),(R Z6588 u31 31),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4056,(R Z7808 u104 104),(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),Z4980,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2196,Z5687,Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4475,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5116 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2390 126),(R Z5828 u109 109),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4746 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1808 99),Z5259,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2584 u52 52),(R Z6240 u82 82),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3614,Z7324,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z7607 u104 104),(R u65 Z66 65)⟩,⟨Z1076,(R (R (R Z4877 u12 12) u76 76) u109 109),Z1076,Z1076⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5600 u109 109),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u120 Z2854 120),(R Z6721 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5004 u109 109),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2245,Z5719,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6885,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z603,Z4528,Z603,Z603⟩,⟨(R u1 Z1668 1),(R Z5144 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2434,Z5964,Z2434,Z2434⟩,⟨Z3443,Z7023,Z3443,Z3443⟩⟩,⟨⟨Z787,(R (R Z4769 u12 12) u76 76),Z787,Z787⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5281,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u99 Z2651 99),(R Z6312 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3670,(R Z7367 u31 31),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3886,Z7686,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4908 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2095 57),(R Z5626 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z6785,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4207,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5027,Z1379,Z1379⟩,⟨Z2280,Z5754,Z2280,Z2280⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6911,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4608,Z657,Z657⟩,⟨Z1726,(R Z5173 u84 84),Z1726,Z1726⟩,⟨(R Z2480 u64 64),Z6032,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3501,(R Z7073 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4804 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z5431,Z1895,Z1895⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6408,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3729,(R (R Z7456 u31 31) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R (R Z7513 u31 31) u82 82),(R u1 Z15 1)⟩,⟨Z942,(R (R (R Z4841 u12 12) u76 76) u109 109),Z942,Z942⟩,⟨Z1936,Z5460,Z1936,Z1936⟩,⟨Z2769,Z6532,Z2769,Z2769⟩⟩,⟨⟨Z287,(R (R Z4023 u12 12) u76 76),(R Z7744 u28 28),Z287⟩,⟨Z1182,Z4933,Z1182,Z1182⟩,⟨Z2169,(R Z5664 u109 109),Z2169,Z2169⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6825,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4347,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5064 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 Z2354 62),Z5796,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,Z6942,Z3339,Z3339⟩⟩,⟨⟨(R Z704 u94 94),Z4716,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1758,(R Z5239 u109 109),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6176,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7294,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7569 u31 31),(R u1 Z36 1)⟩,⟨Z1030,(R (R Z4861 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6656 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4080,Z7816,(R u7 Z308 7)⟩,⟨(R u57 Z1251 57),Z4985,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u99 Z2220 99),Z5698,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z3059 121),(R Z6852 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z505,Z4485,Z505,Z505⟩,⟨Z1638,(R Z5123 u84 84),Z1638,Z1638⟩,⟨(R Z2396 u109 109),Z5839,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3386,Z6988,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5263,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 Z2598 116),Z6252,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3618,Z7335,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R Z7633 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R (R Z4883 u12 12) u76 76),Z1086,Z1086⟩,⟨Z2035,Z5604,Z2035,Z2035⟩,⟨(R Z2877 u127 127),Z6727,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4132 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5008,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2253,(R Z5728 u109 109),Z2253,Z2253⟩,⟨(R u62 Z3193 62),Z6889,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z621,Z4540,Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5150 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5980,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3451,Z7031,Z3451,Z3451⟩⟩,⟨⟨Z799,(R (R Z4774 u12 12) u76 76),Z799,Z799⟩,⟨Z1859,(R Z5288 u109 109),Z1859,Z1859⟩,⟨Z2657,Z6340,Z2657,Z2657⟩,⟨Z3689,(R Z7399 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4913 u84 84) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5632,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R (R Z6796 u28 28) u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R Z5032 u109 109),Z1390,Z1390⟩,⟨(R Z2291 u76 76),(R Z5762 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3303 126),Z6919,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z676,(R Z4628 u109 109),Z676,Z676⟩,⟨Z1735,(R Z5181 u84 84),Z1735,Z1735⟩,⟨Z2490,Z6052,Z2490,Z2490⟩,⟨Z3512,(R Z7139 u31 31),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4808 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z5435 u109 109),Z1903,Z1903⟩,⟨Z2731,(R Z6432 u104 104),Z2731,Z2731⟩,⟨Z3738,Z7464,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R (R Z7525 u28 28) u82 82),(R u65 Z20 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4845 u12 12) u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1949,Z5468,Z1949,Z1949⟩,⟨(R u62 Z2777 62),(R (R Z6552 u28 28) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z291,(R (R Z4033 u12 12) u76 76),(R (R Z7760 u28 28) u104 104),Z291⟩,⟨Z1203,Z4955,Z1203,Z1203⟩,⟨Z2177,Z5670,Z2177,Z2177⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z458,Z4431,Z458,Z458⟩,⟨(R Z1600 u93 93),(R Z5069 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2362 62),Z5805,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4738 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,Z5243,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z6192,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z7303,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R Z7589 u28 28),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4866 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R Z6688 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),Z4088,Z7841,(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4991,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u99 Z2226 99),(R Z5709 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6862,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4500,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1651,(R Z5131 u84 84),Z1651,Z1651⟩,⟨(R u63 Z2407 63),Z5855,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3415,(R (R Z6996 u28 28) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z761,(R (R (R Z4758 u12 12) u76 76) u84 84),Z761,Z761⟩,⟨Z1831,(R Z5269 u109 109),Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6276 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3635,Z7342,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z3878,(R (R Z7647 u28 28) u104 104),Z160⟩,⟨Z1100,(R (R Z4889 u12 12) u76 76),Z1100,Z1100⟩,⟨Z2052,Z5610,Z2052,Z2052⟩,⟨(R u120 Z2913 120),Z6764,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4160 u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,Z5014,Z1370,Z1370⟩,⟨(R Z2264 u12 12),Z5734,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3198 126),Z6893,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4564,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5159 u84 84),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2455,(R Z5996 u31 31),Z2455,Z2455⟩,⟨Z3458,(R Z7058 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4778 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1873,Z5294,Z1873,Z1873⟩,⟨(R u116 Z2695 116),(R Z6357 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3706,(R Z7425 u31 31),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3984 u12 12) u76 76),(R (R Z7700 u31 31) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4917 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u109 109),Z5638,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2955 121),Z6806,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),Z5038,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2297,Z5768,Z2297,Z2297⟩,⟨Z3317,(R Z6923 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4644 u109 109),Z680,Z680⟩,⟨Z1743,Z5211,Z1743,Z1743⟩,⟨(R Z2502 u104 104),(R Z6068 u31 31),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3524,(R Z7192 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z876,(R (R Z4827 u12 12) u76 76),Z876,Z876⟩,⟨(R Z1922 u109 109),Z5444,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2741 u61 61),(R Z6456 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3754,Z7483,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3803,(R (R (R Z7534 u31 31) u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z4851 u12 12) u76 76) u109 109),Z971,Z971⟩,⟨Z1957,Z5476,Z1957,Z1957⟩,⟨(R u62 Z2790 62),(R Z6572 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z295,(R (R Z4044 u12 12) u76 76),(R Z7772 u31 31),Z295⟩,⟨(R u120 Z1212 120),Z4960,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2186 u122 122),(R Z5680 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6839 u28 28) u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4447,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1604 u127 127),(R (R Z5094 u84 84) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2368 62),(R Z5821 u109 109),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,(R Z6973 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4742 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1796 99),Z5251,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2566,(R Z6216 u104 104),Z2566,Z2566⟩,⟨Z3594,(R (R Z7311 u31 31) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7594 u28 28),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z4871 u12 12) u76 76),Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z5594,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2842 63),Z6716,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1317 90),Z4996,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,Z5713,Z2238,Z2238⟩,⟨(R u116 Z3106 116),(R Z6877 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4523 u109 109),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1656 u94 94),(R (R Z5140 u84 84) u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u63 Z2415 63),Z5886,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3427,Z7010,Z3427,Z3427⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5273,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6300,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3661,(R Z7359 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3882,(R (R Z7655 u31 31) u104 104),(R Z166 u12 12)⟩,⟨Z1118,(R (R Z4896 u12 12) u76 76),Z1118,Z1118⟩,⟨(R Z2056 u56 56),(R Z5617 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2933 57),Z6773,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4175 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5019,Z1375,Z1375⟩,⟨Z2273,Z5741,Z2273,Z2273⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6898,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z653,Z4584,Z653,Z653⟩,⟨Z1712,(R (R Z5167 u84 84) u109 109),Z1712,Z1712⟩,⟨Z2463,Z6016,Z2463,Z2463⟩,⟨Z3472,(R Z7068 u82 82),Z3472,Z3472⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4800 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,Z5301,Z1879,Z1879⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6380 u82 82),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3712,(R (R Z7448 u28 28) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4003 u12 12) u76 76),(R Z7723 u104 104),Z247⟩,⟨(R u71 Z1165 71),Z4925,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z5653,Z2147,Z2147⟩,⟨(R u121 Z2959 121),(R Z6813 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4319,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1464 29),Z5045,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2310,Z5774,Z2310,Z2310⟩,⟨Z3321,Z6929,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4653,Z689,Z689⟩,⟨Z1750,Z5215,Z1750,Z1750⟩,⟨(R Z2506 u104 104),Z6108,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3531,(R Z7261 u31 31),Z3531,Z3531⟩⟩,⟨⟨Z922,(R (R Z4831 u12 12) u76 76),Z922,Z922⟩,⟨Z1926,Z5450,Z1926,Z1926⟩,⟨Z2748,(R Z6476 u104 104),Z2748,Z2748⟩,⟨Z3759,(R Z7497 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36118 ok36118)
