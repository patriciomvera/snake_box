import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28551 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950455947336) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 1053958868151468090) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930391) (lf 1130511270018580522) (lf 136904298930391) (lf 136904298930391)) (lf 210014640652382)) (node (node (lf 385041) (lf 1026915279751708712) (lf 385041) (lf 385041)) (node (lf 105015642841239) (lf 9150666030031676768320) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 122054918258696) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 14563860629) (lf 1117021358502264872) (lf 14563860629) (lf 14563860629)) (node (lf 1026937276495052932) (lf 9150566962934502342742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234498218) (lf 96767089967126) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359083)) (node (node (lf 1351717) (lf 100060390441014) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 16845471756) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 7453376411968333201450) (lf 958515) (lf 958515)) (lf 864785695783780396))) (node (node (node (lf 1597579) (lf 1008923970718318603) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1080987063388209210) (lf 12819226791) (lf 12819226791)) (node (lf 122610379350219) (lf 16846094424) (lf 122610379350219) (lf 122610379350219)) (lf 3482023)) (node (node (lf 1695903) (lf 126450682773544) (lf 1695903) (lf 1695903)) (node (lf 4094124077) (lf 1008926169741606984) (lf 4094124077) (lf 4094124077)) (node (lf 128108474425509) (lf 81373255860236) (lf 128108474425509) (lf 128108474425509)) (lf 3506497)) (node (node (lf 86871821664394) (lf 1116987273641410604) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933166964745) (lf 9150593986731289870426) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 1556512) (lf 15906726117) (lf 15906726117)) (lf 3391859)) (node (node (lf 88858040197222780681601030) (lf 1035927976699035702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308436063486623764) (lf 1130496975025029142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 15973466222) (lf 1859763) (lf 1859763)) (lf 864791188308672523))) (node (node (node (lf 11074183301) (lf 1026943867054456839) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607919) (lf 1080969471201968192) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338135) (lf 1130522267282505802) (lf 6510338135) (lf 6510338135)) (lf 3211543)) (node (node (lf 1543675923) (lf 128649974579240) (lf 1543675923) (lf 1543675923)) (node (lf 1441187618913386528) (lf 1080990361923141704) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 131407277777095) (lf 8781442889593360089100) (lf 131407277777095) (lf 131407277777095)) (lf 3490125)) (node (node (lf 1302559) (lf 1035922479140896812) (lf 1302559) (lf 1302559)) (node (lf 7315431437) (lf 9150639026026098540640) (lf 7315431437) (lf 7315431437)) (node (lf 132507192090831) (lf 7305703376888051138596) (lf 132507192090831) (lf 132507192090831)) (lf 3416479)) (node (node (lf 1400875) (lf 8855419040162426601526) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 1130514567479771162) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 15571075166) (lf 16712130775) (lf 16712130775)) (lf 131948912001035))) (node (node (node (lf 79174032212100) (lf 1080990363466727526) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282388643) (lf 9150548936441364922432) (lf 12282388643) (lf 12282388643)) (node (lf 1004422578034032798) (lf 891787497707929608) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863)) (node (node (lf 1220741) (lf 1008926169741606952) (lf 1220741) (lf 1220741)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803301) (lf 855774099086278676) (lf 136905372803301) (lf 136905372803301)) (lf 3277151)) (node (node (lf 10625756967207516225552) (lf 8412697176895033917484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1958095) (lf 1130494775062216712) (lf 1958095) (lf 1958095)) (node (lf 202317723713584) (lf 118758396592166) (lf 202317723713584) (lf 202317723713584)) (lf 105557411561483)) (node (node (lf 59926672416811) (lf 1008911876090232890) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798001593970114710) (lf 1130511269615927332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339416) (lf 8191264204709729747014) (lf 136905708339416) (lf 136905708339416)) (lf 1080969471201902603)))) (node (node (node (node (lf 548883) (lf 136348770959432) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1026938369496236090) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1130534359763107882) (lf 15101272277) (lf 15101272277)) (lf 17249018097)) (node (node (lf 1187979) (lf 1116987273641295912) (lf 1187979) (lf 1187979)) (node (lf 855784546461073558) (lf 1026937269984591944) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772475619) (lf 891817188951375880) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 118757323341960) (lf 8264961094718503436332) (lf 118757323341960) (lf 118757323341960)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 891797393312579610) (lf 1941613) (lf 1941613)) (lf 3506539)) (node (node (lf 11611185315) (lf 1116992771199549494) (lf 11611185315) (lf 11611185315)) (node (lf 14698586323) (lf 1130522263121756172) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 118759067680816) (lf 811091) (lf 811091)) (lf 981879282806915083))) (node (node (node (lf 7158066364012550996100) (lf 1117010363385823243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622121) (lf 1117018059967332410) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675210) (lf 138001864179780) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761)) (node (node (lf 1140957193) (lf 105557948629032) (lf 1140957193) (lf 1140957193)) (node (lf 499757) (lf 1080983764853276744) (lf 499757) (lf 499757)) (node (lf 1062977070778040516) (lf 84671790792716) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211591)) (node (node (lf 2214813717) (lf 8043645201829859950636) (lf 2214813717) (lf 2214813717)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 14898937888) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 127005875298467) (lf 8043735279319965663286) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510599237829) (lf 1130511268676403222) (lf 121510599237829) (lf 121510599237829)) (node (lf 958565) (lf 15570862148) (lf 958565) (lf 958565)) (lf 1080963975187660854))) (node (node (node (lf 73735) (lf 1080987063388209163) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 8265096213702441074752) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087631) (lf 5682227753418909384712) (lf 6376087631) (lf 6376087631)) (lf 3326231)) (node (node (lf 12013707411) (lf 981901273039798312) (lf 12013707411) (lf 12013707411)) (node (lf 140750441922736) (lf 1117024657037197384) (lf 140750441922736) (lf 140750441922736)) (node (lf 127008828350631) (lf 118756651761676) (lf 127008828350631) (lf 127008828350631)) (lf 3424597)) (node (node (lf 2080595991) (lf 7896161321232462676012) (lf 2080595991) (lf 2080595991)) (node (lf 1495254454881517580) (lf 8855491123045232099428) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 131407411994799) (lf 7453376408669798318116) (lf 131407411994799) (lf 131407411994799)) (lf 3539325)) (node (node (lf 90068884532267570048622602) (lf 9150593966940080570422) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122610110881991) (lf 138000118136864) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 972885284402954308) (lf 16577650871) (lf 16577650871)) (lf 105562444988480))) (node (node (node (lf 352267) (lf 1080992560946429963) (lf 352267) (lf 352267)) (node (lf 1458324) (lf 9150566950839874437184) (lf 1458324) (lf 1458324)) (node (lf 1585320401457315872) (lf 1044925282630533128) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195179)) (node (node (lf 1237015) (lf 1080983764853276712) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880550) (lf 7305703368091958116372) (lf 136355549880550) (lf 136355549880550)) (lf 3440993)) (node (node (lf 2886000675) (lf 8412724198492798189612) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 1130514566271811592) (lf 14966972615) (lf 14966972615)) (node (lf 17248952559) (lf 127556100866086) (lf 17248952559) (lf 17248952559)) (lf 123154362794024)) (node (node (lf 90673421184014633310388236) (lf 1080969471201902650) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 66526426882133) (lf 1130534359360454692) (lf 66526426882133) (lf 66526426882133)) (node (lf 958573) (lf 1044957172628963398) (lf 958573) (lf 958573)) (lf 116553870278667)))) (node (node (node (node (lf 1138821) (lf 1026937269984591883) (lf 1138821) (lf 1138821)) (node (lf 7449468967) (lf 1026940568519524410) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 138001461411888) (lf 1794139) (lf 1794139)) (lf 17248952513)) (node (node (lf 1695889) (lf 1026920777309929512) (lf 1695889) (lf 1695889)) (node (lf 1107989974220062870) (lf 1117009263874179144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15772442787) (lf 1044942874816839688) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 14496727176) (lf 9150404810258172526636) (lf 14496727176) (lf 14496727176)) (node (lf 127008023044291) (lf 8855473100950141190230) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315742765) (lf 15570518042) (lf 7315742765) (lf 7315742765)) (lf 3342703)) (node (node (lf 15369347237) (lf 8412580088802280210486) (lf 15369347237) (lf 15369347237)) (node (lf 14430134467) (lf 137998641659924) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 127556100948016) (lf 2056439) (lf 2056439)) (lf 1035922479140667403))) (node (node (node (lf 4630683653) (lf 1035947770123173978) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 1117024657037197370) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956382669815962) (lf 138003609010270) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162383)) (node (node (lf 3288473609) (lf 1026926274868150312) (lf 3288473609) (lf 3288473609)) (node (lf 105565935550638) (lf 1053965465221333064) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 4093861901) (lf 8633941012189639344172) (lf 4093861901) (lf 4093861901)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211047) (lf 122058542137376) (lf 7584211047) (lf 7584211047)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 9150539923744552026166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990910679573217428) (lf 138004279771158) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 122059079008326) (lf 8121147479) (lf 8121147479)) (lf 116553870163979))) (node (node (node (lf 1122439) (lf 1035953267681312868) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880016) (lf 8855392024062220468288) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123710025195735) (lf 7305541231908302716936) (lf 123710025195735) (lf 123710025195735)) (lf 3490077)) (node (node (lf 12013756563) (lf 1053958868151468072) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 8486466160781729382484) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 7969876222341210996748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)) (node (node (lf 12819095707) (lf 8634031084182186917932) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913600174) (lf 93469628776486) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3441023)) (node (node (lf 783720904639398026) (lf 9150620988537844842550) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 118211661586583) (lf 16845881376) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161204) (lf 1071965575716913222) (lf 206716307161204) (lf 206716307161204)) (lf 963875882702389312))) (node (node (node (lf 1400971) (lf 1117024658312331376) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 8486529200181396406336) (lf 1499191) (lf 1499191)) (node (lf 17248821471) (lf 7305676339897124077576) (lf 17248821471) (lf 17248821471)) (lf 3326251)) (node (node (lf 84023517546408279781031942) (lf 1080987063388209192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778593349) (lf 8634112170965712289876) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 127556100718612) (lf 61030076604459) (lf 61030076604459)) (lf 3391845)) (node (node (lf 12013838499) (lf 8634103141776224976940) (lf 12013838499) (lf 12013838499)) (node (lf 16175079569) (lf 1130534357481406472) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 8781541983078813581350) (lf 17248952553) (lf 17248952553)) (lf 131948911853575)) (node (node (lf 97318390292645) (lf 119852807815226) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332425) (lf 138001461329958) (lf 53332287332425) (lf 53332287332425)) (lf 2105595) (lf 125351037042695)))) (node (node (node (node (lf 1335431) (lf 1080980466318344203) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 1117012562409111610) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 1130534360165761072) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195139)) (node (node (lf 1302663) (lf 105557411708968) (lf 1302663) (lf 1302663)) (node (lf 1414163272303001626) (lf 1035945568885194824) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 13134604257418382426148) (lf 8781541966586139164680) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375425)) (node (node (lf 6107127827) (lf 1008900880973905964) (lf 6107127827) (lf 6107127827)) (node (lf 1035945575395639430) (lf 9150666042126304673878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 1044942876024799258) (lf 893029) (lf 893029)) (lf 3457393)) (node (node (lf 1368103) (lf 963870381587365942) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 1130488178931875862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 13557547082) (lf 2056419) (lf 2056419)) (lf 1116987273641295879))) (node (node (node (lf 13221568645) (lf 1053962168901124186) (lf 13221568645) (lf 13221568645)) (node (lf 91880723694654925561987088) (lf 1008911876090298432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123160135155924) (lf 1130522266879852612) (lf 123160135155924) (lf 123160135155924)) (lf 3293455)) (node (node (lf 1187981) (lf 117653516124200) (lf 1187981) (lf 1187981)) (node (lf 105015575691422) (lf 1053967664244621384) (lf 105015575691422) (lf 105015575691422)) (node (lf 13208400238163494748198) (lf 855780695619272716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375437)) (node (node (lf 4093812749) (lf 963864884029227052) (lf 4093812749) (lf 4093812749)) (node (lf 1053962173398212746) (lf 9150612004428334268512) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449960495) (lf 91270471270436) (lf 7449960495) (lf 7449960495)) (lf 3187075)) (node (node (lf 26940786663433) (lf 8486466144289054965814) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 1130496975293464602) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 15570911306) (lf 974903) (lf 974903)) (lf 125351036928011))) (node (node (node (lf 1122313) (lf 1080989262411497483) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 8412679173491640680512) (lf 3691405331) (lf 3691405331)) (node (lf 1008928926708973774) (lf 82472499068936) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162407)) (node (node (lf 1243039678052057092) (lf 1035945568885194792) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13356277955) (lf 8412697198885266473044) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 84672327663636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 14966841503) (lf 8634040091381441675308) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 1130480481410842632) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946225) (lf 12752044070) (lf 62129856946225) (lf 62129856946225)) (lf 126452897726475)) (node (node (lf 1053937981793255562) (lf 105557948629050) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 792723702222815268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 7969903274725300846660) (lf 141303956185305) (lf 141303956185305)) (lf 1026926274868150283))) (node (node (node (lf 774698310208405636) (lf 954857684640038952) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759362289686) (lf 8634112159970596012096) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1859683) (lf 12751798280) (lf 1859683) (lf 1859683)) (lf 3506477)) (node (node (lf 14429905047) (lf 1053968763756265512) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355929156955920744490) (lf 8191327227616722354196) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539301)) (node (node (lf 15235080355) (lf 8855491092258906521644) (lf 15235080355) (lf 15235080355)) (node (lf 131956429406352) (lf 76973665943564) (lf 131956429406352) (lf 131956429406352)) (node (lf 9445818464107210014896) (lf 122057199960106) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 136348770959400)) (node (node (lf 130304007577765) (lf 128649974579258) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691792317210438565960) (lf 1130525563401519142) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 2105565) (lf 126452897726536))))) (node (node (node (node (node (lf 286725) (lf 136347495497735) (lf 286725) (lf 286725)) (node (lf 1062946280693858444) (lf 1080980466318344250) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272279) (lf 1130512369530224682) (lf 15101272279) (lf 15101272279)) (lf 25636552814)) (node (node (lf 647199) (lf 1035922479140667432) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 963886874261880904) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772459235) (lf 15570370568) (lf 15772459235) (lf 15772459235)) (lf 3359031)) (node (node (lf 14563860617) (lf 1117024657037197352) (lf 14563860617) (lf 14563860617)) (node (lf 125358554259588) (lf 8486511197877514797142) (lf 125358554259588) (lf 125358554259588)) (node (lf 9224444023324234301610) (lf 122055857782806) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391851)) (node (node (lf 24741763391493) (lf 963870381587251254) (lf 24741763391493) (lf 24741763391493)) (node (lf 6107603027) (lf 104463000838156) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 12752126000) (lf 974947) (lf 974947)) (lf 94567060275244))) (node (node (node (lf 1335443) (lf 1035945568885194763) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1117015860944044090) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 16846143582) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 1695919) (lf 128649974464552) (lf 1695919) (lf 1695919)) (node (lf 499771) (lf 1026940568519524424) (lf 499771) (lf 499771)) (node (lf 125909316706469) (lf 855765302456254476) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 119857371897994) (lf 864785691287486508) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933166948361) (lf 8486529214475047567450) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 13153894432) (lf 15906726061) (lf 15906726061)) (lf 3424627)) (node (node (lf 88859811084653856798556166) (lf 1053942375476953142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308434414017740820) (lf 1130500273559961622) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 108864805060676) (lf 1728691) (lf 1728691)) (lf 100064618414134))) (node (node (node (lf 13221666949) (lf 1026943867054456843) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 1116998268757803072) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338127) (lf 1130525565817438282) (lf 6510338127) (lf 6510338127)) (lf 3227927)) (node (node (lf 1812127763) (lf 131948912115752) (lf 1812127763) (lf 1812127763)) (node (lf 12953567408) (lf 1117019159478976584) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777063) (lf 12751831052) (lf 131407277777063) (lf 131407277777063)) (lf 3539277)) (node (node (lf 2214846491) (lf 1053936877918814252) (lf 2214846491) (lf 2214846491)) (node (lf 182526178574404) (lf 9150666047623862812768) (lf 182526178574404) (lf 182526178574404)) (node (lf 132507192090799) (lf 1044931881579446308) (lf 132507192090799) (lf 132507192090799)) (lf 3441021)) (node (node (lf 58827831877675) (lf 9150566945342316298294) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 130856782774366) (lf 16712130743) (lf 16712130743)) (lf 136347495383051))) (node (node (node (lf 1138699) (lf 1080990361923141643) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (lf 3424553)) (node (node (lf 14295408773) (lf 1026940568519524392) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 8486511196778003169364) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465828) (lf 91269397528596) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3318163)) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 13893198023) (lf 1130496974085505032) (lf 13893198023) (lf 13893198023)) (node (lf 202317723697200) (lf 122056931524646) (lf 202317723697200) (lf 202317723697200)) (lf 9060286504)) (node (node (lf 26941055082509) (lf 1026926274868150330) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 1130512369127571492) (lf 1777753) (lf 1777753)) (node (lf 140754200363224) (lf 8781560015069509140550) (lf 140754200363224) (lf 140754200363224)) (lf 1116998268757737483)))) (node (node (node (node (lf 548899) (lf 963886877550231636) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 1035945568885194810) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 11812118576) (lf 16711885013) (lf 16711885013)) (lf 17249018081)) (node (node (lf 1187975) (lf 100060390408232) (lf 1187975) (lf 1187975)) (node (lf 1107989974220161190) (lf 1035944469373550664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007363) (lf 972881982244192264) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 14496743572) (lf 8412535047308448284716) (lf 14496743572) (lf 14496743572)) (node (lf 98531217785703672605851654) (lf 8634103164865969160278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 7305649328194964455450) (lf 7584194667) (lf 7584194667)) (lf 3539307)) (node (node (lf 125905692565667) (lf 864791188845625398) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916739) (lf 999876090942701580) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 122057602613296) (lf 811059) (lf 811059)) (lf 1008900880973791243))) (node (node (node (lf 1409359877) (lf 1117010364661170262) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 1117019159478976570) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675162) (lf 138001998397510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227913)) (node (node (lf 2214731789) (lf 954868679756480552) (lf 2214731789) (lf 2214731789)) (node (lf 106115691372719) (lf 1117012562409111624) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062977070778040484) (lf 855768600991186956) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227975)) (node (node (lf 2214813709) (lf 8265006130714777223212) (lf 2214813709) (lf 2214813709)) (node (lf 7181393995) (lf 8634112174264247173210) (lf 7181393995) (lf 7181393995)) (node (lf 1957999) (lf 1900576) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 127005875364007) (lf 8265096208204882935862) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 958549) (lf 130855037943876) (lf 958549) (lf 958549)) (lf 105557411708939))) (node (node (node (lf 188423) (lf 1117015861950873696) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 8412670166292385923136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376087583) (lf 630578716770140168) (lf 6376087583) (lf 6376087583)) (lf 3375389)) (node (node (lf 14161191059) (lf 1008922871206674472) (lf 14161191059) (lf 14161191059)) (node (lf 17181450416) (lf 8043744303011894837332) (lf 17181450416) (lf 17181450416)) (node (lf 131407143297191) (lf 15570403340) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 182526178525196) (lf 9150639028225121796196) (lf 182526178525196) (lf 182526178525196)) (node (lf 1080995317913796814) (lf 8191246171619522560036) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3359103)) (node (node (lf 90068884532267569981440010) (lf 8634103147273783115830) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804653084887) (lf 96764875374624) (lf 135804653084887) (lf 135804653084887)) (node (lf 1117028512710705334) (lf 909835989131280454) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 954868679756480523))) (node (node (node (lf 614411) (lf 1117021358502264839) (lf 614411) (lf 614411)) (node (lf 11946721428) (lf 8412724209487914467392) (lf 11946721428) (lf 11946721428)) (node (lf 193520556769312) (lf 91268592222216) (lf 193520556769312) (lf 193520556769312)) (lf 3244331)) (node (node (lf 10256632915856606773254) (lf 1117012562409111592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8338874188302428700867) (lf 8634103163766457532500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549880548) (lf 118757188632596) (lf 136355549880548) (lf 136355549880548)) (lf 3490145)) (node (node (lf 3422904355) (lf 8486511174787770613804) (lf 3422904355) (lf 3422904355)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 7453376409769309945894) (lf 16175194289) (lf 16175194289)) (lf 123151745089547)) (node (node (lf 90673421238059478307651596) (lf 1116998268757737530) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348809) (lf 1130496976098770982) (lf 53332287348809) (lf 53332287348809)) (node (lf 958525) (lf 8781650087062056714310) (lf 958525) (lf 958525)) (lf 117656804573256)))) (node (node (node (node (lf 1204357) (lf 1035944471588290644) (lf 1204357) (lf 1204357)) (node (lf 11879702699) (lf 1035947767908483130) (lf 11879702699) (lf 11879702699)) (node (lf 52232909905947) (lf 1130512369932877872) (lf 52232909905947) (lf 52232909905947)) (lf 17248821441)) (node (node (lf 1302667) (lf 1053942375476805672) (lf 1302667) (lf 1302667)) (node (lf 33539064422427) (lf 981902372551442504) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876069) (lf 7453376393276635529224) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 1269787) (lf 864785690750566444) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 9150621006130030886998) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194661) (lf 882809990904578074) (lf 7584194661) (lf 7584194661)) (lf 3375473)) (node (node (lf 125905692565637) (lf 8633941017687197483062) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134419) (lf 138001461182484) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1071984266475061296) (lf 2023651) (lf 2023651)) (lf 1053936877918584839))) (node (node (node (lf 9463472261) (lf 1035947767908483083) (lf 9463472261) (lf 9463472261)) (node (lf 35737416572945) (lf 954868679756546112) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101305051) (lf 16846225598) (lf 15101305051) (lf 15101305051)) (lf 3211535)) (node (node (lf 3288604689) (lf 1080969471201902632) (lf 3288604689) (lf 3288604689)) (node (lf 105565935550622) (lf 1080987063388209224) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 6494001588452941152268) (lf 61029808136231) (lf 61029808136231)) (lf 3408201)) (node (node (lf 2214764557) (lf 8855301941074556616748) (lf 2214764557) (lf 2214764557)) (node (lf 129207314768067) (lf 9150666044325327929434) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 127556502716448) (lf 62129856897071) (lf 62129856897071)) (lf 3473785)) (node (node (lf 1035927981531652230) (lf 8043744286519220420662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972894631594852500) (lf 1130534358420930582) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 15570878534) (lf 8121147447) (lf 8121147447)) (lf 117653516009483))) (node (node (node (lf 1237127) (lf 1035953265466703883) (lf 1237127) (lf 1237127)) (node (lf 1080969475564863632) (lf 9150539929242110165056) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025162959) (lf 81372987424776) (lf 123710025162959) (lf 123710025162959)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 1080980466318344232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 8634040113371674230868) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 1044942875085275148) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145)) (node (node (lf 14966579355) (lf 8855392013067104190508) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 96768163708966) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3473791)) (node (node (lf 8633859947400709554314) (lf 8855491097756464660534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122609976533143) (lf 138002265882656) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 130857454518382) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981890277923356683))) (node (node (node (lf 1663115) (lf 94561892663336) (lf 1663115) (lf 1663115)) (node (lf 30239992635415) (lf 8634103152771341254720) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305049) (lf 96766150443016) (lf 15101305049) (lf 15101305049)) (lf 3375405)) (node (node (lf 14429642899) (lf 1117015860944044072) (lf 14429642899) (lf 14429642899)) (node (lf 55531042054213) (lf 9150621005030519259220) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355938164705535475786) (lf 8191237155624174780436) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613)) (node (node (lf 15235063971) (lf 8855464070661142249516) (lf 15235063971) (lf 15235063971)) (node (lf 16107962574) (lf 1130484879725854732) (lf 16107962574) (lf 16107962574)) (node (lf 141303419314353) (lf 96768432144426) (lf 141303419314353) (lf 141303419314353)) (lf 131950455947304)) (node (node (lf 97318390292621) (lf 123151745351738) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 1130512369261789222) (lf 66526963769429) (lf 66526963769429)) (lf 2056429) (lf 125353386082376)))) (node (node (node (node (lf 1597575) (lf 1117009264881107028) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 1026943867054456890) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224209946) (lf 2056382) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3252619)) (node (node (lf 1433735) (lf 4832313384) (lf 1433735) (lf 1433735)) (node (lf 1414163272302936090) (lf 1053959967663112264) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 107598678076771388835266596) (lf 8191327221019652587528) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193)) (node (node (lf 6107389979) (lf 1026915279751823404) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575865442438) (lf 8412724223781565628506) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315693613) (lf 1071984264998666266) (lf 7315693613) (lf 7315693613)) (lf 3482023)) (node (node (lf 30239321546787) (lf 981884780365283382) (lf 30239321546787) (lf 30239321546787)) (node (lf 1744981) (lf 137998775877654) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 14497071192) (lf 2056403) (lf 2056403)) (lf 1116987273641295883))) (node (node (node (lf 10000375941) (lf 1080983764853276683) (lf 10000375941) (lf 10000375941)) (node (lf 91882494582086001678942224) (lf 1026926274868215872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1826911) (lf 1130514570432561222) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 11879456905) (lf 123151745351720) (lf 11879456905) (lf 11879456905)) (node (lf 1581121) (lf 1080989262411497544) (lf 1581121) (lf 1581121)) (node (lf 128108608643271) (lf 7231916387398939181068) (lf 128108608643271) (lf 128108608643271)) (lf 3391821)) (node (node (lf 1279055281669750796) (lf 981879282807144492) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 8634058124478159274122) (lf 8634112177562782056544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 7305658340891777351716) (lf 7449927759) (lf 7449927759)) (lf 3219847)) (node (node (lf 26940786647049) (lf 9150548930943806783542) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232775721031) (lf 16845586458) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 122060286967896) (lf 7986798647) (lf 7986798647)) (lf 126450682773515))) (node (node (node (lf 9740061023700435124228) (lf 1117018059967332363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499315) (lf 8486466149786613104704) (lf 1499315) (lf 1499315)) (node (lf 1008928926708973726) (lf 693629111553441800) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211559)) (node (node (lf 1220755) (lf 1053959967663112232) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 8486484175180238897236) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 855768601528057876) (lf 132506789404901) (lf 132506789404901)) (lf 3473755)) (node (node (lf 4362346527) (lf 8855401020266358947884) (lf 4362346527) (lf 4362346527)) (node (lf 1695947) (lf 1130488177992351752) (lf 1695947) (lf 1695947)) (node (lf 202317723713644) (lf 107763280150566) (lf 202317723713644) (lf 202317723713644)) (lf 94560953106439)) (node (node (lf 1417261) (lf 954868679756480570) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1130500274499485732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186392) (lf 8191327254005001420868) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1035933474257109003))) (node (node (node (lf 79174300680324) (lf 963864884028997672) (lf 79174300680324) (lf 79174300680324)) (node (lf 11437512780695877238806) (lf 9150620994035402981440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 107761266884616) (lf 6913040483) (lf 6913040483)) (lf 3522861)) (node (node (lf 118209782145171) (lf 1080990361923141672) (lf 118209782145171) (lf 118209782145171)) (node (lf 125358554259650) (lf 8412697199984778100822) (lf 125358554259650) (lf 125358554259650)) (node (lf 13355938164155175485482) (lf 1071984264596013076) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359079)) (node (node (lf 12013887651) (lf 9150638997438796218412) (lf 12013887651) (lf 12013887651)) (node (lf 131956429406352) (lf 137998104789004) (lf 131956429406352) (lf 131956429406352)) (node (lf 974965) (lf 15570649130) (lf 974965) (lf 974965)) (lf 819749693805658123)) (node (node (lf 792728653582860428) (lf 131948912115770) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622509781) (lf 1130500274902138922) (lf 123709622509781) (lf 123709622509781)) (lf 1941725) (lf 126450682888203))))) (node (node (node (node (node (lf 548869) (lf 136348502523976) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1117009263874179130) (lf 1433647) (lf 1433647)) (node (lf 16711885015) (lf 1130514568553513002) (lf 16711885015) (lf 16711885015)) (lf 25636552798)) (node (node (lf 647215) (lf 1053936877918584872) (lf 647215) (lf 647215)) (node (lf 135802505322663) (lf 981901273039798344) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789635) (lf 130851011411976) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 14563844233) (lf 7084369473998944649260) (lf 14563844233) (lf 14563844233)) (node (lf 1630279) (lf 8634085150467459645526) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 10335027226) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3441003)) (node (node (lf 55528357437477) (lf 1008906378532044854) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107619411) (lf 138001461116940) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 107763951239216) (lf 974931) (lf 974931)) (lf 94567328710700))) (node (node (node (lf 1597587) (lf 1035945571368353878) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 1053967664244621370) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 2056424) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 131948912001064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575917) (lf 1035947767908483144) (lf 4362575917) (lf 4362575917)) (node (lf 130307766132901) (lf 6125012663782550487052) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)) (node (node (lf 119857170497674) (lf 7822284272944942678060) (lf 119857170497674) (lf 119857170497674)) (node (lf 1477229061188665412) (lf 8634103167064992415834) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16175177957) (lf 13288128544) (lf 16175177957) (lf 16175177957)) (lf 3473779)) (node (node (lf 88859811120685952419553286) (lf 1080963973643829302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12544308436063486509076) (lf 16845553686) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1126035161941164210) (lf 118760409858116) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1008906378532012043))) (node (node (node (lf 13221798021) (lf 1035951066443415563) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 7896161332227578953792) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338079) (lf 1130534361910591562) (lf 6510338079) (lf 6510338079)) (lf 3277079)) (node (node (lf 10134659219) (lf 136347495497768) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922736) (lf 1080992560946430024) (lf 140750441922736) (lf 140750441922736)) (node (lf 135805324288199) (lf 107761535320076) (lf 135805324288199) (lf 135805324288199)) (lf 3375445)) (node (node (lf 2214846487) (lf 1080958476085690412) (lf 2214846487) (lf 2214846487)) (node (lf 182523896823820) (lf 8855473108646722584676) (lf 182523896823820) (lf 182523896823820)) (node (lf 132507192058063) (lf 12752027684) (lf 132507192058063) (lf 132507192058063)) (lf 3473789)) (node (node (lf 90067113590792198824411146) (lf 8412724203990356328502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511405016791359471638) (lf 137999715434528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 15973810286) (lf 16577781975) (lf 16577781975)) (lf 136348770959418))) (node (node (node (lf 106507) (lf 1117019159478976523) (lf 106507) (lf 106507)) (node (lf 12013838485) (lf 8634058116775067467840) (lf 12013838485) (lf 12013838485)) (node (lf 53332690018337) (lf 855774098280972296) (lf 53332690018337) (lf 53332690018337)) (lf 3457321)) (node (node (lf 1745045) (lf 1035947767908483112) (lf 1745045) (lf 1745045)) (node (lf 15235342531) (lf 8634085149367948017748) (lf 15235342531) (lf 15235342531)) (node (lf 131957033582820) (lf 855775198597922836) (lf 131957033582820) (lf 131957033582820)) (lf 3342687)) (node (node (lf 2617548835) (lf 8855419034664868462636) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 1130500272620437512) (lf 14966972619) (lf 14966972619)) (node (lf 16175194345) (lf 15570616358) (lf 16175194345) (lf 16175194345)) (lf 116553870016523)) (node (node (lf 90671650296583557193433100) (lf 1035933474257109050) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53332287348821) (lf 1130514568150859812) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 8191327255104513048646) (lf 2056427) (lf 2056427)) (lf 1116998270033264704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901273039798283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 1117010363385823290) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 16845766704) (lf 16711950553) (lf 16711950553)) (lf 17249018049)) (node (node (lf 1302673) (lf 954863182198259752) (lf 1302673) (lf 1302673)) (node (lf 1107989974220161174) (lf 1053958868151468104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007331) (lf 7305793433487435923464) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 118757323341960) (lf 8633895976193365557292) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217821735768226848774) (lf 8855464093750886432854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742821) (lf 91269800181786) (lf 7315742821) (lf 7315742821)) (lf 3285391)) (node (node (lf 15369281699) (lf 7822284278442500816950) (lf 15369281699) (lf 15369281699)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 15570698288) (lf 679987) (lf 679987)) (lf 1026915279751708683))) (node (node (node (lf 2483101701) (lf 1008926169741606923) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 1080992560946430010) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224371956933029609626) (lf 138002266832970) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260681)) (node (node (lf 3288473613) (lf 963875879145439272) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372703) (lf 1026943867054456904) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062975421309026468) (lf 9395503116) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 1812111373) (lf 8412580083304722071596) (lf 1812111373) (lf 1812111373)) (node (lf 58829979639883) (lf 8855473103149164445786) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 15972810784) (lf 62129856929895) (lf 62129856929895)) (lf 3408249)) (node (node (lf 819750800901554310) (lf 8412670160794827784246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 111063962566726) (lf 991351) (lf 991351)) (lf 105562444922938))) (node (node (node (lf 319495) (lf 1117015860944044043) (lf 319495) (lf 319495)) (node (lf 1080969475564880044) (lf 8486457142587358347328) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376054863) (lf 6493884492663606050824) (lf 6376054863) (lf 6376054863)) (lf 3391773)) (node (node (lf 10403111059) (lf 1026937269984591912) (lf 10403111059) (lf 10403111059)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 130851279847436) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 8781541981979301953572) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3383707)) (node (node (lf 129204361732267) (lf 8855464076158700388406) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415303) (lf 138000520839200) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 972886383914582086) (lf 2039929) (lf 2039929)) (lf 954868683447631936))) (node (node (node (lf 1155211) (lf 1117021359777448042) (lf 1155211) (lf 1155211)) (node (lf 11946721428) (lf 8634085138372831739968) (lf 11946721428) (lf 11946721428)) (node (lf 15101321437) (lf 7305658325498614562824) (lf 15101321437) (lf 15101321437)) (lf 3260715)) (node (node (lf 10256777031044682629126) (lf 1026943867054456872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 15570468884) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 11208532131) (lf 8634085127377715462188) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 1130525561388253192) (lf 16040845519) (lf 16040845519)) (node (lf 16175177961) (lf 8191246172719034187814) (lf 16175177961) (lf 16175177961)) (lf 125351036780555)) (node (node (lf 90673421238057828838834188) (lf 116553870278714) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 66526963769431) (lf 1130500274633703462) (lf 66526963769431) (lf 66526963769431)) (node (lf 892989) (lf 1044953874362466378) (lf 892989) (lf 892989)) (lf 117657073008712)))) (node (node (node (node (lf 1335429) (lf 1035944469373550603) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1053962166686400570) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 1433739) (lf 1080963973643681832) (lf 1433739) (lf 1433739)) (node (lf 32439015923739) (lf 1008923970718318664) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930162520133) (lf 8191246156226359771144) (lf 59930162520133) (lf 59930162520133)) (lf 3522875)) (node (node (lf 6107160603) (lf 94562832302124) (lf 6107160603) (lf 6107160603)) (node (lf 963883583311200390) (lf 8855491115348650704982) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 925805) (lf 127556100767770) (lf 925805) (lf 925805)) (lf 3408241)) (node (node (lf 15369281669) (lf 9150449851752004452406) (lf 15369281669) (lf 15369281669)) (node (lf 14698569923) (lf 1130514567077117972) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 13154893892) (lf 2023635) (lf 2023635)) (lf 1053936877918584843))) (node (node (node (lf 10000343173) (lf 1035947770391609434) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446953) (lf 963875879145504832) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853205) (lf 130854635348078) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 9731940489) (lf 1116998268757737512) (lf 9731940489) (lf 9731940489)) (node (lf 105565935485086) (lf 1117015860944044104) (lf 105565935485086) (lf 105565935485086)) (node (lf 13208400242012121219142) (lf 91268860657676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457353)) (node (node (lf 4093911061) (lf 9150449846254446313516) (lf 4093911061) (lf 4093911061)) (node (lf 981897982089117834) (lf 8634103170363527299168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 127557845057568) (lf 7449960551) (lf 7449960551)) (lf 3506553)) (node (node (lf 26940786663461) (lf 8265105215404137693238) (lf 26940786663461) (lf 26940786663461)) (node (lf 990909030104334484) (lf 137999044313114) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974951) (lf 130855172161606) (lf 974951) (lf 974951)) (lf 119852807700491))) (node (node (node (lf 1368199) (lf 1053967664244621323) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 8043744292016778559552) (lf 1466419) (lf 1466419)) (node (lf 122610245099727) (lf 855765302187819016) (lf 122610245099727) (lf 122610245099727)) (lf 3244321)) (node (node (lf 1220629) (lf 1117009263874179112) (lf 1220629) (lf 1220629)) (node (lf 5570650179) (lf 8855401042256591503444) (lf 5570650179) (lf 5570650179)) (node (lf 9076843046387410583718) (lf 7969903243938975268876) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 137998776573974) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 7305703377987562766374) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506559)) (node (node (lf 1053937981860438154) (lf 9150639002936354357302) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804116066455) (lf 138003608223776) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307144792) (lf 8191246189211708604484) (lf 206716307144792) (lf 206716307144792)) (lf 981890281211904064))) (node (node (node (lf 1155085) (lf 864785690750451752) (lf 1155085) (lf 1155085)) (node (lf 1396146124410372118) (lf 8855464081656258527296) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 17248821465) (lf 7305703361494888349704) (lf 17248821465) (lf 17248821465)) (lf 3391789)) (node (node (lf 12282224791) (lf 1080989262411497512) (lf 12282224791) (lf 12282224791)) (node (lf 6778691653) (lf 8855491114249139077204) (lf 6778691653) (lf 6778691653)) (node (lf 13355938164705535475754) (lf 8191246162823429537812) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457381)) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 15034073232) (lf 1130485979237498892) (lf 15034073232) (lf 15034073232)) (node (lf 16175145137) (lf 855780697632538666) (lf 16175145137) (lf 16175145137)) (lf 131948911853579)) (node (node (lf 130303739125901) (lf 125351037042746) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426865737) (lf 1130514568285077542) (lf 66526426865737) (lf 66526426865737)) (lf 2056413) (lf 125351037042699)))) (node (node (node (node (lf 1204363) (lf 1117009263874179083) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1035951066443415610) (lf 12819226795) (lf 12819226795)) (node (lf 1558295504352788506) (lf 16845946950) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 1695879) (lf 119852807700520) (lf 1695879) (lf 1695879)) (node (lf 11584825526706189451290) (lf 1080981565829988424) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 13134604257418382180388) (lf 1044953869933281288) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440961)) (node (node (lf 50031738740763) (lf 1053936877918699564) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964805) (lf 8634085152666482901082) (lf 48933166964805) (lf 48933166964805)) (node (lf 892973) (lf 11140382752) (lf 892973) (lf 892973)) (lf 3539313)) (node (node (lf 30239724216359) (lf 1008906378532159542) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 14899724382) (lf 2056371) (lf 2056371)) (lf 1116987274916986924))) (node (node (node (lf 11074117765) (lf 1117012562409111563) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 1035933474257174592) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690034775) (lf 1130525565549002822) (lf 53332690034775) (lf 53332690034775)) (lf 3195157)) (node (node (lf 1187977) (lf 125351037042728) (lf 1187977) (lf 1187977)) (node (lf 175926223011888) (lf 1117018059967332424) (lf 175926223011888) (lf 175926223011888)) (node (lf 128108608643239) (lf 7305703363693911605260) (lf 128108608643239) (lf 128108608643239)) (lf 3440973)) (node (node (lf 1279055281267048460) (lf 1008900880974020652) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 5033730061) (lf 9150621011627589025888) (lf 5033730061) (lf 5033730061)) (node (lf 110620845065368920025317422) (lf 1044926384021225508) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375485)) (node (node (lf 1333091880732508196) (lf 8412697182392592056374) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 52232775720983) (lf 138001461231642) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 15571026008) (lf 7986667575) (lf 7986667575)) (lf 128649974464523))) (node (node (node (lf 9740205138888510980100) (lf 1117018061242564708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466531) (lf 8634040102376557953088) (lf 1466531) (lf 1466531)) (node (lf 1008928926708908190) (lf 7305604282303086018568) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)) (node (node (lf 14295408787) (lf 1080981565829988392) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 8855419056655101018196) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 9932374036) (lf 136904835916005) (lf 136904835916005)) (lf 3490139)) (node (node (lf 4362346513) (lf 9150548925446248644652) (lf 4362346513) (lf 4362346513)) (node (lf 1695943) (lf 137997836353544) (lf 1695943) (lf 1695943)) (node (lf 1657386792662171696) (lf 108862791794726) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 94560953106443)) (node (node (lf 26941055131685) (lf 963875879145439290) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 16845668388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754200477928) (lf 1044953873959813188) (lf 140754200477928) (lf 140754200477928)) (lf 1053947873035026443))) (node (node (node (lf 94567664820362) (lf 981879282806915112) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396180759362191382) (lf 8855491103254022799424) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 7181475939) (lf 108860778528776) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 7896026205551422750854) (lf 1117019159478976552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 116561454579844) (lf 8486484176279750525014) (lf 116561454579844) (lf 116561454579844)) (node (lf 130307900137643) (lf 891795194289324054) (lf 130307900137643) (lf 130307900137643)) (lf 3424615)) (node (node (lf 15235113123) (lf 9150666019036560490540) (lf 15235113123) (lf 15235113123)) (node (lf 16107962512) (lf 1130496974353940492) (lf 16107962512) (lf 16107962512)) (node (lf 958563) (lf 130853293113386) (lf 958563) (lf 958563)) (lf 94561892663307)) (node (node (lf 1062946280693907620) (lf 136347495497786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136903762043093) (lf 16845717546) (lf 136903762043093) (lf 136903762043093)) (lf 140754267504860) (lf 128651921014856))))) (node (node (node (node (node (lf 286739) (lf 136347495497739) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 1008923970718318650) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930389) (lf 1130525563669954602) (lf 136904298930389) (lf 136904298930389)) (lf 25636487262)) (node (node (lf 81605370723245044590002182) (lf 1080958476085461032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505322647) (lf 1008922871206674504) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789603) (lf 882809989696618504) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 10067542152) (lf 819749695013699628) (lf 10067542152) (lf 10067542152)) (node (lf 56630687899719) (lf 9150593984532266614870) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444022773874507946) (lf 104463939665946) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3457387)) (node (node (lf 10773096719422698307588) (lf 1026920777309962294) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430150867) (lf 1130514566540247052) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 108863462883376) (lf 974899) (lf 974899)) (lf 963864884028997643))) (node (node (node (lf 1597603) (lf 1053959967663112203) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1080989262411497530) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 16846274670) (lf 122610245001371) (lf 122610245001371)) (lf 3383707)) (node (node (lf 1187857) (lf 136347495383080) (lf 1187857) (lf 1187857)) (node (lf 532541) (lf 1053962166686400584) (lf 532541) (lf 532541)) (node (lf 128108474179749) (lf 6272586616372495335436) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 981871590588432522) (lf 7896071249239915102252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1477229061188665352) (lf 8855464095949909688410) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175177901) (lf 14496235552) (lf 16175177901) (lf 16175177901)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 1116992771199664182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117112149942421) (lf 138001461198870) (lf 117112149942421) (lf 117112149942421)) (node (lf 991349) (lf 122058944790596) (lf 991349) (lf 991349)) (lf 1026920779927552054))) (node (node (node (lf 1105927) (lf 1053965465221333003) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 8043735284817523802176) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087639) (lf 1130534363252768862) (lf 6376087639) (lf 6376087639)) (lf 3293463)) (node (node (lf 10403094675) (lf 963886874261880872) (lf 10403094675) (lf 10403094675)) (node (lf 17181450430) (lf 1117021358502264904) (lf 17181450430) (lf 17181450430)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863)) (lf 3391829)) (node (node (lf 6375612447) (lf 1116987273641525292) (lf 6375612447) (lf 6375612447)) (node (lf 182526178574348) (lf 9150621013826612281444) (lf 182526178574348) (lf 182526178574348)) (node (lf 131407411994831) (lf 15570599972) (lf 131407411994831) (lf 131407411994831)) (lf 3506557)) (node (node (lf 90068884478223274941366282) (lf 8634085132875273601078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 137999849668640) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 891820491110137924) (lf 16577781943) (lf 16577781943)) (lf 105562176553024))) (node (node (node (lf 221195) (lf 1117019160754192486) (lf 221195) (lf 221195)) (node (lf 1458340) (lf 8855419045659984740416) (lf 1458340) (lf 1458340)) (node (lf 193520556818520) (lf 7305649318299359805448) (lf 193520556818520) (lf 193520556818520)) (lf 3522857)) (node (node (lf 14295408773) (lf 1053962166686400552) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 8855446078252865290324) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093924) (lf 7305658332095684329492) (lf 136355080093924) (lf 136355080093924)) (lf 3408225)) (node (node (lf 2885984291) (lf 9150566939844758159404) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 16845438984) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074417) (lf 130853024677926) (lf 132507192074417) (lf 132507192074417)) (lf 119852807553035)) (node (node (lf 90673421238059478307651620) (lf 1053947873035026490) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106603593) (lf 1130525563267301412) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 1044953874094030918) (lf 2056411) (lf 2056411)) (lf 116557292929096)))) (node (node (node (node (lf 1106053) (lf 1008922873824018516) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 1008926169741606970) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454570708) (lf 104465416757296) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 17248952545)) (node (node (lf 1433745) (lf 981884780365135912) (lf 1433745) (lf 1433745)) (node (lf 1107986125593821334) (lf 1080980466318344264) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772442819) (lf 8191237149027105013768) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 14496743560) (lf 8855256905078282829868) (lf 14496743560) (lf 14496743560)) (node (lf 98531217821735768159698950) (lf 9150611998930776129622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893035) (lf 12751945754) (lf 893035) (lf 893035)) (lf 3309935)) (node (node (lf 11611185285) (lf 7896071254737473241142) (lf 11611185285) (lf 11611185285)) (node (lf 14698602707) (lf 1130488178797658132) (lf 14698602707) (lf 14698602707)) (node (lf 13651122103079349665842) (lf 130853695766576) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026915282369413164))) (node (node (node (lf 4630585349) (lf 1026940568519524363) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672361) (lf 1117021358502264890) (lf 62125695672361) (lf 62125695672361)) (node (lf 9224362949183415074970) (lf 138003206357080) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293449)) (node (node (lf 2214731785) (lf 981890277923356712) (lf 2214731785) (lf 2214731785)) (node (lf 864796144030826654) (lf 1035951066443415624) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070777794724) (lf 104463000141836) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293511)) (node (node (lf 4093861909) (lf 8486367059599694495788) (lf 4093861909) (lf 4093861909)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 108864402407456) (lf 7584211051) (lf 7584211051)) (lf 3424633)) (node (node (lf 1035923583015338118) (lf 8634031089679745056822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990910679573217476) (lf 1130525562327777302) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 118760544075846) (lf 8121147495) (lf 8121147495)) (lf 9060286522))) (node (node (node (lf 581639) (lf 1117015862219309152) (lf 581639) (lf 581639)) (node (lf 1080961229026328720) (lf 8634031095177303195712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105784551419033653416149022) (lf 76974940848136) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473693)) (node (node (lf 12013723795) (lf 1035944469373550632) (lf 12013723795) (lf 12013723795)) (node (lf 4765294659) (lf 8412679184486756958292) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 127556100653068) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285)) (node (node (lf 10671579287) (lf 8486457131592242069548) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 9150639029324633423974) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7969903257133114802212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255)) (node (node (lf 129204227498147) (lf 9150611981338590085174) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311441649815) (lf 2056224) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583256) (lf 999907981678854214) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 963875879145439243))) (node (node (node (lf 1269899) (lf 1117024657037197323) (lf 1269899) (lf 1269899)) (node (lf 1343636) (lf 9150593972437638709312) (lf 1343636) (lf 1343636)) (node (lf 15101321433) (lf 1044926382142177288) (lf 15101321433) (lf 15101321433)) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 1035951066443415592) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5704851525) (lf 9150611997831264501844) (lf 5704851525) (lf 5704851525)) (node (lf 61030211084331) (lf 882809990501924884) (lf 61030211084331) (lf 61030211084331)) (lf 3375461)) (node (node (lf 11476967587) (lf 9150593961442522431532) (lf 11476967587) (lf 11476967587)) (node (lf 16175079631) (lf 138004279656456) (lf 16175079631) (lf 16175079631)) (node (lf 16175177905) (lf 1044943976341749798) (lf 16175177905) (lf 16175177905)) (lf 126450682626059)) (node (node (lf 90673421238059478307602444) (lf 117653516124218) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426882121) (lf 16845684774) (lf 66526426882121) (lf 66526426882121)) (node (lf 208914994790460) (lf 1071984269159415896) (lf 208914994790460) (lf 208914994790460)) (lf 123154362794056)))) (node (node (node (node (lf 1597573) (lf 1053958868151468043) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 1080983764853276730) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 138004279984176) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3187075)) (node (node (lf 1695883) (lf 1116992771199516712) (lf 1695883) (lf 1695883)) (node (lf 1414163272303001642) (lf 1026938369496236104) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 13134604257418382426180) (lf 1044943974328483848) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3350935)) (node (node (lf 3959644179) (lf 954857684640153644) (lf 3959644179) (lf 3959644179)) (node (lf 1035941177349128326) (lf 9150639020528540401750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194605) (lf 7305793443383040573466) (lf 7584194605) (lf 7584194605)) (lf 3441009)) (node (node (lf 1026915284114751620) (lf 954863182198407222) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 1130525562193559572) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 13289111622) (lf 2023603) (lf 2023603)) (lf 1053936880133685292))) (node (node (node (lf 11074084997) (lf 1053962166686400523) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446929) (lf 981890277923422272) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101305045) (lf 138004682752110) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 11879456909) (lf 116553870278696) (lf 11879456909) (lf 11879456909)) (node (lf 864796144030826654) (lf 1035953265466703944) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219110) (lf 7453250294686092181516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211)) (node (node (lf 4093911053) (lf 954857684640268332) (lf 4093911053) (lf 4093911053)) (node (lf 1053955576127045770) (lf 8855464099248444571744) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 130857453862944) (lf 7449960527) (lf 7449960527)) (lf 3539321)) (node (node (lf 22542605918217) (lf 8412679167994082541622) (lf 22542605918217) (lf 22542605918217)) (node (lf 990910679573102740) (lf 1130494776270176282) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974935) (lf 122059347443786) (lf 974935) (lf 974935)) (lf 123154631229498))) (node (node (node (lf 1630343) (lf 1053967666459263076) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 8265105220901695832128) (lf 3959873587) (lf 3959873587)) (node (lf 122610245099679) (lf 7305577260705321746440) (lf 122610245099679) (lf 122610245099679)) (lf 3178789)) (node (node (lf 5704425491) (lf 981902372551442472) (lf 5704425491) (lf 5704425491)) (node (lf 6644392003) (lf 9150548947436481200212) (lf 6644392003) (lf 6644392003)) (node (lf 9076870068535266164902) (lf 1044946173620207628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835)) (node (node (lf 14966579351) (lf 8486466138791496826924) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 16845881461) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 1044931881713664038) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 1053936882281627786) (lf 9150666024534118629430) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 1044943978355015748) (lf 136905775456473) (lf 136905775456473)) (lf 1008911876090232843))) (node (node (node (lf 368653) (lf 94562832187432) (lf 368653) (lf 368653)) (node (lf 1396180759362289702) (lf 9150611986836148224064) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1153045214564942040) (lf 1044931879700398088) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457325)) (node (node (lf 14429708439) (lf 1117018059967332392) (lf 14429708439) (lf 14429708439)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 13355938164705535279146) (lf 1044943975133790228) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506533)) (node (node (lf 12013854883) (lf 9150620983040286703660) (lf 12013854883) (lf 12013854883)) (node (lf 16107815056) (lf 1130488178260787212) (lf 16107815056) (lf 16107815056)) (node (lf 17248952497) (lf 12752076842) (lf 17248952497) (lf 17248952497)) (lf 136347495235595)) (node (node (lf 97318390243469) (lf 126450682888250) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 1130522264866586662) (lf 66526963769417) (lf 66526963769417)) (lf 2105581) (lf 125353654517832)))) (node (node (node (node (lf 1335435) (lf 1008923973335646294) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1053965465221333050) (lf 16040452267) (lf 16040452267)) (node (lf 12765570287405265141786) (lf 16845979722) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3449251)) (node (node (lf 1433759) (lf 123151745237032) (lf 1433759) (lf 1433759)) (node (lf 4362575931) (lf 1117010363385823304) (lf 4362575931) (lf 4362575931)) (node (lf 128108474425541) (lf 1044957168468213768) (lf 128108474425541) (lf 128108474425541)) (lf 3473729)) (node (node (lf 120407194820755) (lf 1080958476085575724) (lf 120407194820755) (lf 120407194820755)) (node (lf 40136939708425) (lf 8855446081551400173658) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177963) (lf 891809487940616224) (lf 16175177963) (lf 16175177963)) (lf 3359091)) (node (node (lf 56628540153895) (lf 1026920777310076982) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308436063486623812) (lf 1130494776001740822) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 1900734) (lf 1859795) (lf 1859795)) (lf 100059450884107))) (node (node (node (lf 13221601413) (lf 1117012563684425818) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 1053947873035092032) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338139) (lf 1130534361642156102) (lf 6510338139) (lf 6510338139)) (lf 3162391)) (node (node (lf 1450129) (lf 126450682888232) (lf 1450129) (lf 1450129)) (node (lf 175926223011872) (lf 1053968763756265544) (lf 175926223011872) (lf 175926223011872)) (node (lf 135805726957799) (lf 7969786150348663422988) (lf 135805726957799) (lf 135805726957799)) (lf 3457357)) (node (node (lf 1279055281669701644) (lf 1026915279751938092) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 7315480589) (lf 8855491120846208843872) (lf 7315480589) (lf 7315480589)) (node (lf 132507192090855) (lf 96768029491236) (lf 132507192090855) (lf 132507192090855)) (lf 3391869)) (node (node (lf 1333091880732491784) (lf 8634058111277509328950) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48934106488855) (lf 1130512368456482842) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 130856380121176) (lf 16712130791) (lf 16712130791)) (lf 128652189450298))) (node (node (node (lf 79791760605864921497911300) (lf 1053968763756265483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466515) (lf 8855401031261475225664) (lf 1466515) (lf 1466515)) (node (lf 1008928926440472734) (lf 9127067656) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260711)) (node (node (lf 14295408787) (lf 1117010363385823272) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803303) (lf 104463537012756) (lf 136905372803303) (lf 136905372803303)) (lf 3539291)) (node (node (lf 6510092321) (lf 8265123224305089069100) (lf 6510092321) (lf 6510092321)) (node (lf 1827023) (lf 1130493675550572552) (lf 1827023) (lf 1827023)) (node (lf 1657386792662171696) (lf 111061815083046) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3892641803)) (node (node (lf 26941055131661) (lf 981890277923356730) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 138001461313572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 1044957172494745668) (lf 140754200477912) (lf 140754200477912)) (lf 1053947875249963072))) (node (node (node (lf 94567463469188) (lf 1008900880973791272) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642841255) (lf 9150639008433912496192) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181492323) (lf 118756383326216) (lf 7181492323) (lf 7181492323)) (lf 3244337)) (node (node (lf 10134659209) (lf 1080992560946429992) (lf 10134659209) (lf 10134659209)) (node (lf 125357547602052) (lf 8634058128869695373398) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224444023324234498250) (lf 91269531746326) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 864791188308705334) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 792710508083281932) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7969876238833885413418) (lf 958547) (lf 958547)) (lf 864785690750451723)) (node (node (lf 1062946280693907596) (lf 1008922871206674490) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 138001461362730) (lf 14564384981) (lf 14564384981)) (lf 7986864223) (lf 128652189450312))))))
set_option maxRecDepth 524288 in
private def p28551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd842b285508e971d343a58e7e8eb73a8411385e70b3a16642c885e51d32309c5f0820b1d7e21cc43e88850eba1d6c441852f0a6e136472b8ef91dce3bec5c782689dcf04747738e189df72ee42788bc09df316747458ecb04cd3afe1138e9917c23abc5f781b503722f745b38ebf1d1702347454ebf806e018274cc2270be2089474482251d42089c2f385910be217942cd80a1028205440aa81590aaa3af41658ed109960ac41f082711d3230746118ebf10fa111c43d4ebf86aa08a41198ba517760f0c06180f09d33179c4948927088e308a742c36101492ed6103820917d52e4605a8ebe971f031c7424b77811a024c74c4b7397222e3c5b9812916ed2e3e099812b171d2e465c88bb5025a2dea772cee51732050c5cd4eb3838e021c75986689def179c2f28c051cae300a77ac1690966069a779c7290cb93bc6394862a97e7179c2f2835306ae2fd472b8bf281e3012c0438ec701e13bbe3a6868a9ddb028415c4eeb8bce1794774c07306713b9e05980b116b93b960a2814917693a6e5fa84b31875386674d823a8e3f163c2f78e190e3d3b8e3028ee18bde38643a54edf9c061bba754c58f1d521bba74ec03d00f1186e0358ee1009a05547678c0702963b7c0438e9d0c6a0aec30d82b10cba09c40d24ee181662f2276fc1551d9e301c0a5806b009a076c76e8087014e02c40568b631d7e2df276ec1db009a18d430d865d034a09c474982b9012a01dc03e8b7c8cb701a402681691daa071c32d873b0cd13b16762865c9d9f0da47674e5197ea2da476a80b11ca13b4e05681e304753afe036803300f119661ad8ed28c3b0d4c1ab8c3a8c2f196433086170c3a18a43578ebe9db718d40434ebf9d7e017a76cc087061618d476bc7290d553b560b481a29da701b42f385e506713b462f8859d0b220a3c16582b09d9f179c1e984609d9b179c2f2835306ae305472b8c129c9f13c41698415065d049e037812697c3393c75b8ea117fa309c11085f100d2303416582b1056a09c4141814102b205445f0400180b600040754ecb806e38c2761c07306b60292727c221184e17c4761814102b205540a882cb056209c47274ec98e52190a727c06d1c9e3af46068be184162e945e78bbb0096030c05980eb17c23b1e3218ec58e5218d2761c2211d8317c474446818c3a1a0275fc00506153af6033806917713aee5dc814917413ae639c863e97c32e94611804b06b2021a5afcbe116be0c7c5f148838bca221429a88829c9f17940ba81d8847308e472781a09d6f17cc2f281ff040601c410e8eb582de0762353c7390d4d3ace39d86329d1717c4745412380de048a758c5f105620ae410b82ca9d5f16742c8805300aa0a3c74a4ead811a092a742c1511d093aae075805b0c7e1ce4314463d8e7618f2754c74d0e3d3a862f280711d413a9e30e86609d4b1d3c381c7410e053a8e33080870c3a18e2093c5e7024d3a8610e81d49d3f01bc093c0cd024d3a7611c8e9b810e19f439c86309d3300ec03c4e978bce17941aa8351187e395c6224e958132026c15c4e93811a023c15c4e9182da06b2747c055044205b40d74e8d8ea61c662ae86218c421c62745c08f01763a2616582b49c0b16b43018e050b9d3a1e01c8e249d0b179c703c06f024d0ace2d68e0685630acc04f82b08d13028415a46258c4a1a220bcc3fd0bbd05de0bb81790b49188e31187349d071a6415f4e8181f20a3a73fc5ad0c09187e397861f0d3a0af273ec25b04d139ee2e185de9cf3170c7344e778dd6188c35082be9cc718247314e7582e200a2313c6270d3139ce2dc86049ce31a64341c74d0d0539be36387410dcd39b607282689cd717042028e698c1a177a391c7230b1d1b2639886c89ccf09a402081969ccb1b7437686928dab1d3436a4e6389be176a368c74d0da1398612482410149397e203860b0bb50df62e784670e5e1cc4374437386e602441be4e5d8b7209da72dc5ab07ce0e041cf4e598026009417e41d380e205bc10e81d29c570b847154e5780e60d8c170833a9cab182c2f14e538c16183c2754e518476393e32c87390cf93936046809108b9392e02b83170b8a0c52724c70d0c8912ee18b84bb098a1692723c097013a00a2722c5a9093a05ce2f786f30e621d0a0b8c17102e616921ecc5c507b2015c1b183169c87015c1b183149c830db40524e3f81960e6271ec5930b3e0f6a71dc60d0bc538e616e82df1c6f09942d24e3589d613942df85df0be21692719c05101760182718c05100c138be06d8189005138b610c85529c5701cc1b1833487bf0f7c2ca83d888e311c423685fc9c4701cc16d8e229c530d7422dc05705b20c5a22cc45b01421162713c35d06f5389602880bd00c1388e1ad83349c430d7418a4e1f87220e4c2d18e1b04cd38762f782bd0e7e1d0434d4e1b832a06340144e198e9a1cf270bc17503a138562d385d10932384e39686f18e821bc2708c1e71c1f17bc33b871b0e893836224841f06a61802705c32b083938262d385ad09b214ac703c5d10c0638163958e038e9a1d2a700c60b081a177a2e9c5a70b66174a6ffc38b071a00a26fec5170462158a6fdc2571bf30a7c14b4df7887a0e1420b4df59bea0fb41f78a389beb28d41fb8a56936b37d44cc83f7136937d61f683ef133937ce5308a6f07d6290a6f8c2310a2e079a2e7c5a70b9d) (q (ReplayFast.packedGroup 6 0x132c0038f2b00023c9475e814100922ffc61b8bd1041e04a4095808717262e1431981f716ee1cec5ef81db0c3219a400641679e5600047928ebd038a07240b38be917ce13c45af4b9b809203b25ccc4f1065d19fe31a87290d560b340138049063e3aac185465989960d5c61344cb800e028404f81658bca3c1a003c00102ca30445f08007182d0b5e2f284ca83bb395c621400d80023c945ff8f2b1d7a028404980490bce17940168167001a071c16684f11df1059600080a10bca027c0b285510cf9059679580011e4a3af40a0809f013201242f885f305ae2e645f085790bfe07740fe81ff02da19640d781ad098e09c430e80870c6a1ca45de81650c8d187630e8c3f069e3112323cf33186107762ab80011e4a0774323462b9e4a2ffa0eec049005a06ec02d862b0e5219fc11d81dd17fd191e000864702ae2f7c000809f013216742c8816d051a06b2323c09f0132191c5f34b998002001c61242d78002028404f80930bce17945f1800105ae19f65f08c1a8c8f16740b681af09b6399a16bc2d7183517fe61d8bfe85af00040aa8f250be20b2c158827105ae081c5fe42d79e5600047928ebd0282012404386350e52190c32380eb1775000616b815500022fc214acc170982304a000c5ff0142027c2f282950aaa12c416b81551e6a00040a080491dfa2f447738c3100ce02bc5ba871f037219f25bac5e70bca0d441aa8c2d16ab395c61545ff852a0b5c0aa85ff041219f66088f27186517fe16b815517e10a5616b8155052a0b5661b821117e10a5616b8155186e0b5c0aa8f3518622d5416b815505aa0a542ff8bf1013e2dd433e81b9036e2f6a5bac1551dcd19f61ac81410092019c04386310e7219f40aa871f013e024c2f28bff182207540ed8531047517fe16b81551e562ef214ac2d702aa3cac14a8bbc85ab2e3c1ac8b550282012403380870c621ce4314829505aa2f1c7978bc485ab0a5416b8155013e2ffc794812b17090a561ac8b550282012403380870c661cec35b866905ae055405080930bce179419c806706b2179c2f28bf11dce2d5c6168415052713c450a81c7065e0a4c14a85ff05a92d5616b8155015e2f4216bcf3500023cac0a0809f012601242f28b99173e2ebc0338f3117f60b5c5d081d9004e05bc5ce81b716aa2ecc1088b9b0e3e02c40548b7517452e6e0508099096212cc18b8baa96ab00047958b991e6a2ebc04980a10bca027c16b8ba103b22e7c0b78b9d036e2fec7988067028201242aa855109622e6c38f820916a91c7e75181a285af000479a8baf17f62e7c7988f2b1732019c0a080a1013e01242f2820d05ae2ecc2aa855109621c7c0d186610dc618e40438b9b81622d562b58ba28e3f06e45d18f2717610b5e0008b9f041a3cd45d78bfb1e623cac5cc806716aa050402485e70bca2ea45d6841509e228542ff8293052a2e6c05780870c661cec33486b7038e0cbc16ac51d05aa0b5c38f4ba99e562e6403381410142024c02485e70bca395c19d8bab059a0b6c2598ba9063e0c2c35587290c6a021c0578b9a9e6b00040ac8f3382ae2e9a793c0a1013e17947934f31813e024c2f2816302d207645d04c4789e22ffa000c001179d2e060ac8bd08e431d04390858e8c2b15d412841658c8603aa000cf2117de17c4000827105620b2c0ac80af1e560504050809900922eec611806701862e045ee802d02ca3cbc31487390c2a18fc00680ed059a0ee41e1831518392e067958f23177500067958bbb02820004057804900ce03ac31f864502561ce438686290c6e197c7978b81188d3cbe02481b7005a016a5c0cb8103ee2f72773c09f012617940b181691dcd3c867958bbd011a024c74bc12902562e4c5c2803b00f5000605781b9041200025bec12b16f9311e0a080a1013e17945ed8169041a021c0d38ecd0962155460c4c3b840e30425f2c0a1013e17941a78353187a311c265c4cb0aa92f8e1a8835906aa3a5c2aa84cb067230ea5afc0a10126012402c85e70bca2f9472b833b17c60b3416d83c316be0c22755c4b1035d191e5d880078142027c2f284c30aa9000602480010dc619840d0800700063aaa000c0490c5e191c0004ec586b23a5a0d2cec503492f165e48f2117893cb62ba824e9e57044c5c74eb5867230b25bacf2916e92fee2f385e506a20d545d68e571755221610b88848cdf1b8c3374bdb8bca2f6c5fd80711d693c860b78f208d631a5c3584f2980da17940f981d49e4f159c2a84f2580e23c3a791c12b03ee2e02790c5e500e207c40eb40eb818603aa748c0551d213c7e7828f1d837a19943994f058b4e3c1278dc5450b32164478d42c1854a08b41604f1b86ba133a78cc29f05793c5e10981d89e1f17947874f158e9e1a363a0868c9d3b088415a41f780da02dc0fb8e9c9e271cbc34e4f11830209b2787c17504360762786c21503593c2e2e88f098bde1cb43a0873e8ccb1c6c3324f078ad61542311c6230d993a4610a8e909e0b16b42e84f038e9e1b5e3a086d6971f16745c78c1a9e0308d415e4e839d9219aa345c8830d161d34741472f8e621cba77fc639010d3bf65de8127174d3bee06a82688d8f1d043634b8f84d22e3c5dd4ef9867630b2773c1d917fd189e15e86270d153afe2db84410c093a666168353186d22160a882b8824f053c093488384ae0a623aec5e5044a) (ReplayFast.packedGroup 6 0x30ca0e4c5e7069a1794774861c82cf0d34166411d8d5202a639d86b6814f091c0524007894e011417f4005800218e400280a7015e02c40548bd1179a2dec10b806d06be2ea2002c0010be2001c0b3800504423a22002c167000e3c940028ba50bce17946158e5705ae17fc74c811c82cf001c2f3863900022e9422e8059042a059c15c828308de043a0b3c227174a0014003821502323bac74c81c8800f001431c8001000e059c60e8ecf1da1072e0618b9a82cf001c2f3863900022e94230859d0b22085c74082b8800f072c29580050bce1794615800702cd072e5d28c27059a072c613832d844a000476041cb8c722e942f3800108c20b3400283b900ce17945f88c2b18222f4472b8ecf142e2ed40a18c2d174e2ffc08e832d018605a45cd86450e1a19b408d81ca859b179410c8f068393072408e416785aa047600286390bce00045d284610772019c0248c2b1d9e2e9c0618149022b021c76380ec800b18e42f38001174a11841dc845d00ce012408a811d02ce309c5f0835718220cec5e8820b0642050c04386310c6a1ce439486290d560174002830882cf0c142f386390002117423085910bca166c1118555098611bc1ee86471865047608a8305174a18e403380490b3216440b38c2709b20d5c32b8ba30d561ca431a8087028604745e68bc7096606e44504167974a0c140b382cd069e179c2f28b9d012a089475a4b9d860a2e720b3c5990b2217941028166859b0c1431c85e700022e9422e85990b2217941668321067608940b3433b88de30ba166c115060a18e42f38001174a11841dc806700922ebc04386310c6a1ce439486290d560c24166800505a60cec02f8c1503722fd25d7c143173a08945e84b9d8b3216442f28166822b0c142f3863900022e9422e846100ce01242c8859b022a3bac10a8b9d184e18745d8820f178a021c5d98baf18592f1608981431dca2f445ddc28305712ece169821500aa0ee400080490c6a1ca4355830f096206bc00f80bf173d2ec679285e708ba11842c8859b17fe2ebe23782b905060f725cec21502c904561828ba5172e309c1ab806700022ebc02486390cae1aac3948635022a021a32bc357060a179c0008461077211740248657059a0b4c19d8e9b173a0c3219dc5e70bca01cc19d4baf840a083c10882d517d601c405f8ba99d5e029232bc3570bce000423083b908ba0124184830f064212cc32b48ff91f614d447f4ba586be18e25d1c20b04222fb25cfc055042a02925cbc5990b2217945cb42d784460b5a14ac04909621c7c0dc8294973b0c842378c40972f08642a885550ace135219cc07306ca0ce232bc46f17ed061e03886310e72195c2f281d503b2076c0b1816f17ae00b40dd8186972b0d7c2304a17843e0062330c2131e5118e650b8c228343019c00080490bca01c4787821d17f2076415c821102c605bc1388be7036e068433086e30c722d7c0434b938122094250bca1700e6179c2f28b8786b60ce233fc0730bce17941ad80bf0cfe0cea5c0c493032d2dde1b38eea96bf050c5ea4a17882a307a31dcb8702562f4a00cc5e500e2076400c85f30bca01c40ea81d9014a05bc31d467f8036029232ccee91859191e1b085990b221794112875d0572155414184d48c7702e410144cb80e2179410f81d9004e179c1b3833a83bb0d842cc85910bca01c4787821f02cf15442aa856509a904662f2855105ae15ac6094001800200360578bce800300045c740079cae3a62000c16700023c9400384cb184e083c5fe400789960004003800d03ba18ec0aa8c271e5600047928ebd0282012404386330e761adc08c85e70bca191c32c8e570cfe00240618b99175919fe32c86470bca179c72b8f2b00023c9475e81410092021c31a87290c8618cc39d86b702322e945cd83b90cfe2e6460f467f8142026416683148cb3003460e464780023c945fe463b811a024c74b8bd08c3318ec04341c98c56083c61582d7186d071677b83531811046608c81679702056479041199e5600047928ebd000e00340ee8141009207142658c27041e021c319873b0cd2179c2f2811b0232072461e411982363cac0008f251d7a001c00681dd028201240e286190996309c10780870c6a1ca432186ab0c661cec33485e70bca105408c8e5717a62eb4094812b172a2e1c0fb8b7703b6059a08cc11902822eac2238b9a8c3300340aa861883bb028404f85e70bca05947628c3d17ca07720e4cbd51cae04a40958c43172e2e342788b7703b6072230cc5e70bca30ac6188e57082a30b20e2cef7082a301a006cb8f0bce18642f2800d142a132c18280070b32164461385350a5e284c50b8575099d003632386590996046400681590cfe0712356cbff041e30da33fc0011e4a050405080930092179c2f28c27041e2e8460383c3082a2e6c602864506761c3416682db0d5a0c2418f8c008c8f19642658f2b00023c9475e8141009203a40aa864717fe30dc10780870c661cec35b867f1c9e30b233fcf2b00023c9475e8659028201242658c3717fe083c04380a1013e026404985e70bca0cec33f82db1851186608d8117001a0564265800d184e055418280011e4a179c2c885e50b360f840e2820f1742301c1e1853915fd07160068155000219647958f251d7a050402480870c6a1ca43218ba517360f0c611400d8cb2))) (q (q (ReplayFast.packedGroup 6 0x3a5410b82b9000a024c0b180150cc201840b340058342001460d811900663a547498060800b00145c78c1b042e068415c815902aa17d42f385910be217942cd816501062dcc0e2810507b611dc0d240838106306a002cbfd09e2001461341c597aa04ac5c640838572056404141a1823216442ce828f0b3a061e07f826882cb00045ae8165171d059e0008b5b16ba05960958b5882c7179478b411980022d9a078c0c7005103ae0b68196815300045b740878c6e021a042c0bf06be0292041c415184500661478884800300045c7400d8d4e18a2002c361059900060068005000202a400c834d010a020c0788c2717c203ac1ab8bf3047207140dc818681e302a419680838032020c2f385e501e1020e00c834d01060b5c5bb8c2b069e30b2041c11902ca00640418085069a000402485e702ce2dd45f88c31185606e423083d307722e9c0618b9b0c7e191439c870d0c52197c02d8ed5005e12c40b1416780320d342f385e5069e19620b2c0190bce179430e80f1984e0d4c0b381c881d73b3460c401981520014159801903ae309c5f080f101d605940c3c04900b2179c2cc85910bca22744738535038613c429788e51ca2395c26c40eb815200640eb8be101e2309c159800500ce044c00080490bce16642c885e501d608e45f581b911ce14d429788e509b20c1477b861b1d76021c76e8e1881d7006405481d717c203c4613806700920d7c075808702960682075c0010032028c15c8271056a0aec15980a903ae2f840788bfd030e01240dc80ea83af00643ae8c2483970d842a84019856602a400280670092179c2f2853900323c942ff80870c661cec33486b703ae07740e58c271856395c616864709e22e6400581c703b6077c5c280b900f9072e0ee81d70a72019c02480a900323c942ff80870c661cec35b80050bce179461381cb185a0a560398b8683bb18ac00c41d78032179411183610aaa130c61940198a720acc00280670092179c2f281dd05aa021c31986350e761ca435b865d052a00646158bf1184e395c0dc8c2d1daa2e6425882d102c738a46144019852a14e4033804903ba0b5404386370e1a1b8431887390c520acc0548005000230ac19d8bf117fe015c00c81b9011e058c7148c29005e017c191831b185e0dd41dc83c908c6113c618416380e21794258871f02c6075c0ed8e190aae0dda14ac53900ce01240ee82d5010e18d4394865d05660a545f88c27037212cc76a42958b2207742cc830509b20b5429c82b3000a019c02485e70bca2fc45ff8c27037201c42598b2b0e3e058c29781d703b638620c3c0a3030d077629c80a900ce17940ee83610c3a30ec5f88169052a14da30ec3610152000450b8bfe8a73050c5e841dd83ba02a461d82b300ce01240438bf10c6a1ca432e8361009217940dc8ed5096214de2a585651865077618281dd17fd0ace0548c0c8473087400c41679cae30b20b2c1b917dd04660548c1081e32e8c61340eb8146025c2f281d903aa058c0ed82388153001400085e70bca089c0b38055042a02a41a680eb0232309c05f80a50a6e20e2075c34d042a0c1433f82cd0c3902a60b3821500022f140b382151e4a015411380050002179c2f280a905660ae4138828301d6046461380f1017e19fc052806d107213c431d40f180022f2405f80a500da2df2075c067009203c40b2820f010e18d4394864306ba03aa159c0a902ce085402a8227000a000419d8119184e02fc33f82b301490cee1ae8c2a82cb0d841ae8c3e81e30d7460140a982ce085400280670002179c1828165057209c41418539059a309c05480c30676308c2308bb10772083c078453982ca059c000821505720a0c138800506c2309c054833b06be308a19dc3050b22166c21d83e1067502a60b281670002085415c82831e4a00140338049174219fc1078bad010e072c05486328677019c2f385e501860f0c57f853901e105960b382151e4a00140338001009218e40b2833a8c73059c10a8f25000a019c000804906c20cee35680870c661cec35b8bff184e19fc0e58c2c8567191c61640eb81d62eaa0e5c2d31731069658e844115fd059e000859d0b22072c10b82b9051e06940b38217184e3b141a9867f0c3a3b3c62141a58396085c0008eaf000a179c2f281a5056602fc33f82cd014a2fd46138071107213c45f542b3839600140d282cd184e085c0008eaf0bce17941598c1d1cae02fc60f80a500e220e42788bfc856706940e5821700023abc00285e70b3216441828b97184e13642598835017e0292149c5a7056506960d2835f052506960d2835d183906860d08c06834b0d846138bef0002072c10b82b904e2019c0248211096606940db8bcf1e462f720d2c1a5010d0a4e0a58b5e8397001400085e70bca02fc0e5834d059a3a6431c8b54839702fc0028067000201242f3829318622f441af8143059a118416a86390772021c61586351d9e1ca45d3864303950a4e05f8b5717e2001403380010092179c2f2814b06760b3416a8c27010e18cc39d86690d6e18e461580571cae30b432380a504262ffc0b482928c8f179c2f28071188e20e231ccc2717e2179c2cc85910bca0c1425984d9106220d45958a13014a14bc1098b2d17fe08fc0e1896286772fc400285e70b3216442f2835d06c230ac26c8c2709662cac2978b2d0aea) (ReplayFast.packedGroup 6 0x214c28c8ba2976717942fe4ba38cee285a5cec6c70de2125c2c4839e97330bd41a4441f888e107a27bc50b09ed2d5e1c483b48f773c1439687030f762d5603580690a1214942908ba310c51eee782872d0dae2ecc4228b570cee1cbc3dd85a700d601945ce853706920bb45aa8b98976b06441364b5580ce01ac2cd85e7076a2d525d9cf050e5a1b5c33b87bb176620545da82ef0ff52ed6782872d0cee01ac03283449767019c035806516fa2e144198435076a0bb41a24bb18cee1b9a5d7c0f90b920f825d6c5c905192ea603580690a1214942908ba910c52e961c383b2973b143c28a885f10c617945ce4ba18a72191c27c4b7b8b3e12ac254804505ba0bf25b6c387076120e612d826a8f7703540338065107217b43dd813c96d3172407c828c8f77192c77788390bda019c03487bb106601ac36a8b6d083920e65bd80d50b4e019c032861b0ca204f23ddc5a717421eec5d288631072149c3238791055214e23ddcba116d2211421985e70f762e662fe8613054e1f6a3ddc5a70b1e3bbc5cc87ba974b2e842d685a7174a3c2a5d5c72f0ba12e965d0806b00d22e945d4c85f0a5e13dc3818ba78e2a156a5d2c52305521e425d1c85f09ef14bc27b4ba18a122da442284330bce14544318b9d8c1e17f25cdc48306352e66033806905352dae30982c696d30354072881507e601ac0328b690e5a1a3433b86c7074216345b585ed068d2dae033806916d52da60728b6910292e5e31c86b896eb2dd4419837f071e0e844118b8d8d8e11045c3c6e708cd2e1621f841a96fb019c035837f071210744194b7b85461eea5bbc6590e6a173a5bac06700d61d741c186d916e71b241d04b718b5a173c5b7c72b1c0618125b6c58d16d70a743dd4b6987e617525b3c21d05692d9639685ce8dd31b9c37486c70e5e0e842c285ce96c714541a34b61890e12140144b5f87120f22053c23f014d2d7678982be9073142441c4b5b846207aa5acc5090bf92d5e033806b086610dc5aac8330eba2052595c48309552c7678485ce95ff190c36d4a1780d601941a34a1380d601a441a496383da22860c2876e913b019c03282a702be04ea442c35f06e2029241cc06b00d2149428f885310be20d623e84f89063184c2fe475d870610723a6c03f00f5017e185800d00bd1d26244831a8e8f00bc18f830b001a01722a7c2190ad60d842a7474588aa0e3c1e44743829e0334090474181a2048239fc0bb0e7b00e4718473b871e10cc22883c88e73065c12e82688ddb14843764731849e028c1bb472982b2117a093c491024d1c9e17282e30b491c9616f82fc8e470d7418b42af811a0aba38fc25b04cd1c6e1278611058d185605f86148e23014c0aa80a48e1f39c415e470d890612a22bbc5770ade17f2383c0a306e91c0601d807a8dff07e421685a104d1021610b815901091bce0ac86f28dfb122421646fb818a03f20b1c15500a6058a37ac2df06011b061b686c08de7089472046ed890610b2375c48909a91b961ae83748ae315c42b685fc8dc7023c04682b48dc302e403d46dd9dde163a369c2d905f91b3601382fe8d8308942a944bb87a212ea22dc36b08b51afe28985fe8d77089415a46b782e6126a35ac5ef0d5b19b415f42df85be0b742d245e38c12178a148c61b0cbe119a144c2890b2e0a42355c04d0e3d12ee02b84ba8c2f013c30b43d987b20f6a354c0e11c5d1a960278ef48d4737d46f9465b841a196a02fc04900bd016e024805a80bb012402e449b8b52126a0e3c069038d0c2e027830a8613013c184430f809e0c3a186c04f0619069e02681a6834701340d140ed809603b2077c04b01dd0e962d583a4874716ac1d143a18b560e82197c06b065d17462d385d08bab169c2ea439f8b560e7a34bc2a51be112762d4849c892f16a424b44998b52126234ac7310e451a1e39886fc8cff1cc434346638e62198a33dc7310de517fe3a085fe8cef1d0435d46758e8219d2326c7410c9919b635286a28cd31a9434a46678d4a19ea330c6a50ccd194e35286528cbf1bb4375465d8dda1b7232cc6ed0d99195e37686c08ca31bb432846478e361c1a322c71b0dfd190e38d86be8c7f1c6c35a463b8e361bd231cc74d0e0118de3a686fa8c6b1a5c38846338d2e1b92318c6e30e1d18ae38686e08c3b1c3436945ef8e9217ba30dc7470bdd17fe39f85ee8b1f1cf42f745398e8a17ba29bc7430bdd141e393858e8a0b1c942c7450380aa3c320bcc5c102f1140602b8e2089ff02f4713433580e60cd203fc06d00fd06b602a81ac866f01cc19b44318bca14020d8c055036106be02a81ae836701540d941d980e207620e8c07103a1075603881d4885f01c470b442b8bce10aa216c5e50a0910a62f3842c87a7179c21743c98bce10a218bc057062d03f602980fc80f701b403d407980da01e203ec06d00f90cee2f28502865b1794283431b8bca13fa090c06f0241049603781248633179c218431580ae0c6216bc05706350b5602b831485a316fc73142cd85c2390a159c0371c6508e605e8eca83bb00045b841d780022db20e4c00116d507160008b68834b00045b241a180022d8a0b3c00116c105960008b5882c708947424127891e00a205ac71b0ced020e2e085da806700cc05a8e3080c3148c0ff40198bf20b12002cc1b0b3a164400281270031001660d81a11d26)) (q (ReplayFast.packedGroup 6 0x6ba60ec2151829306601f8078919b233417888b682f705ec0be85a4982f01a41038efe982b05b40d7432f88be02341bc411d869e0b4c187811d065d304e05f8378982303841374c098b6a180a603c36b05ad301610981f1180705bc0e84c018a26284a3a5c74b0e552ffe23e8e1497fb384c2e8449b88fa126a5fdc0450de92fe62ae8bf78c421cca5fac6c90e0909f6781841884eb09d42c3827c97e718d43384be1842e092a5edc217056d2f5e32f861a97ab01c410e80a497a308840d64115809604525e6c04500512ece24584fd8b8e1692129c36309f90936129808f04992dbe5b785d29753085c15c4b999c0618025c4c40d1ca9258e21b896296fb3a343014b75833e35625aac2a713b5284e23d849890cb380c75f485f8702217a431c65f0ea9217e1f28ebf07421b243a848538c1a17f2422c4370bf920ce21b83ae9047170c40ac4e10ff718242ee47bb871e10aa3c8c0c702411b0e297860280c71b0c031865f0f7621941f187fb108a10143c847fb8f76103443246c38eaa1b0c03147db8b2e09a2361c7bb10ca1b0c3dd8865080a3afc411479190461dbe22084668eb3182c5d946d98a322e62361c40d10890d161c483ae86070a7c14d41f58a3e17f2031c7bb10ca01ac03487fb03ea035418180630bee17c43058609108a218c1a2881507e22dd436186e70d8e1c0c1d083a509ee0e04179885f1046214c24185c11c6e12b2361c7bb10ca018c3058845068a20543fd83f10c1a1f6c339c15f08d513f61708316868b1fec3dd886500c6182c42285f906060ebc1c4838716fa20cc41186d7087e0fac5c3406383ea03543fd806700d601940318845068a2f5c40a843510662e1436d86df0c86194c1a385ed02790d1618187bb10ca0d143c884fd102a0ebc2ca859b0bb617f4294852709c913f603183450f221fec36c88330bce17f42938372868b0aa418184fd102a0ebc1a2859b10a62ea42fe44fd8552018c42281f501aa1fec2d586d909fa20cc36185390bce0bcc32385fd16aa214a031c7fb0eb2018c5c4876f0f2219cc15287db12c711dc1658085058d1dbe3fd8b8906061dbc42985290bfa258c2cd83af10291dbe3fd8b8900d601943b785fd0a12148c42f82f117c119ce3fd8b8906061eec432867310a616a428d8345102a0bcc5f18bd4868b0ebc5be86db016a0d123b7c3030ff6166c50983af05e62052339c7fb17121eec432806b00ca01a45e685db09c2218c3b78517045e07ac339863916aa2f6a5e6c7fb17120c0c2ca85910a3a17f41d78b55102a191c5e4c5ab0a712e2621b8bd71029284e2f2885f0a1a11f450984970cf61c124b1cbd70f76219430586d91066179c2fe46d980ce01ac36c875c89fb2f5c3dd88650a12144428b84fc914318242fe46c38b560fc435ecbe307490d1628d806500d2258a181c1f5068a1af41d682ed00d601941a486b90d8618e4329830305ee214c509885f0bca2e243c88523114217f25c4c0d500ce01945e4430385da019403581f5068a1af41a486c30ca61ae431c83ad00860bfc1818b8897930aa409e4b898f7621940358069114217f42f2859110be176c27b8bc891431eec432860b0c1a211444e87da8d7b0eb43dd88650a12145428784fd90c6217c3048bb2868b07d402182ed01aa1fec0358065102a0bf416d834500ce01ac35e86b90d921b5472d83a50eba208c1f888330e762112181c06b00ca14245aa8b97069107d65e681f509fa2ea417dc2fb002e0c0a27ec1f50ff62f3440a8bd1108a0fc45eb87bb10ca019427e8be91712228227ec7fb179a20545e8884507e22f5c3dd886500d6310445041f58ff62f3440a82ef0ff62f3440a8bd1108a13f41f88bd70f7621940328069187233446bf81f5114317f434bc60906e513f63fd8bcd102a2f4442283f117ae16ac3dd886500d601a43c8869710a60bcc28d88a1187237646bf84fd0bfa183430487db10c62fc6152823117db14e45f5c6210ac513f6035806509fa217c5f0c345172e284a450cbed0d2e214c3fd8bcd102a2f44422879107e222840328cb1007e0c0a34bc7fb179a20545e888450f220fc45eb8ba917c21a5c5f88beb17da12a25f8c7bb10ca019403484e110c61dbc28b822f0ac607a433a87148d2f1eec432806b00d211e42cc84830bfa217c30686090a2213e43ed88630e16199c34b4bed808a1fec5e6881517a221141f8806b00ca0bf416d807f19a92fae03580651962353c2578be9807e2f9e16d82fc97c306041374b2b89c22caa5e8c7fb179a20545eb87bb10ca019c035860b17a21d7441985e717c217f25f2c5a109592f8e32c861a97c31fec5e6881517ae01ac0338bd10eba20cc3dd88650c16019428482ef06921af43648e5b10462f7e228847697bb182c2fe4bd18f7621943058bcd102a1b6636d864717ae1eec43286d905da0bcc4298b5517a21b6c323806b00d22f6e27b8bb310bd1b6636c86c90f762f544324bd78bf21eec432806b00ca0bbc1a286bd0d922f5672d882317a717042ef4bd190c6138425485930bb52f363dd886500ce01ac0328bc710662f342fd8437108a2e1436d8643068e0d1428785190a2a0bb442f885310c6120c27084a8979b2f1c41983b1070e2df4411865d0b6e111c3aa8604979313844314bc7886a0e241d847bb8f762f163968f049747143450947bb8f76) (ReplayFast.packedGroup 6 0x214400d800100ae01540298051008e003c63e8c6b18b231ec1aa8c83029a0f0c16786170aea36ac63984b3061e1ac405686e1189d02b60328209015a186202fc05f10a2014462f405f82ce214400d87690002015c0288147023231f463d835519060b3c2398c6f00be326c627405f813a022c028804700ca02ac30c805f06ed31be028805718fa014c62c83c306aa027404d86b1061e12c42598c6f1909326e23a809d0116326c1bb4c6f8aca154a0b3c8510ed201540288c6f08e611d4028805502ce33d42fe48518ed233cc428847508e633a2679c01b013a022c02b8cf31e6133ae24084a899cf1884336855d0bda0af264fc1c31bf5316e2988c088037006c00782fd0ed20eac74a4769813a022c00d800f0ed2316c64f82fd086e0dd264fc05700a2325e64b8c7d0646368a64bc321063a31ea62dc76900ae01446758c7f1b5e316c18f8da4990316c42e7476990a2000421d8c810c1e11da0ebcdd70646379a0e2c31f06423772000c76910a207140eb8c9f063e0c840008c5b08da376a000c1d7193e21440e280008d5705a43554001992e0c8418f8001013a022c2fe8db119ce377264fc1c500ae327c67c8de6993f075c19188510ed2071464f846d192e000402b8cf91bae17f46d8c09d01163c9c1bb4cf983ae21443b481c5193e11b464080010ae133de0e08dfa99d300042fe4c9f8002027404580571bca0c8c6ea8de918b6339a64bc60f1903027404583768e971d2c78241d790a21da40e281d7193e022c04e8377192e3204045809d06ee3c9c2384c9799d2015c0288c91992e0c746484ce988da32042b84c9f811602741bb8c8108da01442b88c9c9937003c03f8c8f8a4e17f2640c09d0132015c029859b0b22179c1ee846083af015c0288c9b192a0c7464781d718b7006c00783ad05f9075e0288c9f03ae02740458ce6838b21440288c5b08de3202002c0050389316e4288ce918b533d604e808b19e715b41bb4ce9863e015c2378db098b7214423784730812000404e808b18b6377c673c57106ed315e26c8c538a5638125ccc5cf17321caa3b4c05100ae314c67a80531e7a3cec6298cf300a2015c62b805519ce0274045837b0aea1da46744cf380ae33da629cc5310a11da60dc876898a7314c18f83211e7e33e4679801b001e102417e4f3f80a2014c79ec46f0211314e0288c529e77118c4284f3988fa143424c4f37890212aa79ac59f0b260f7263bcc7718dd3cce27584e9090212b226bc47b092d134e26b859309a53cc66d4831f1b653cbe2d686009e4f006c007852505fd316e00d800f05f9312e21a85fc98933124625812d18b531260998129189139be28f833680bf08441048c850ace31ca005ce6f0749000e005800300bd3c2e12282ca9d2b014402981069b4f170c74d4d9d8a5217f26aac381073d34ee0298051021d340e2e18f0a8e8f0b3c3a348139a7606ec6aa43bf902601446ce8c8110263674029805707be36ec6d88d0306420efc3f54d9d813a026402b805308be11742e0838f07b9214604e808b06e9204e202809d0132015422f8d631b3a204c04c809d08be015c30b8db10966370a409cd9d013a0264205840508be0274045801b001e0dec26f84e10ff2204c428830105e6369a6cecf2701320274202845f01363a5415b8d9c9d2b3c9c74a8f298c1a0b1a793c09b0132015402982890b863a6c15a4f239ce63c8615e8f178cda1d5a63bc1b518ed3c3e0dc81b71a7d3c36294819117ca099a785c05500a6096c1474f0989021352731cecd170d185e04e808b1cc5068e30b81a29e0f0b3c18e83089e070dac18b4bbb84422eea77ec091011e155277cc2db06693bde0bb81ac9deb012c0a68efe9dd70ba42d24ee78c8e1b6a772c05300a2042276ec5c90b493b3e28c8ece9dab0bcc768c47d092d3b3e17884969d9b144c1f882f317393b1e1548ec697cf12ac254804517cd073624181cd08613b1e28e80771d8b14e4321834a9d83097c06f826c9d7b10fc20b4ebb8a360a940c2822d03dd3ad62048bc69b6b00fc03f46fd80e601c437e4dab9b56321418f8db49d5f31ac6ad831f1ab93aae29a84b68e2f19ec38b4ea38b7e3a6e30685dc9d33183420585de9d2f0bb41d94b1d8b4e0fdc58e4e89895616841334e6781aa0e82731c56506f539465eb84689c9f10045e94e438e5a1742720ce030c0538de2c4826f01aa0e8a283c5071c6719641cf4e2f8a4a17f2713c52b0c05337629f857899b317fc650c72d0ba91e5e66e8cd9025632823c7c07300e21464287878f0dda1e5a658c06d00e214a46584e21886e0fec5b64c3b812e024c039806f1876117c2144e178b4e3c2a6f9c47d093137c619584169bb30e0c1d04d7f8cfe353e07482789a0f13842ed4cdf8a7218842ad47198e3214e266dc5390c76125a66ac1ff19a302540448250996306441004caf9dc2180a651c5a104d930a62fc82c6984f309c6144c458b663112613cc2719be04b46574c478d1a1a12614cc291a0d311613c85cf1887189439b4c4185660b2a611c093012a0ae46114c3f82361b7414c4c3d887e106261dc07300de30e61c783d2986f188c1d04c338d2a1d42618c6210a712dce5b98536985f2f8c1cf4c2d8b4e2c72615c7370ba130a666d81331955309e094812b1945308e0368c23198604ac6904c2380de343a60fc21b02ea)))) (q (q (q (ReplayFast.packedGroup 6 0x3fb26f9c50d1be5409e33a869aa04b0e442458fb8a0470e445d94f9b8a3614344bd4e138b523e6a6f9c5cf1c2637ca57fcaff0685390672087129f5314bc7d4462b810e18ac22750218a1a08d463e8df2a03f16dc1c2844704fa181280ec22d1195398e1f88e629f4718242e18fa2a03701040755019846a157227ac47d09e905ce0b98ed08df307b433386f89bfb08c46fe9005a00a0af280bc7170ac5405623f85bb0a5a067c25b50138eba404677384f2a01f009c1cc500d8746376c768500b87fa0b427cdcf9b0a6d25c628789709eff16a47bf50099bb61272803c2231ded4016310869ea00702841ba50018722386a1bcc0a106f13ffe118822f11553ff611a8922915f08c411788ae9ff708bc2ae4ff985da3cca7fbc3910b493fd636a84189fe706541364b8d87e22e3472d487d846a21f27f8c52f1ed93fbe118855c9fdb08b47914feb8bee0b2a19bc365066d3fa61778e5a9fcf088c0d64fe58a4a3e227f1c2ef18bd3f861c18e0a9fbf14bc2ad4fdd802a009c17e44fd890213f261ec383187925b6287851d12d933e667c850b0a22254a7edc22f17d9203e2dc880e9fb327241f889a6960f2c1c5244e4f845a0af2583c3f714652b364d583f513392a0e5668e4f15063f62566cacd1fb62c1a566cacd15d20fbc5434fdb87d20fd454a4b07956a0f9c5834fd995ae0fac5484fd785b60cda4bcc50f12f13f267e485110a1625f27eac50f0a3a25ea7e9c4dd0bc13f4629288a09e433c843014bf997f23c121b5c4d509a20dac16a481388820fb44094fcf8b6e180a7e6c52f09e6160c3014fcb80ee0d1a174c2e909513f265a9851712f525e628a851d12f13f1e29585789f8b08b478f4fc38b8e12342d24fc1888e10fc5834fbf8b3e16540d484d89f7b384c2e74fbb8a4a120426d84a89f7317142d24fad8a1a3eb27dbc2bf1e2e39ca382c7050d0e12da7dac22d1c393a9629a8f9d1d4a302230fc61f0ba12ff62868bfd1da13ece28d85fe9c670bcc5e086f79c661bda7d8c2f517393ebe0c28e149f5b14444964fab8cf6284a25ac47f0a6a12d27d4cf211ed93e9e32f876e9f4b171c1474083880a020a683c5c10c12341a617c5ab185d3e8e26f85dc9f4316bc2e84f9f807a01fa775c2e71dd53e7623f853509e53e6e33d83c492e3146428e89709f33383c0f64f9780ee186c7cac65706913e4e17e84ac9f2300043d14f8f807a01ea7c6c15f0d693e2e11381fc99432e746504f898902136c2554f8786b60cda7c2c2f51aa93e0e2e284ce9ca31104728436385c20d8c19b46ad8d5a1d5a7c0c0010fdd3dfe23e850d1efb05cc24c4f7b82362cc27bcc5bf09b13dde2db84471dc53dd605082b681e301cc1d783b105b603c2402c00110091f1e00087c69ee7084c0ec4f718a2633627b7c391005120d628688349edb16e43014f6b8b8a0f5a7b4c47f0b5e1c847214f679cca1d726edc6590ded2e865d0857d0afe13e4773841c9743163c5d086d51bb53d960be816f09553d8e0b387509ec30fcc1fa8ab29ebf167c2c983d69ebb14c47024e9f829e3a7a7aac4dd09023d5209fc15f027d33ae26e8cea9eb72f8c1d14f598b6a14c43004c01980215740da84b69eaf02fc1284f558b7e133a7a9ca7d0a6229e27a8c52f0a6a2b02541c3ed07ee2a0a75ec3831d793d3e1c985a49e9b2d0421f8b309e971bec0874bff8a1a2ffa25ac307096913ee23f853509f53d261798e5a99d333a45624f47813600a27a2c3f107ca2a6a7a1c15f1e832d742e94bc58bfe2f1279fc15f17ad3cf628985ee9e770fc41f98abc9e6316b470b4f2d87e20fcc5634f27846a2fb23f3c0010fcd35062d48d409e4b0fac5694ed582ea086c0ec4e5782be2a02727c3f107e60f9454f4de98b6a067c4074de58a5e0a4a6ebcf150c053506286847d17412f0e5a9851316952dbe2dc8b6e878b14346a041d78b620f120e2c1c503ad2f062868ed4977f02fc796441f870a107a50bc515142d1a9610786a48ed3054c3b446179c42185a5ddc6111e15073629181cc8937143424d4bb982aa2eea5dbc40517a52cae2928b2a8997019c2f285e700d62f0472b8bbf00d22ee47928bb709962f0c2cc85911bad2e6e2908b9a9bbf182c727478f8a3a1e3a370c03b0dc110be10d842e800712cc0014ddb8b1210726ebc4b309b2018a6eac16d0359370e0c2851b142536e610a81b29b6f05b40d84db18a26125a6d5c4830a4212aa6bdc5a3051d1bee37d8110834702e403e40038006068a5aac2a316a935e66dc8dc509e235ea6a0c2f509352d2628a850f0a322d2267cc9510a2e2bd21e2c3e907020f1267ac437076133ce2e485c7062933a6298852f157d326e2e38481099d321617a8af298fb1c5c2ae4c7b82de065a637c38908552e660a98790903f123401448138b5a2e62007c8130372003a2a6c60f191d152e2a580a30a99203e29886030ea219fc34382770b1612da405c519092d1906320880f07da202a320c3f307d2207a31ec5191c29036607686410c7a036262fc383073d316630f85d497af2f5c23548518a7e134a3b4c4271c0d04560a280b30229185e029805707be027404c8bc708b911d621d874a861f0afc104c69d02cf1cbc78240ad9b8636dc2788d7880bf11d423985fc808f05341e180ec8003000400dc0d51d29003e0db8d408003027402f808b06f6) (ReplayFast.packedGroup 6 0x1bac2a94cad8a02005c7184ca9995a04a46544d05825a34125fbcbf70ac500b60169140a29308942a85147818603b20bdc17b03a145161b28ef8a287173427551418376016a89dc0e5227544fe046913d81420dda89dce87081204427ebc35b1fad44e62938077128d44d60099134a26f0a0c1615135804a0bfa10dc48109ba12aa0bac175043606b2899c0eb2263096c020826899cf14c462d82350ea6339c3ab4b9384322e4c71651118a42444213dc04b009a09ea897c52703f944b611181b2a25703e408750f18c1643c2894d07d0052036c13450cd84b6433484f4c3398661812893c3650669449615382bea247168c2cb83da8e2f0bc42ad87171015448624484d08a830d6c2a0831aa23f19143a9511d87260f7288dc2a30bfd2f162d382a3178913d623e863b0c8e13d424c42c9848a18441644cd98b4e0a9c66c5119808a42d220cce65083143e61f490f90ba9445e284850f06363c1e28c8b4a85a70d5478341d5869e0b4c184417d83aa07440be831aa22b11bc839511381720d6c03d801706694446241843098df10d463746b38d8e1aca753cea7034d443e78b909aa21b36842598d96a2170ca418d510980021faa883c47b0c794416000910388821faa880c68d052d2fde5fb85d0a1ff0e0461bcc370b9d43f612b827689eb13d40c081c103f943ee2938611048a15e287cc72d21ef1b1c6aa50518902015c02a9050980314c462d868788f6144c3a787510ea61bc4343862118012fe6117851717f1212e2d785d10e56206e7018c5a8c830ee4320881b07ca212a87ac17b03b143c62e090f0a18f147c86344f58a1a13d2768c50d1da1068621981a0a1a714a48694345886a0d12855c5c31c01258e30989628dff07c437f4145828a42aa7d9c5a91f65218e23388630c0943ce2d485fea1e310042ed50ef81ca43aa876c04305f943ae2048cf496bb2d742e850e982be11a2873c50f0a2a2d4a872c203040208f40ec50e3887e39ca870c09f0142154286fc431085e1362841c1c519393e0e07d828e8a8b41d48414313862615147c150dd890a0bdc25450db895e12ac24282fca1b328f429a8a3e9e8f02547a350d787060e8a86ac43b08ed42c6292848321613f660ac82b4959b2b347ec50d3890e062c255506d9f8241b459050d19ab206dc63c50af890e42ba7fbc5c91fed08fe1008203047e0762867c441052143360b68e80a197096c5d947ef8fce00041f987eea087070c0f341a5a0860fa41fa8a34834311443dd4165834a06840b250c985ee0e2c1da50c78a7e10c2862c5870c093d3e2e28f4ea1870ac46cd4b878bfe10ec5c350af8a4a42ba860c51d17ad3e4e29284ad00863e4a85ac073216942c62558be702dd3e4e29290b11f2542fe1af845e8497022404a824aa083134c82082cc9dbb0e3c76e475b81461d6a109c213043210c27c4c4830a4a3e2429f8c05086142f65f38b9aa177084c0e850038b5a180a77ec08d2005330e77e907683c7360c66181e31a8942e602284a899bb149426d8cdc9d5b027c7564be18dc62f82750c2a51e411d6e048824a83433a843ad81df03411c1e0478706a16f05447034b0196020cac58b50b585b600a2859c52b0525421684289f307ea27fa842c3f3210942c616d84aca15f00540138f92a15b232c0cf8ae2a157030407650a9848a080a853c21d03b1423e17383349d4b143c7524acd959a0fdc8475001a002425a844c2a5211140068419000a14b0a9472750a385de0d2a850c157021140ce046903288271a34390841305310e661cc80cb04d1427e07c8e81175a427611081ae86d30da418b509b853e0afa0b7c4830a4a2e6c216816f2101426614f8882a12f096c76e50958542220a849c333173542462598746a11f265c4ce83f3134d41de83b8578a11b171c83a85a4a117288c2208a0ca0af14740f74f0f85b241f2631d05718c63c3c69c5089845a0792843c22d037942161fb89eca10717247a75081885a150c0e8507f87e624da83ec25d04be00a283dc5a719b141d61309074a0f3251c4b783f112a941a60ab810e9ed3169c7b45057a0d2415a83bc36106e941d61318028a0e70d7c1ba507180021d8a837c223035d41b62208b009e2b0a7c3028f15053541ae760826d04ba00a282cce7320b21812834c1bb036a31aa833c29f1e814196220874aa0c7320c6c681b91ac941860c88b2aa0bf10ec797505d8322080a740c5c91d01416e5d7840e9fb33f644d84b07960e290c52983f114dd2c1e58383f507e628e282cc5b513a1415e6a98f0f18e54156534843f14dd414e33f87508193032406585a4a06f16b481b505189ba16fc26a504f84ae39760cf8e5ca09b23cc0cf8b3ca09708d43b150498a2a2fb27b1c5151c2d3cbe7b18f2ea08f411c1fa83e91271411e4a483ef126d411682283f507d22a6a822ca8d07de2b4a821ca3307de2912565cacb07ea0fa45494acb95960fbc54250418b8a134281fc47d1d9d0abe04782aea07b0b6418a503b8b8e134252ac383070229525d3c6f1174d40e6057834f0e8d3fd67fa858e9ccf1b1c73350378b6e16e44dd50359e2e180a13ec5b7088e0e1413e8600a067024423050319dc2316a7dac2a51f693b9e7738e0a9cc3184473082caa05f17142d2881f8916207a816cfc3005140ae0138196a053163420c4faf88fa14347d74fed854a)) (q (ReplayFast.packedGroup 6 0x17a42bf857d1286253c19b84f312750cde4a1894f0b5624dc21a8337022639a41948b5f122a10ec4a785810af617ac14c86690eae1802734c5ab126e10d42f385a9127e169c4a38e691fa22512734c943129e17ac770494f8a5616a449f85a7128e14d42978941128a136c7f284810b7e1344292860910463a442bc4337866e253c49d43378b5224fc2d58337126d253e4a185e90afe15f4279c32b129e3b9c279494f8236245219bc38918de0f4c19b80e5219121963068865127a10cc49d8e690b7e17044a08939088e10341658e55044e253c77d857512893bee29891ce9cd32194700893c90cb219449b8e990b2e2194736893690cb39a47358939070240042cb88651df60e82800ce6b1272118c74d886523a624fc27083729cd30f9473485c1127139a61f18e6890cb39ac49c88650d89253e28c8515127e13844a2487984b640022b0c561129e41e443c83e5127221dc83f8e6b23be248a738ce7104ed477e49f84dd19ce250283fd07f09260f8c2ab8bd30c1a09348ee901b8e3e39f480d8e80a3bb0ac46c1507f87ca24e283cc56120fe41e2742c5211d09253e43c83f30ac2253c83cc46320f1476e12b8720929f0f944a78938a3b30604133494f929e08d443b4e2783021c7a4a7ce6b124521e62b089368e3b162c13b45618aae118c1f883f707d641e44a48e6b124a21e41f8846307ee41e41f589491cd624942b0894f09ba253428985630e3a19b471351d7a0361c7a713cf19122d15862da85311c82158223cc4790b06389c2185199a33213428eac3ed1901474e1f28f84a3a30bd41788a8ea39f3a343034c37870216c461b512d898644b28e6ce7f23971d3c814c68d0dae40a414c492b85520a9c49551c985520a8c4904f0f80ae3c3a35ec5ab0d79054e090812502a60f227b7c72705a923364668f6f05de22f28e3c0430de93dbe17a88cc8197032c7b751c588a60d741ef4f0b8c1e3c2a816c25b219640b28e1c60902f130e62938c4a97332e6461c51c196c206448d151bf832241aa8dec727062946ee0c883ad8bf60eb45f2cbe504d946e630781f4a36f41f460d85a492c3147428c8960a36b14744b351b386ce3be27decfbd093946c60118013032d46be1518c2c83eb17940fa4f1d8ba208d478e51ad85ea202a7f9c5a31fe546ae898871e84d7096c070826a96d3096c5b443dd8b0a2dca01bc0f908063a040d4871f006e0e4418883dc806f46ac0208037021946ae01480db1cf946a628a85369d03096c74051a784b612048008fe4a00b40142ae506f8b2a168c1464df1a0de10c2382cf9d08fe1c1257fc50f06562bfc6f84fc380aa3f0a355c20d0d5546961ff8b6c875b0bdc17c83ad20d53e5e154851d1f2d3e66154851d00ee3e628d1c529095946862959110a33f14bc285855a9c9f0a947278bab97561a721dec279077a39ca8cec1c304ae0a8414b519b831e039c13651998b42164c1454fbf81663efa8cbc54b0aa60d9c2164fc382da2f320bbc177035d3efe1058eda9d0b120c2564ca98a46080a324c0bf0c911ac6358832c899b132426685a48d63148c0e8426184c23efc7e1430b86ae12cc185464984323a12313c29f0c4d00b6058802c861b1924358830c97e7055407e4bcd85be2f323cbc20f038e2fcc29e46ab80d21aaa1e6cca90f2d0f1e1e683c70b4946561ea85a49e7f0a9c79f51218b7e0c2629f9120801300241844d479a8e35940db8c829b7336e40ba8d048847054c2118122a32712247bc51458a3a07b22a1c51f0426150c2bc4cb78a3243ca42bc5c30bb91f7e206840508b11eb65f382fa884310848a247818f5a1e023eac5190a1e215a3dfc38107d20e823d6c7df0faa1eb40e187be994f149480847bf80e601b4038806f00ee32dc653832b02361efa808c60f10890186036807100c1105e195850f2022105a8c8c5e7231f10cc2fe518d8a461bf27e7ce031f9d3996732841ca317165c2d084ce97e3145c5f8518980ee0d2a3e2c1c30f89461e04a8093056946162e187faa30732c412551818042004417f517f871e0c628bec52f17f1410e24090429143149c450517b8a1e17fa8bcc07100e61bb28bbc20122eb02dc03d51738a1630b281ad035213545c6122894ca2df0aa42ff516d85ea3b420f9c1f3172145ae2898c2ca2d303040a680ec801b00340ea516786b60dda8b2c47b19b505ce2868172a2c716cc5ae5161955a3cec544515f8a323b128aec5b9054632ba76fc6c31dbe3ce28adc52322b312242185157a25a36e42bc4f8b853e37ec15e81c11f15455614f8e1c89eb089c27a504382ea13625cec1851e712e665cc83c896cb0a8482146cd973a2d920d6c5a509b205dc0d6427f802a1b320d6c22104fe06b28a9c03b00fd405e12e82669aaf14a40c88f369a8714a425545458a8a00a263bd0170939310e2d98c7718863c12650c2ef0a32328269ec3250d66317a63bc19f21f931a669e8c7718d134f669e81b9036e350a69ecd3d0376355a43cc879046a254a625c5e718950df62d8843d06f94546710843707f6453602183aea18f095c14b4df1870a37c2682c489218d32a68a68d051951453e29f8748a29b04cc6544ca5826604a4652400386ae000a8a5c21f03b13b86285914b0c8e13cc7e6857d1dc1452e3a985390af6180a8a0c35d05ad189e3138dfa8dd716ac2ff45518aa2) (ReplayFast.packedGroup 6 0x1bfe26a8db70b2e0b242a8854b06ce1bfc1614b81847a089416144d58b42165c2ce85a309aa401c8c54a19977613aa4b1c0e51cfa308a10fc0e504de39b42d18963076105ee18d842d043e05ea4b1c5f905960acc08847af843a0f4a21ec0a305710df60728e7d18460df44b184091dc90df673685a301ca1ebc1da85f90bf616841be843d0951260e28e907a887b0dcc2ba82ca86fb39b42d180e50f5e0ed421a83b307fe0f8c92485971d3209bc0c082551cfa0dcc1be8a29131227f45068a190b52146417885bd070a10f424e8ea9145e1bbc51586d5229e0ca46fb437d9702260c508837d1411260e92589830b663ef2925c5b11f792e064f7837d13e11ebe3d78bbb06e51ebe072826f008a39f46118e6d04be491c5c0924b005200043d7524b85da39b42cb8e9905ee246c51485a71d8d1ebe3d78028970303941379247008a2e02924d24724920bb4072826f030239b412f8f811cfa308c022802905ee286c28c85971d32288c24e863b0e663c12924ce6d0b46039473e826f130a165c74c8a2313e616cc0c083b307c649247868a1b1f7b0bc428c8fbca493039473685a31cfa26142cb8e9914460ecc1f185b3123214741548c2ca48f09747365245859a2e6a2adc5150ab5490e243816d0955490601a8e30a47f0c6c872426b84d638c291ec40f24772a0c6de5239999604cc6955237830a199c5b2508f965210fc59c4425a0a639ca1b2c42506ca423a91ac11b203d3b862978ee0a46708b411a897ca2bf16a42d58aee9fef37fc1da4ed985ea457a1abc2cf06ad15167fb854486af013c1ab8ed8a463171c917c25b051948b607f8e7ca4570e14523522980e6432c75543978bce16941cac397072a00a2865c2e721950c3615386b481df0d5c18680eea44f240c4448231116939a67ab80a318252f7e219860b17bd38fe24185491cd10e9e1d38e3e838f05a410681c6a44b148c24881cf086148760a887409e6b15d405f836106ed0de604683788e8b487418b8253067617ec3a24e3d9e6a38f2911c38f07b548862ca85930856487e2fd8430a43b123c199832ca4370b3426c471b813e02340aa871b1d59486673e82b0a42f00ac057805aa42b01a41038eda8d5b1ab462d52138a3214744ba4f9b9f3625d42888b4a9cb7159c88846b387ce396c35983249d533b3c23d8ea8a42314542c74ecf88f63b3a0bfc1cf02fd483e7b784d89ce339c415f450785e6141a906c5a92417144c88d470f8e1e413a623c883188e413a0b9c5a902e548261098f56a3f747ec39652078a322642902c50f15e9480e21f91cca18b1b7c32e86690eaa4312900c519144d47fe0e08d049e6b0da479a45498a921d2220cc11b0706106444151cd823647328fed06f044235ea419c387106547ee3638dd8a18b43148f651f982be449235ec6eb0dce16ac17783f10d7a11ac0998ec4a3ef057c84d51f59c0630221ecc38f07b147ce27781c6a3e3057c81a4f139e2617521ecc3d9079144be21d8b709caf395c5a143d9871e1eec3a183d887a7165c2ce85a321e9033e0678bf282a7054c1e94aff81a2049221ec43d15fd44861ff850081c7037407180289fdf145c7f74fb18a323ec2707c5b51c1d3e9e1f38fa696cb14445b245418a3e1502861c437218541e630690789873184461c4ff381ce3fca75bc4df2241059675b8164848b091489742d387760b4a854c52721512d7e21a8b5e8e1b1484386514f8a3e453a8a8c38722a147be05c874c8a0f16ac28350599cfe4162840c51f210108fe293823e9bfb0a946fe500d8a1a4032709c5191c253f362858fcc92c710244b151ed853e0a6276ec5e71db947ae16c82e307692a4e5498441154139d60208e74a28f05248a34d7b8b2a35ea8dec5930b4216648de51e98c1a17aa788cf1109391b3617a83f30d99479e07291a490c7110443151e58b820ff42ed51e38cfe09da8f0c4411af9477e2de830708f6067c25c51d388823b8a8e7c5bf1eaa3c2479b82231ba935f60af8d7c9eb318240414beb9ce608d45f587528d0f16d429886871eb12dce2d58b72a35716dc78c8f170c09430e20383b09feb046c7fa507f8a2e3cc22acc55905793f8e1fa8fe2a0f316fc2ef4c3f84ae30fa800c40307bd3c4e789909a9adf067c6b74d7d9ce63c5c8924ca187ea32820efcd7d199a077c6c74fb99f722d4429a8b529f7314bc2988b4e9df7143428d89309d5746ac8944e0f88fe3aaa0f7c2a900ee383c0f74ee78b5216ac5444eb38a3a45ba5d3c5130a5e2e9c7684e69885a0c6c10f855296b339042ad494f80d23aca49dcfd70e7521962408fb88f07138427943378e3e0cda2b0c28d051e08840bb44f38a4a12aa19bc4f3066e24e4282c609176d0cde483891504ae13cc30480e5126e0cdc1c085bd04ce165c2ee84e109be24fc4a0847b0a0a18ec8d644f381ca251427985c11cd610146ef85e1127a158438f90c28c03085c127808d175113ce4a28601124624e4072893701aa0cdc153878310be24f43058e550bbe16fc4a090310a2613ca3c1c94512720e0406a833707c614545b9460181ca24dc49c838101aa0cdc30685eb04ce0f8c48a859d10ca0a8c5ac8b728bd7099c2cb85de89e7477c43b433789e609bc13485a9127e0cdc29087830f0a169c4a385ab126e097c70d90dd2192138421b837289e716ac0728936866f))) (q (q (ReplayFast.packedGroup 6 0xfcc83a8f6120d7184c8358b6aa0eb0f8c289858f1dc6380c777843b18b61b0c3018883218e14ac0e0811b154e2a8455286130912487c23b50719dce40b444186690f8e17ba817ccf113e2104c566902f0c2641ae1659051975202fc89e504b93ea27ec7b8c5131e61104e7738f710b66412c12b8c2d0baa1cb43468883205a144c54784131551412e4fa916b13f527c667889f105462bfe8428613055224545b582cb1752090c89e49f1854640ec2d985cf0e5a1b1c4f689f11bb20354097826915fe13ac688503b85462602733ce670e9d104e5b885cf0e5a1b1c62f8413092a3cc27b8cee7134a3dc44cf502f96d62b3204dc09b1e0940b608d8aa299e33b948078ee519e1403e7738abd1592269c4fe8aab1a2b144c61f4cf19e0a1cb477387c70bfd333e67881330252333c68a80330e860422803c99b1eee26627fbd21b0e91336e2d48cda9f7b03945d24fb180ae2a827c8c0e510713e060728e7c9e773b9451d8aad02be3ad21dac3b50d9a0e341c5818f031200a2772c2a705462762761d11b13b102de05b82509d6b2af451d9163133d3aae2cf85a3241d0e5e2d88e1680fb02dc03e400180020e5a1cac0010729151600085449d53000491440198002006273ac0011ce9038e00080e29d3300047554e95800246fa73bc001237500de00080369cdb00048d34e6180024702065c0010195207e000881e9c3f000481743ad80020eb270dc001236d37fe000902c9bef00047614bcd80022f326d8c0012231192600086489a7700048464b6180022d8269bc0012251346e00090b490f3000443c4d03800241f267dc00120d530de000907481e300040784bd580022f52053c001014d221600088848de70004379408580020212354c0010d5130a60008e1a975f000470f40a580020292014c00100512e060008dfe958b14342898ac496eb0a9c154892296af0ca418c4a19a2021cb24b1c5b1070230b42e7872d0d8e476c24a8d548def0bd404e85830b0a1bdc6d84861985e1614616480b84b63dba402c2f50132160c2c286f71015200684289fc8ffb0ca48a747f99e762ab23f9c51b0a1a250a3f7c48921bd1fae0e0843089eb188428984f50ab91f9e11a88bc848b060412240238046403a115c9f513fa260411589f28f8f14543d1c519157501fe03f8db500760ed201ec07f1b6a00f4742476381ca0ed23a9c4e917cd190654882f51579049e0008126877f0ffc5e342c5846221da045c1c12341015e0728bc680ab39dc2354003835240ea000c0010ec6000c7358001077e44147c0405387022dca028c1910a523a22000c00120e1006e30982ca8003201400082c501161f9a000c2c500a601447c080010772190420791d50fce1cb41c086c7074203540864001a2120b1402b805500a600043f7801b0f4635ec8978bae80371fbc2e9872b0d061cb436387e700360e841bf858d225e16cc000805700a60f842e287f907db067c13b42c587da44241ff82c487db1d4c1dc8f8107da00048818b708d9b1b3413647af85463fd220cc2a308311ea62918430833b095c0ce82768e731ce4136477385e611ec7a48ddb1b611d8e2068d3a8ea7102469d47398b4633d237fc43323711ba621a8b56866b104419a46cd8b460ed230fc5230bf9185e2878e168aa316cc30f42b78b66385a11bc2a71e6108ae2d98098813b173c04dcfb10e59026628c86cc8007000c3e38e9501ca3a5406a88050fce02647c087ef0dd219ca04cc7e7100a022e74a80d50002014c028810f07c6100c61b87ea8007340c04d80990aa20adc7c8800309be000402a87f916ea1d8a001c0031f221f1c00088010fe6144c0458f6d0ea61884825855c8117015c02a852b0a6214bc3fc91930ff9000e04d8099056e15443e3809d0116138482882510456154c0008002845701543d4886116ea1dca001c05700aa01446c18da11b2e31e46ac8235045608dc00145518136026415b8d9e875316bc883437d87d235521b3c0e51d690b160728616843f38b421840918a1205ec4b840198122258c736825f0b46491c072826f00320ed4022802921921ce200cc0190122087c1ff83e301ca39b42d190eb06fa165c74c85a10b3a39f4923826f0bf610d41d484a9032e005c22c82c512e240dc1518c2d20da3702162c17b066a0d9c05181d1086100660488e6d0b46039413782c500320ed2162c045094e1ce200cc0e504de087c00c8e7d1cda0ffc06785510bf20b2a00cc0e51cda168c12f924704de006488c8c290769006692380e51cfa09bc73685a30b2e3a6400c850312c6097c2d086ff058a13ac273856709b10b1625382eb1c35006600c82c5076a184425384ea8dff087c0729121185247aa048c963043e0ffc73685971d32097c92380e504de063c0c88029012247ac37f82c909d6367a37fc5f91cfa09bc06782cb0aa30acc083409181ca09bc2a881911cda165c2d08e99043e286404890fb03f230142188b49056639f426a83e306fa041c3a186ff1f7233ec68d81291a6d1bfe2d385d522361cb22a8c09101ca09bc0c78963043e0ffc736825f0b4239f492382cb058617dc2fc80cf1fee041c88c803306361ebc0ff409181ca39f41378e6d0b2e3a644b18191143213546db8b810dfe02340488e610aa11bfe5c080e51cfa09bc73685971d32087c0c88a1907fe3b2c37f80cf020d) (ReplayFast.packedGroup 6 0x2a223fed14d07611fe62fd85f90af11d160ac80a48d93031c09241ef8a3a07ba34ac22d1e3108662e3821704324662338c3951bfd19be3618a7288eb145c118915485c3096c73e86a904cd091615386ea84570e4470f415385c2030c55e89a713fa16a411582a302a62ad4122844f155630e437b89470a36163a227c2a321c610fc08d91ca848b0b840618abd134e27f41158153156a2a4412b847515560a8c2d485b9048a251c28c91d30b1e3b8c54f8eef08760e3c44182f502262d5c7cb4245854616a417a85190b1e3bbc86381c1048a39120a9cabd13fa113c3378aab1872251c28d83890bce10dc1518831237244e456381c3218e1a4405a864702a607b2337c11b0c66407c54f463387f644ec419444f9522113c55584330bce0a8c3088c8f2372251c56381c308fa431c347867b2359113e15182570b5216e408d838311061a3c34986950cba11ec23e844f0eb911d62d485b921c610fc1c1874f18661b5c23d847d1d7a113e56187fd158d08ae06189fd157a290c1158ab5053e16a4543422b81862af4170860f0a32290c4fe829f0b52269c2dc822b07c630fc555843308534354771422b81862af428c8a4313fa0a7c2d489a71006201c61f822b15561fe4548422b88c60a7c2d485b9187e0c3470e915d0a6e3b8c0ad815d04160d643648f850c5503b621d81168187030c00c80ec822f10dc08b416787f620ca08bc3fb08ed03b60b382e1018603b408b822b13e10f0615192028457045c4cb82a30b4e2a241f48a970cde220c33485ef0a3a3c2c49f411793ea200428c8f3105523c2c48a40ed82ce16cc06182e10aae1754396872b0d1a380c341822b04ae2dbc1518e05188a09dc21d8883218e03a408b8429089e05a41ac814d0b66169c8d788350a1a071c3cb866b08f63b248ed83c101d9113e34682a3218e070444181130a562a24556902d0dd63afc2778a9715720e3c68292210e8a0f82214c5d50e5a1a3415190c70382220c08d811304ae1cac34185b304ee06645b78e0506b231140a6843b1c06169c2318475089e10cc3dd842908560b341bf85950b3e476c704847b08fa2afc28f8478889f0a8c2d985a7150a46bc41a89630a1a071c22786330ce111d61518a89205a1bac2f384330a1220c2115c2e10186175439689f513da11d448a8f0b045511d61548fb284f711449114167933e40ec0a440c385c23b94061827b08ea266c4ce8167029228ea0b3c3e3061e057c0b3843b239a3ec20b3c30f02be059c089811b18de2a824cecee50b4e27d44ec8a8713e5266e77285d513361cb439587370d1a1bdc3368883023628dc8fb8aa088eb267421b860f07c611d423b499d96e2078621d81e084f73b942d3899f1302262c13d899d150f14647c6427b84f60f8c2d685a70c1e10dc23b843b0a323b8a13dcb711e2610ec0af899d03c31024307843708ed030e06181e104f642144f8d161132f14645e2427b9dca09ec0a48a8907d22a5c337816782ce220a337c113034240b213dcee5029227d20f0cee5133e052628c8f3081873b944cb85b30cde173c396872b0e6e1a3436386830cda2dc470283591336095c44190c7188a09ec13b80670292030c0b4820d03c227c47a082bd23ee04a408a87bf150d27c62d985cf0e5a169c51991af1f66258c8f98e83228d266e77289d91e8627ca337c9970b663b942ea8b711c0a1cb4395873706b21a34341866d1336095c44190c7188a09ec13b814902d208340f089f11e820af40ae8c17235e3ecc33791f293e3044c2d38a33023628dc4b181a1146907862ea87370cda2dc470283590e5a2a2451d86eb1e820af427781e102ba253a4cdcee513ea27b428c86ea932f267c4c085ad0a3246ba41ac2a11f65174e549843f088e2a52170c2e10ba62af456489a713fa16a428982a3187e2aac3fcc58f0def380c7778e7308761aac44146dd9f6e1a2c21d86ab822631ba2e9c2e10032174a0a9c181106a3b0419481528ba71aac36e82e10562174c1f187f91ee2290437b91628ff30ac41708eb50def03942758cce8ba71aac2d986f70dba0b842e7872d0e6e1a34336888302261fe45b8843b18de174c08d8aa88ba7169c2898f5d1d863c042e947f99e760d9c81646ab8dee1b74170899f134a144c35583e301ca169c5e3899b239a10fc8038e2113391aae35589a48def1b744fa89fb0a260adc4c046dd85c20064772441382ea4102196c1c108f10b8677386f705c22a4455e8ac9134e27f428985ef0cd2431c0e0915d0a5614c42978ac3158e1224196915b05ea0ca47cb894685c31bdc2098ee713e233c41708a89132e2a3c28986dd218e0704547915d0a7214ac298852f0c862a2c5468489065a456c1948fcb126d0b8620986f713e216b41f183e90ff23dc47b08a9d08660b823fcc3e30dee104c55d87f915fe2a5c219874f08a21cec1ec86c306662ae2678c3e313da42141f4843313de0b860d084510e760f643a182e107bd27c677389f10baa1cb457f809b24162a3a57fca890f8e1baa4f8c9f513f61aae289907a8ba7095c2d68e050ba63d04396872b0e6e2dbc0a3868d0d0619b41ac90c704ee3c6405986aa82cf059c34746f78dee0a8c4fe46f785463b944fa89ed13f62bfc37b44f58a5e13d2209c41313fa0a8c807441393e233c47738413209640bc8389075151e345454250758b5a)) (q (ReplayFast.packedGroup 6 0x24b676083b7025e0a9c2e685b3160e0f8c0728ba505da20045fe90008f03244c76043b78b6624b415385b3136a16cc49687810b66173c39687350cbe1ccc31086c70cee29141db908d1dca11ac177813507490ede40083b6948b20040c890af0bda291411f8ee500ea428a522c80116a927762d385fe936b244c49647818b6624b409790010b66173c3968df3030241741ff8780925b143c616476f8ba21dbc39648338b9a2a0a400c0e514ad1e062d380e51ee23a5a3b7c5a710691cfe08d90988cdf06443374721854e0ada337c66f1aa91b3686486cd05f233ea097c12f054e3b021c6cad507de2a3a1bec0330e7e080a139cacf100104be2d9876f025e09cc1c685d10e5a1b1c1be9105188e1c843758fe916e91c86528892522fa22aa1bec1a50b6617440c8852906fa120425682ed0e4243e452f90db22e51c862e887330c420ede8cf8a5086fb1ccc322837d14be4054456438d88120d9c21b80e514ae33d4864838d1fe61e046148cfa84e716cc1db876f025e06942e7872d0d1a09cc7dd8fe505da064479d90f713ba249a139c5b3034a173c396872104e6249c2888c4684e716cc2e7872b0da21ccc3228a6b106630b45ba82731eb920ce2888f0b04e6248a390c5b3034a173c39686c70a9a20cc1be8a4514b60e847b480d504aa2ed21bec1910e66191439686c70b6629ac1be866f8f7e0bb406a8b1d23450ede09785250ede10240728cf50b364042098c43708122e341db412f8e4229640988a4b0b660fa42e7872d0d8e1efc3958e030ede169c496812f14ea16cc337412f8a9a298c36b917b025e3f82390c5b308fa143470a81810ba21cb409885a7136a09b412a872114aa2f7a4dac5b30a1a17443968131136a2f7e83e902c936b16cc09880d50ba21cb436387bf136929561c089b58a1a2d5470b483394aa403a098c76f0812039421b83b1076e0d9c2d982ed06fe169c2e88bfd0e5a298c36b867722f6143c19581311c151dbe6fa85b30b4e173c39687330e561cd432286d10ede26d44198bdf1cee385c2889105124a248c87c827305da3eec7854e77a0ea24ac7d38b74906716cc6fa85cf0ede1ccc322883321b639dc8b98a5e9cef06447f28a5b1c1e22b2730c2ed1cc120ce3b785b3136a185c0c88df50b9e1cb43638e77176a16845aa8833234539de6fa85cf0e5a1b1c06a87bf16a92c762d08bb494d728cc5269121115526d6072850f136a244c52bce771962064457f8bb521920be4681476f8b661dbc6fa8a57146a2964286914d16391dbe6fa876f0a1e26d23b7c5cf0e6a197c8a6876f14d545362e7872d0de240fc7724e9788fa1bc43908ed106fe3a5a4eed19d13b93dc612a8f70a02b405452d454d8bce10cc2a651478a322baa89ecd0304cd44ee44e8848a27308b44ad512f845e249a7b9c2011ee6080a707c19f1c1d44a617b8d02a24311fc0cf8307097144660dc8d82848f149c047824707a70f4c0fe5109857a089c5b85107a0e2385a882c5110a1624ca77dc54b1b7d24b64968efb0dd5440e18f8c82a16b0bbc4304273870216cc1394ec18a1e0ada623d0b5205909ce23f8f69060e12e413981d697bf249c288916e95ff3b0473091a30b42466a4ceccb10a52437486984af05f22bfa10cc4811339085610a8218900b0a7c623448d87e62012200c40117bd000e2468002874f0b741d342818b4e457a067c281019d0ef62db83bc806f171401b47058a6a1c121eec57b07b9440626e91ce97330e3c5cc47178a321c5a84fc25b213d39de6588e769cc332c473050df8552254248ec2a90546247286dc2a720f9245e83a82a5053e245a86ac2a9120942d6154892692ff0a8c4bf508d8546278283ec2a313b941d61548924a0e30a9c1548930a0bb02745aa5053854e0a8c4f34eab8b2a3aaa825c5c50b42412c68149b5985a0adc4da504b8622136281dcde5208940be3a786c2a05b1bac522500fa4562912439c2a3055221ca803d0530d85400615182a713c53fd64348ba310b130fe1c284471fe92fce0878fad17e504c60988348961b0a8c61f4aed95da0fa45864fcb8b6216cc4db4fb18a1e2c527d6c111018a043a7b8c0e504d93d86346866d1f1524b6153892c9ebb0a9c154892e86c70e3c3dd83c90e860d8c1ef4151a43a05447a0c79104d13cee49289db233a293a77dcefb1f5a29ca789c0f313392a1654281fc9e1729e4288892e9e130be417b80289d8714742878942818717340614ebd8fe624fc2888ab89d6b02e47c74e9581c64692741ce83053e0a9448f4e8392660a844f44e3da1c20ae26f8c2a9054e21d2567c3ef07ea2b3a68ac4d50622340a5b7cc1f16dd33c628a9204999f120478482d906d5326e1c38481212d311607c900098732e041d74c178a3a24ca1cac39507912a865c08aa0971b3a1c08840858bf617dc00d82c7010a11da5b8c52920b92dbe0d7821503f92d5e1ae836119352bfe0718e949543038c8754a95895e12ac86d85a100862ed2549c37106de1c42544c51d12492a1e60f8df0950b3e3c0ff49f1971a23624f6c18d1d3126762428e3c925b24b415089e292270a9c15182a91225266e0138017032d05de837817682fb05f419d49638216043c01a8e249107179c1c485a482cb00140b24835854e45ea419c2ed1aa9201e8eb826881e31ff407848038e7a0422400ca9707d2) (ReplayFast.packedGroup 6 0x126c10b81cb13c921c62858227144a28b41f38b0f178214bc63e449b96d6006c10b81cb13ce2c6457c81f707020f9c2db80d501b603844df83a10d961b1431d80b51dde126c50a8b4c896b0dcc4f38b6b00360f8c25a8871153e2a4429785b7070207dc733860290e30dcc25a83e313ce2dac00d8871145a12041f189e716d6006c11381f701aa038451285ab0a0e29144e9895c8a0f45d478685290322141c7ee914b040129161c0850b23922dca516c227144a07dc06a8a2d1c660e8458786c50a5e3f3a516c50b0b0a0e0458782f3071640ba512c50b15ae14bc2db8b7c90e33ee42a584e91b8912d61f189e716d6006c564887116322be40fb838101aa036c07083a10d961b1431d80b50c8a3bbc2db84b509362d3450a90e10c912856438881f0036089c283897d142a1c7c0c08b65146128564be89d7233a28c2283cf0d0a52064412182fd05b61d347ee923e89370bcc283849b04aa476225acb190b6e2b2425a8b5093cf006c30990ab081a17ac15989b493cb14bc6df450788fa141a0d6c4d9035a3a442d1826693bb175c272818d094200024e3c0a31dd910f60ac843d0e511a1e5728ad311a22bc457584410d0d26fe7dc8efa8f2b035400c8b7315ed16f62de91d28e7f1cfc188c01906220f8c4e3886d158e2bdc2d58f2d07ce2d0458b801b16d6089c10b81f701aa036c07089cb175e26fc3ca805112f6274e1778ec6937f1c7c159912a8f2b21b44df85e70f29272e5638b5316962f0c179838b0e2a158a4e3c3e3003218347358e7923d231044da83cd879a2a6c54683e5156126d65f98b6a879b0f347a283e716090f367928ae486230c446de83111842264c4da886d079a2ebc1b9801b16d6085c0fb80db01c22d8484b89bf89d2171470f8ef71c7a412a1e6c99321ce2bdc58b838106e6006c5b581f701aa0e843658621137d0c464c989b521ce0c441e6840306e50f36028897b15ee2b1c58b840f0702006c5b581f701aa0e84365864305de4622188c993136a2bdc2d583cd16a621b45d790e7120213a4240831104de28bc0c882a31fb625ea188c5c508062d0443680e1020a040408c85a51a0628bc18882a3170e0f821e6c99315ee2c5c207801b16d6271c0fbc26f02a207dc1e649c780360e0406a83a10d96188487389bf844e158c5a949b593262b1c57b8b4b05e613ac17d8da8935f02fc127485f95362a3442f8ab09327264c3ea8e3a932739ac3ea907923d2152c6df84e5094e33a46d28239228225fe63f831f1b5d1dce4868b0515ca2cec3b98b3492e30bcc8048f4892db2cfc58a885f15e924ee7358b49121b158c38a87131c063afc5698ecd1615228e38f8e7d04b6063408082c7213a0a3a3eac40d06e51e565178f7b171d1e4e15188a28f03125c59a45898546287c50a843f1cc5125e2d585390c760bcc24b8589185d18061658601058d1cfe53f873f147e0dcc6ef8a5d07ce293c098c0e502611cfe1b9860b081a177c2df8f531df509ee2e4840301f209ea1b1c50b06c518ae6bb8d991b3e13c42618da087bb0f7452546239276059a1eec3e914b10ed65d9881f1a750d8e1ee8c2c825f0ed4097862b06c6264c15385ad1e0a385c39685090a3a1454363890d13a620040c8854d135e26fc31189a28c5704bc1b18993138e18ac1da47218a3a3362315c15f0c56243415385a713460fdc860462b900226bc1f985d50e6a197c23543b5825e0d8c4c989cb0a3208da1b1c12f0a1e16b470b82b7854e25fa123c2a721a904be097851d06c504be1da82b7025e091c39090710f0216cc2e887370cda1cac701872d0d8e118c3ca879312a21cfc1dc8f6d1ce6449415e8359041605744a183f505de317c0ad862a8f0316cc2e8872f0b4e1dbc4bc85368edf0394875859b194d1cfe4a889591fd2250a15bc247025e41c42d987210ba21cdc33682b712da057c15f4721848e04bc83885b3126219be28e8e16876b091c4b88363825e091c2d9910685ff01c40368cd4848f04bc2d982470ba21cb436382ff06c61a3429487370cda06447c587210a2a0ed45008a2d0a9a27e450a862387ea1dba1dac5d10e6a197c5008a1f02be0fcc2354363825e091c17f8363228e2d242d985d10e5a1a3428c83b5166a1534592873f14490ed628c815f07e6419c5124363846e091a17fc5b30ba21cbc2d38801054e0d8c17f87d50a6d0d8e40087210b66174439b866d0a3247e459a4247825e16cc1da8529048e06444008a4f0cde2974201836314ca1e0428a8a7d1fca28fc53c83f51f42188c3b74781a0a6385a337c5b307d22ddc3374247876a04bc2d98a6d0322200452783f30b9e1cb43638781176a414c2d0825d13ba468c28a8a7d048e1d3411f473982660d2a1dac12f14e614642d985a7136a17421c5c6f10d8e125c2c483a285ff102421b80e5076a43ac39c838b031e0bfa4dac72d2236279a496c03318d51e0606a80e101b639841d2476f9bb2317c06a82ed17c90ede3a08f40825f1e042d9876f1d8224b409783b7080616cc4f2836316aa3b941fa85cf0e5a1ccc3638621233e26d24f2ca4503220edc2d9854d0ba23f942f6872d0e060a8c4ef89e506563e7252ad12304d90d8e219845106c5291649685b31c861bc45aa916d200126d65288a411fc6299a496c3b70c6604ba1dbc3b7125a244c4da83f712da0ada4dacec3056d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f41218311058638b48cb848f1c8d0c4602085230586151c1bb42e7890614845f386ec855b093c10f840f0c26000c39882ad081d0b0e218833b00e6049a15cc5c706d50ab62f2852300bd087e0018e9b1d46369c2c9860d1e520aac30089c7180a148c10f42ab8c1a0b2a127c0030bca093c16582c30c1a13ac27484c5031a06441558ea903a21bb2127c0030bca3014156824f09d613a4376818d03223aa44ee424f9e5241e412742ad980a000c2f282ad09d613a420786ed031a06443098ea90c010ab660280030bca183479485d7000a093c132848909ba169415683630c010ab62448523231a1aa4173842c80a31b84854400380a2000c143ca570c223102001c31100a202a400180e10e3e099c12e85a109e618445dd82cb058e0924281921d00f2351c17d81d3919a34cc68c812b19a5000e028800301531844002c8a3058d000e13280db00820c44028861117760b2c16381d304920904002810f13ba1c6c0018dbd0a9e178c0548df71af1000e14382830ad613442cc84d300062792002c0510c220b2c15c831117760b1c156856f00be179c14a8004855b092413280411d2230740758285055a3eec39290ed1e3600845cf42b98572103a1c6c8ef13e2233a15cc0510c220b2c1888da704820b1c77e82b88623014430882cb0aea0142180c4a7060109ce19e8d5e83ef361c6c2831f18e50726920826e835b08e452b405180a2295c11c80508153411458b8af707ce2b1a028c0a9071a01440e481ad079a36f20e4c1ad03ee02a427584e913ba01441e681c904b613f41bf891d1cfa03544b6827315ee33e41e9427387422dcc32c85171f921cd4640895883ef014415d85cd0e7d02a60d6831101521c7c4da81f709d648f20fbc26704ba165c2ce81f71e1902a605481ad062201440c884eb0222035421e801b044e0bec139904513962bda139c54b1bde09cc674443d8a9613ac1e68def1f7216b42e7872d0d8e33a413982ed074a1a1c57a40a9835a0c440c8818f031228b425881ad00a213ac08882651f5a02a415d85c71d52202c8e3843d208a1cfa21ecc9d1a6a379c6f690391bb90c468f48e3b20f2064427241ad87c60144188871f04ce09bc12e80d501c210f46118f0f035a165c74d84d50362351c48088d11126236c2d990fe835b0c44133826f01c21c7c611843d1e1e165c2ce8507081e13a430981ac887b0c4421e871f0a0e29b4207443d862209bc06a82670b421c7c02891a30b1213ac21e840d10bd1626188826704ba165c38f83e300a23a6c2628b490a06351c48088d10f262334430443d8b2e16742d184e509d63ca490e860d0596089c7948051081a038406a83e312da10f40d682cd06321624289893b166916264868ae5166a16243c043118622141c4184301a0560c02188c31103220bea283c3e300a2264a188c5070b9a103c00d8b6b042e26bc28385cd081e006c1888a6a8ee70a8c61f450787c6014428387d5162e2bdc2078fc912f60e045b582a90f2a228a283c18100a206442838ac7162e2bdc5a58bc312e1141e0c8831100a218342068ea31d36165c13480d50596089c42f896d16921dca188c3e300a20c448a18f0d12f20f4e48e907a86c739f412d913302020a3a0d6c0db058e0b2c10b82b9137e06b4049881e862301441884273a282420a0fbc52921ca00fc3a691750e4a023c1e941cb8566006c91e405180a2295c11c805186c6072c13780d504ce097438f81f70b9a13142818d47247a26d41f1850700a209ca283c1f703960d8c13780e104ce097438f85cd098a140c6a3923d05f645d44668b6b1a66334c90e812b1a31131600d82c3081e2fca1b1c1cb04ce09bc070871f03ee450c262801b0c261684283860084e721cc139889506c62232262c71f0b9a103c5f982c3058e17dc52241cb83ee072c53284c503220e3453944c594ca072c0c881f70b9a277426289d3003527765f989dd058513160e5818d03ee17342748a651f5a0654088826515060724262810f0942171c4e9913718ad29b6309860094cb072c0c881f70b9a20c6207838d96d6006c10b89ae84e716cc4bc88731859072e0fb9143015229b408781111f5a0354132804114f2006c5b589b5042e0a0c14381cb0dea26bc4da801b228602a40c481f9101620c4269843314ca09cc81d8acb071a47441c1900c94cb420c5324a7994da07dc8a18a738b9a48ea536c1f70b9a103c00d8b6b042e26bc2e6840f0036450c535c0a903f2017a532cf511c09295e38f826f006a38c405dc08f011a02ec15c82c2948b09bc070826704ba1c7c7a589dd011a01ec8724a258e3e2894516c9b506e5289638f906b081d28568288b6a898b13144f2c7271c8e3dba405c25b10161c9c72349dd821e1c6c7a549d389d606445df80a3042e2dac609497f8c1a31044bf47318e620b2a4dfc2251c79228e13480cf819e041a127c60d049e39ec5f9424f89ca06340ca8191042e093c0448d37004a02344f384a50c1a175c4518eb101fa214c083826513ba10e24bfd1e9020a09ba0e2c1c519211cc605f873090e314bc5ac482b81c609a225ac32b11d5126e4bf8da483ef0dcc4f384b503ee2a7c5648a910b6e142c2d586c30e9e446c4fe41f796d6006c10b81cb13ce089c24d8871137e28941f3882b0a5e07dc06d80e122ea2d84666850700ee25724dfc01b16d6) (ReplayFast.packedGroup 6 0x1b720dbc5ef1dc624ec334843b20da1aac14c4039800600e20bdd0bb1cb500e6048817b206e099c12f825d0b42165c2ce85a300720ac42d081b70a4a12b46da84391fca40dc8e485ef0c3632bc3348659050e1a1c3ca8730850f168429284ad04ba095414344398b561f145c14287a39217bc65786690a5644444f381c10dfe0a5c49d41b785624724126890d142a303c70e803d0e0a2a0201cc2b10a1217a47ea882b095612b426284391fca074c17680e100720ca4143875319ca31540db8ce08ea73f5428e891112ee24d449089e502522012143cf97111105ee13385a10b46184c25685fb0ec5024600182670b4205ec2d1859d0b2e27c409782b101220a1a198c51d11010a1e2738d9e812314241f08091059a0a1a0bdc00304ce224c12f825d0b42165c2ce85a3025e3a146d5852103a605ec19890b31fed0cc609785210ea604bc149874b0a5610ec88889e710be0cc4047809f024210ac2198374944b43446a24893912600640974a15849a24344158c0f1c3a32e403b893494070ac417d84d51b2927c64898f3093cf44445cd81d101463be248fc51d0a2a247a4f2c911126a1b3449049dd845a35d2246c51509192436486922693a708b462c41c58aca07124e5c28f137f040473e494d87e62532030c089012a094403045078a0e202a4ddc3ff174926d603b8888935f003c63681b518e926761538f8c932712247fb490da4662a04919890c83cf0a940f3897fa04e42924bcc0db01c200a24b9ca7f065629a2073c51501cd1a2e14f868a92e3143c783496d8a32145447a493b901627ac7c68a22923b14645a2448d9442289c2468a02921b08bc49a48ef832213a44ce409993b6278404c89e291b7147448748d1836a09da44acb39139e2ca400c811b112a29da467c1850879228e0d88db7202d02ee8cd8267031202ea44ac15f0d15224e8bc86131d09223629081b103a6490a439c5150a3a221a430cb3902be29da05fc0bf06e9217e60190af03a1214e11781ee90632e04875482b8a3a14544be480b854e0a8c4f547ef8b56292a320cad715e60c1c54844d589aa190235bc5a90d6d1f564f1815f14351e563ca8fe9162e26ec4ae8c9f14191f1603b89548f2b26c457b8955193e28123c9c1cf0a051e0606480288c03412c17340e78a322cda071c2f701c5037e06f80e700520b7c30047518b0610f239fc2271f8d1cf628c85ee8e632b1c29a8ac28e3716a48b24705825e29fc4ca86870a5e16e46eb46fd958e0cac55546cda13640d434d852b0d1a33dc88846b1853e17fc2f7869b0cd23e2a343c12f14fe265449a919d13d5116e129845b0635178e1538a7e8b13178c2c4417d84a605f4247c027091d18060738c3888271a1c30084128d0f371c64383211b9119268348f4a8c270be4894460186460c7464445e385420a944f545d781463dd22c4c921053e24d2054c48b0152133a2bbc5150a322d322b7c583195d123e24784388a9f16e430191e30ea1151e2978af88a0f2d541f490da8a0745dc0fe44d585e20bbc57743d988a20f62269c7c50f39131674285211a3605ea24dc40b076217e42ef4491967a110458943698c16177a0d6d1ef227e19240d64315862a0da4891443d8b523df20bec3171e06094c051817c8873147c840831a8827322c18f8dcc87c3145428c851d12e507ee29284ac835b07ec101852321e9000e0d68002858f08e438f42498b72067c38242418b723b7a001c2410492000c201912a8483092400d83e118460904124861300060b1c2018a93021d0f86124801b142a092608c824885cf1bf417343b7894e139a0e5c54b03950e861d083e0849309241b943a182020f5a165cc2921ba17ec8644249859609240018efd07420dd4839835b003210e41db917e8597184416543d3976a06442d08d42874315dc1b9436385520cee03b9056845716ec0cf822a862312d448042eb85b2392a0e2c1c521050b9e2f2848901b108ae195870481b33d3c11580288183030406c424f90ee147412742c3875a1b3215cc0c311890ab622088ba8007006400142ab8a7e453c2098d04850f14fc3f7424f90ee23141548f30843f06140f741d382ea44b488841cb9b8a05467a88ce88177340c41540a98b2a0baa042c459043d001664b849a8007001414380050006295c4bf81ca800700144bf800309d61484042871f1e6602ec39e408584720012028cd052222139a002c0850c22000c28f85e5000a02a4070824f0e3e099c6d5805105960b1c2d185970b42097461181510492140c0bd8d3700f2351c16d81d2849f021400280a901b6038430880030a3e2eec165856b058601c463d8127217900160018085000a099c137825f04ba0384308851f17760b2c2b390bb05850016308851f000a0b2c02080db0ace30141614085810a2894042826f01c2099c12e825f0b2e168c00185e50c1a3a6c4f382c702a2093c27285211d0a214c68d8b9b08721b0418c424f810a183416382ab042e099c2cb8e9b04ba1684001824f059a1304358831a849f021430682c70556099c12e871f17a2165c74d85a11e6a1362121d197086108f616684c11735087e2e98dba810b0ab4127821f010a006c91d4085855a093c0018c0505ce301408880411f5a08f44ee80eb032e007c0138491057202141099197058502160428372847b301402085230312)) (q (ReplayFast.packedGroup 6 0x25a40bb83b908c60cba0bbcbcf09be22fc16b845f0e52349404f8157096605dc0d98d1c92d30d7c1aa436d92d20db41aa49698772118c1aa87291a410d562208d2880133ae435383c306aa0024023487b90f608d4117892490f7254c1168a5083f307e412647e58aa621ec456823111b9154e2a9912f14bd079e11681e68d5b230c45486ad117d1de65da81910b42468a2a9c23522710d861b0855289a7092c03887790fca1e744ee84d310d903ee73e8041031a03ec43c494f89ba17724a6ca43128e24ee11681ee9263064438f491fa46a28a22cfce7d11261c7a106c169041a253a07dc59f0b3212142e48c3701f600a2121c529090e062c25641f183e2090a228d1fd08a1218e2e48862923b145460b43af886e10245508b8105ee0eba3adcead0eb6118244acb911129246e28b8c311ff5242e8de903d0951236e0b68a86919f10fc55148c7854e22d244ccfeb03fd22568a98110877b10fc1de811b21890c262e38d05085e0c22449c5c30c123e8c2ef81010dc3096c370922e9103144c79f41778b8605dc144486384c63e0a3fece411fdd1f56289849681eb03d408743ad875a0fa41fa88b88ce3179c338461f8bca187a3b1c5e50a46432c3a4473f8bca432c8a746e19d1e0a3a2b0d0a71daa0a2a246c09f01421552228c2b520dd0aae24482aa87c305c401443c18a36233a1dec11b18790476249811c863730142bc41218072060428c891308cd047601c851903023c1439686f1093a0bc406140e1942647d4377403981c21c7c01c40e78652070421640398a2a00e407383bd0242000c01f811d1f960c6c28485ed0ba20c3c39687371ec21f521dec11d007e04842848fcb0ba21d2c39687370d1a19b41de8f8b144e28242a6844714210ef64db89cd088e15344de43459c061a0c1de431b936e41944e2419b8a1217b439587371c0619b4301873f0579039e001803f023a481c09785ed10c500e6001889300720386001803f023a4004798403981c23e444408003023a038401f80390c6617b47828345061e1cac0af87d501ce066c47640e18e3e0382136c15f061d038601f8003023a22042f680e10a3a09b4246830f02be1f54476819b138909b62f6811d007e15843b18f431215038638f88810a1217b478287370cda038401c8293057a14ac1138ca90dc2444c18d826c807317343c7803881c31cb432685090bda000c01f81a108a210cc037811308060f0406a80db01c204f4093807508ee183c9048ca907c10f063a18a54868b047401f89c5130e0f044de852307fe0e1c21a8bc7068a2e643fe80dd0f26346a440c0031102224e38f812e91030474001803f20021c7c001803f023a2644431c9e311622f1428a819b14e900ee01d8f72882f111c20b42b7a3f61752101c0771d75047638f8149054e05241518149000604bc15b88631226148c2d985d10e5a19dc2f6811d040627a208ec003029204bc15b888116aa244c29185b30ba21cd432f87330c7e1cb433b86f10bca40444f0811d1dc922066508ee490c70a8c44c485f81ca26ea3cac1c11bf11d8e28e89688ea701dc1958cd6843f08bc10f475188f610f21c5c0d5071517a629085e88e83064457f47058aca42c2344c5ab1db11a1e2408f128bd3028c71f455b8b6e218a20bc385082d0c6e2d0831a81cf380c2f680e70a2a48044e686f7139a438c593448d9e0a1cb434685ed091a14544b689cd218e0a4c62181c10a56456c48e44678ea2385a08ec5191d9e0472192c5310ab504761fb846705e240fc21f844106860474192459d85ea12722b9c0bd20ed15864a689688a930fd485a43959a360e5207dc0fb0ac105fe2ad83430a56442a01dc03b02fd141e28e850f1261140e2b98c4a897f145425f44c581461a22007c00f135e319a25fccf107d23ec221cca0f18be27fa1d6c8b707de231a101c5cd17ee089c10181fd00ea00cc0ba834b1ff231a212ec5290405094616d8b9a835b35146ac81b51b0500fe1d68529196200fc7f282670b46165c2d0825b2346000c309812f08b606b4001812f0b9a0f8c78282930e961cdc295843b0cda2e6c1eb8be9034a141c88441ad84ce096c1d68cb10b42468c309803f000604bc1378f9318a62e6a0bfc5030e02023c0ec403f875a32c401f91a30b421214243897904d900fe00183ad0e3e04bc6d584830872074c2f28529196200fc0bf804301b6168c2cb825d1e1e346c26c8549035905fe2f280db0086350c658817f12f2346c16f84bf173500fe41c83ad1a8604bc0e98bb50b2e0ac421c8cb11c12130478781cd007e2dc4128808d0e82309a21cc3ad1a861734274442b842e09421d6c71f02410cc63079190836f15947118b9a8243308c2e680398072000c09089f11226146478287370cda0f8409781b70662066e782872b0d061cb434682930e960d642ab85ad09da310c12b90c704ee066c28e87968663481c143d0a5121506de28e891a8243244c2d68e17012314641984039800600e404881b7025e244c2d685d105261cb4295868d222204840e090c71e62145446d41b7825e244c149852b0242247c7984121a2223a14857885f13ce3964047809f014604840d08374812300e407283ad23cd00e60488039036e000c501425f886610aa0dbc0190072024413382550b46484c81b91c901ca43ac0db85a9139e28a453b889510c2) (ReplayFast.packedGroup 6 0x29044618ac10a1a16d430287570cda42944988944868b0d140018a40868b06b48558ab303263afc3aa865f08820d1454783e521d10d167c081ad934a27ec12b800305620e9c0c981ad0d32380c1a28ebf1b36103455941ad9186000c52082b113f63c6434a822703590e9e4618003056226942e084051fa60e9c560450d887617e43058ab3088210fc0c98aa90b8210141c783d704a60f22212c5bf129d06b64a281910a52086c45181ac86d716e4212827685ab120426e85bf06d63754051822305aa3d52170d10f1d7d05460c8803e81c3054429580e105262b0a070c1510a5603841498abc81c305442a5852b032616dc23d8e2701c23cbc4098e15088e1fcc2868aa70a9a2ac2070c0e1158d05462738dc5032616dc39885d10e5a1bc40a88ab70ad22afa0a8c1930b6e1cc42e8872d0de2054429a88c11572370c4a190650e962ac4223854d154d064e0c98a9900060ba42ae82b10d2e14ac376853505c22a6a376c8b903262a640018a350aba0ac4673859f15391a5e45c81931532000c51a855d0562339c54e82930b3e2a7a070c5350a1a03822aec55d03260ba46cf84e70b97167c272455d9172064c54c8999074f067c4518d5885d3000c45c819315320ba449888a31332067c1588d5885d3000c51a88b903262a6449c82a5045a0ba44cc870f13dd0ba60018a351172064c54c8ce7214a2a7434e88230e5e3e8454f419383260ba41d3899885d327bc14f85cb153a0ba42958f6d0eae19b478088b8874f22e41d385cb153a2a5c28982e90a5608d42ae87150e261bc470186030b06389c24c45cb85d214ac2a18293153d150e2df84df0ff50e9e174852b0fda150c2e38003117228d42e58939045a0e9c54f803f03022fe478f8a9d0332136c6678fba874f096c2e384811f461374126871f181a253c0c6819509fa17dc00084a9074e39f22a1c543153a172c49c88b9045e2664174852b0a2e16e45be45cb8322355c26e803f153d150e26d8d5713320ba42dc853f153614ac49c89ef1bae4672267c52322b605d44c943658b72401c13b42e9800622e451a82e913320d9449c82a5045a150c2df85cb1536133c3fd8a9d1fe23c5c85245cb85d2000c51a836512720a9445c822d0a861a5c54b85a90a3638722a1c003146a26642a88a9e85d3000c51a88b90b8e0ba42e58a9f05c2148401f85ad0a86264c0c084db03323c7454e45cb85d2000c45c87ed1f4610ac54e89390aa6093428b85ca8d2f49147aa45cb9816000c51a915513dd10ae24485e50b8e39f491287630e3e01043c042e9800628d445c8a9b08560ba47d184dd153a2a5c2978e2720410ba645c8a9f05d224e42d6917d1f5e2a7426d8a9688572a6c2158a9f1e0a1cb43788543152e15a67138f388a87171c0018a35117212046ab803f09a224e40c081991f8910ae7d18a9d0a5e37121b2c00313320d9454d812f153e16fc26787fb000628d445c8a9d046a14bc34b8d93055e10aa267ca9b000628d445c84dd09be2a5c54e8ac5046a10862978e8d1fe10d96291848922b61d240ba82cd1ef22a7c174c003146a3c14396868d05d22664097915b038237ec4f742e98b9a3c1439686f10e3e06040c88a9705c23ce454d42e185d22a7445c8a9f152e3c1439686f10e6619941b2893905c2139c87d8a351e0a1cb44f7829f196d0b862f28f050e5a1bc4399866506ca24e429387ed0e92432c1704365973a06146e18a9b1532147c00185c7132628d40cc908685d32a7c45c8a970aae030c2758f050e661884174852b0a6214bc54c8a9b0912171c26884cf03320b343a48523127208bc0c28f1e85d3144c2ae82350327000c51a418b8b4609a20b8c965045a23a208fc50f1f3903c621d825e81a3064c0c58028818f01cc292835b05d2120c3868dab06ca3be416d80c70c1e0dc43d6854318de37dc08f8c28818f1494174870d1b560d6c77c836509061eb41ba8c6f017a03440b68db1018e033408340d18a4a0ba41ad870d1df2120c3d685e5086a03442b4911081a3034429282e90e1a01cc16d8f651d31034629282e90e1a0b6c1ad85e5090636ac77c87ad07120d9463780d11c96214421a81710b96102c07843cb9afa22a2078c18d01e105c629282e91b56063429282e909061c341ad8ef90f5a0b6c21a80731d2903462d2817101a236c2174cf871fae0ba21b2c70d1b56011403982db09061bb439490bf06ca10841e58e1a8e53183c2a1888488430d6c3868ef90a4a120c3d68bc70e1a149424187ad0bca10842b4870d00e6120c29284311eca038a376c70d0842179437685698ad238ba376c09f1b56120c29284310d83064460143578a4a08e474384ac869f01a41078356809f013c035834f1db51a5e2978dd28bd335fc1ed44798ba6370222fcb2f1386067c47543ad8b161e5423c436d8dda17a460143698a3a17fa1aac11b17790ae61588c1a82ef17042f0413186da34ac0bb840d026105de45d81771172170420286970bbd04c609882b906d20db472a84e106a90db64628f050e6e19b4892800311510da61b484e91a550da646188bf1a4e377c45c85311a5a301c69283bb1a521b0469042b99a4e0ae41d688c50b7e0da21aac8cd05f6348a15ccddf01f20d5415c40f981f2258a1aac0031116377c46285ad115204bc366889a865f182427241778772118c1b68d2d06aa))) (q (q (ReplayFast.packedGroup 6 0x14cc6b2827f03590036040802f19c6053c6ad8031000e357c0948cff00de31ac09981611aba3abc0064161840a02e41ae83cf0a0200843888d58826700bc088406f825233fc0178ce3017204cc6a8820f1ab2359c0b1806f00da3292099c12919fe05146a9802f19c604cc0f98cb4828b02e4103820b1ab235446b3807102c504a60178ce3028a05840948c6a82c339243168ec90caa0204102802f19c6053c6ad80310256051c05c805900ba485c7578d6506ba09fc1bd846302c20aec11486151aa509fe2ba85651025053e017814f19c504ae095823b805e04a4088414fa3de04cc65a412985ba04a2095c12b1ac502ae05580af125a32d2095c0b92229001e68e802b0172001c16684030dc900ae0178ce302560e5465a8329029e358c0198c6b005602bc68e414f884e1da40129126805700ac6af405b805e338c0a7812a805702e41ad837508c635840178ce318d600ac13f805b0c5218b4353861d0476356c191839d05a508ee1ad802f05b6388c7eb8bc7074208ec73787ad09060bea1d0c0b922cd09fe1ad8c6b005e02e41d08e23178e09fc8b343a188c635840178ce30056356c191839d00ba18a431686a70c3a0b4e16983f91aba0ee4166427f85b608ec73787ad05f6128c6a3400d801a017211dcc6b04fe34e405c85570aea15946a98c631ace02c4105802d0c5e1a04769823b196a076c60c427f81722fbc253827f06de183c2b687010bf909fe2538045005e0bec8c0827f1702430c1d0470186ea10dc17d45db805e338c1dc83cf22d233fa2b7c14519fd001e0038c6b072a04a60198cb4800f04a46ae802f19c601640038629026632d488991ef084e3abc6b180090e89001e057802f19c600ac02c835b0172485c02e8eaf06ee0b6c6b280070aea318a094c02f0252338a1d5c4111c450e5668e82dd805e176a139c3bb07861e446b0412b82523472092c5971c0100be05c8701196a00bc67f8d1d02561d0c686402f81d200bc3dd8c6a805f1e8c01781250fda32d413982dd005e100c16641258f02356a017c2dd08e611bc68e802f1ab6010c8f783ab196a43b472c8fdd00420e54092856e805f0b7468e846f1ac6041463580af1aba0c7c017805d0e5218a2409cd670416354a3f9c33d19691fb605c87008f47016408742dd85ba356c05c8701196a02e419e8efd0e0e37dc6af43a189d6359216ec0b900861fb46ae82dd074235843f98d6307761e8a3f9c3a105ba42fc0ab89628743039416e840f05f60dcc2708d6485bb1fb407280b921da0b7483983a10b2e359426182668f2f13a427385750f2d1e8e0c983210f451fb602180e50da51eee05c92408f4738c46354129825234323cbc4a718c51e460818cfe8f030eac16c90ec8e8b1d0c67f40b99a3a02e465a813319c6023409587911a191ca6004810119fd176e0998ce28adf04ac6864491a4863f9a22bc5a90a26163a22ac66d1e01110e2dd85311e410d567ee8242867716e4600420984121a520f5c5bf0bb5073e0c88d42814f029c515416b86563b82053c1cf0d36029c4bb816b09222d42053c1cf0d32380c34d8675014e23f40018a7b053e0614116851d00ee2d1c88d81eb0af607040e1860323422d3a0b5c1cf0d32380c053818102d610ec38f9058839f23f40018a7b053e1a5478091f712ee2d440e78b3c814f23f40018a7b053e029c4bb8695045a1a6c33a833a814f000c53d829f10ce15bc29381cf167a057c8fb82e10d361a64589868d1c061ca4597816b0876115422b90590c0a029c2c38297038243340fe416b800629ec0ed8557039e2cf40b58113053e47dc34d8729165e057c1708b130f7631bc2fc8af306aa32dc2d582b1168e45ec12d8edd09062d3a0b5d1f70d32380c34d868d23da0c0c2c0858702d626748f8860509de110c3cb4729887e046c814456f91fa000c53d829f16a23c0434d8491892248345a34491800629ec14f88fd16a23c0434d88ef15e614543754355800629ec1aa829f14550d56293835518962bcc2f381cf0ade12441c785ab00062cf453d815f1f1a143c28c8b4f168e120c84b89d10b721b34515456f967a000c53d815f1a610d560e78b3d000629ec597843f14560a7c08d91f720521a6a0e7c60f0a4e1d14515852700060d54112855703b629ec2a682b10dc60ad45978729091a046c113901f150a2c4c0e7909e86ab183c2b78af3086e28ac2a68c8f06aa2cba2b7c39b0f02149c2b78b470aca064454a456f873616a40018a7b054e1e042958c850a3215bc66d43559e560d523c0c60f0a4e1d163a285790e930dc42738b710e021d343bc47459456000c53d82270a9a2cbc2ab81db0e511cc660d85fc8e533c6434c8e030d361b5c346829f02360c0c8f685810b1a161c0b5917b1e4238343cb421f8b52087a261c4a705f5088e261822318291bb656f82ef15550d7e1af87448d5304ac6654697996a331c6279091198917c600182b0893744445cd8e2b208505de2028176831703940c5849a8abb145c7fd42e79b561c340228521031a345417341ad8aba06b45648003046e29022aec7a3035a2b240a8851d1289152e0ba9110874f111c0c941ad800629041d38ab302be06b455d85a90a320c32286c40517a617c473e871f04b6406c81186a8874f103430581ad1caa177c1a2c5bf09c906b60d685c3068a2edc2028e6b1fa6) (ReplayFast.packedGroup 6 0x542ba802b052a01ec3b784db09c2052464c8c930dfa059425a84f118e2307c067800e82cb32545988af7082a0bbc3598c5d1a7a2c0474f83e307bd02c60588c61016631d2058c0b1015e347a0a6c14d06a20d646f1414d9bc20d4c6f5414b9ada3a3c6e740cd828e052c0a68d091a5e33f406690b680f700fc00a84a702ca3ad403d416580560a52067c159002a129c64683711f1e0cf4628407b998e36b419e8da2802b0054067859100f5033e00a80cf183601ea067c52502f612a400a840902ca0bf42558b7b0806056408c85a51c72033a0bdc0150b3201ee292805e802b149400a807a82cb42e42554015802e004400a819512f2328c255407b82b20dc403d810f1d3e34443548d2a82b305641b88eca82b338940bd8356829305240b2802b02b2306c26d848d0a4a183c13f8575029105960b28b94829305945ca81dd02b2306c0a482c905a507760a4802b0a4a183c2bc8d57091905260a481dd08de0b420eec14909c2000c0b2802b0a4a183c3ad8b95091a15e20a4c02b03ba3f54001816505ba183c2c4814909b6029c2da8b9502b21234237846d186a10a20a4c1652066000c3ad81490a4a183c2bc86f308da1cc20eec2dd20bd05ee01a8ca282cb00ac19c84530a4a183c1b8846d02f615942ba816508e105ee292817b0b3211c20bdc3710a4a12ac765811908e10526658802b06720c2c10780030022022471882dd0a4a183c125814902f6077413fc57908da15c20a4c06d0042004426d8fbb029209fc17e8c9b025d0c2e04b809308c10b7616e8097011214ac01583390a4a183c185857908da05942b8430b8006460a169c46d0c1e367475641658a4a166433e8c1b06ae05640b282d303450b76001860f0a4a11b416e81590e610b763078525110a11b416e82210e610b76236836f08c23a04292860f05b70ac439842d38e622f5454241c38386079a166c5071e6109fe3ce886d0ea620fa11dc5930bb907163918e290389081e6cd8d97064231e20e2c2e5095906de24284ac82fb29fc534841714c105ee04a80970aa900ae01581950906149425684ab0dfe06da015ce2502f6081c270817d038a000c3078cdd049e45e4241854116ea1594888802b05ae00f460f823b007e0604782872d0e6e19b413f892312820ba4253818d05260b34119853b0b6e385c36383af208e24dc1c0839f06821a5a166c003057a248a13fc5a703823e6211dc0a7128e290c03b822d197a33042598cb2843b147429b41c5840e1384307817b19ba1d220bec17d08e646e20bec60f03ea05ec3078cdd0056120c2a082d7086605f48888b9b1c46104c10e84830a4a1b04256417d886e10cc0bd860f19ba00ac241854105ae07148d991ef02f9081e0bd852506e2120c25491b9086610dc3a68e2302fb0bf45b8848e82f715d40bd8525090612a42f2860f108a1eb20bdc4830a4a10b45cd8567180a36aa015c23b0472083c29285e50c1e081c11d8191090645e443c800302fa05bc15880c7094e100c0158413049d00ae29285e504760644241917910f2183c10388db02de000c15880c7031a05ec20182b1005609ce88c8c788477100c2418525095a12ac2b281b70866424c1ec420f89c243c20cdc60f057616b409785d10e5a066c0a8803f0d8e136c3c78ec3031a0654287851d075e43344a88fe912b1082628f831b2221081e7c48cdc83e70e3445f41d58a6a24020b1c4890fd505862d48e450c36336c0c086591c6d053e5bf8f9f17b105267dd8e87023105168bc918709a504ce03b8b7e8257170c2f041299e0a1cdc33685ed0ab20a4a052c30b09663a9c357405b8c122f4a006c00d11fd013e61d86708097013c02580031492167c573805b1296012c49880a515c1040e28990f301731a6c78040879146001a025c00300950206675821b22020114369404b810e2b9c027854315c602e4570805b1296020402540b980b6252c0c8808715ce013c055c7830b262052043c9ab009e016c4a580ab15c214a40c8821b010d02ae52480a5919608d428985a922aa27fa045c50b0e31021e57190ad101d02064d58db7215a001a027cae90006292402d894b0102013c0a4408182a22b8202dc05b0006292202dc05b15c216a428e8fb51195016e80e805b135627fc15285b91e42189c29581c103864444572405b80b627fa037c08b1c21016e02d8ae704620aec0ed824d181611d202dc05b11960a944118fa315c22b8c02ec47b0781016e57482091195012e52489ff053e012c573881b08ad013e14f89fe80971c7c52489ab0a4e16a428c86b113fd00c6152822d1e4100be0c8824c801b14c429788f8801325e413440079a3a053c6ad80071abe1fcc11d8009029e04ac0a380071abe00bc671800d1aba02ac02780311d9201ba006c23b0012001c6af812b06a2051c03580b901020f3c2ed8cff1c92012c0068086806300240178ce3029e356c018812b028e001c6af80ab009e3b5c778805d03aa016c63540818a02005c03d406f9d5e040c139856e801b02bc4964009817200341dc800918d6016c6568d5c80b709cc095400980b2053c05c80091d5e35941ae827f06ed00260a78059001a0ee4102802f1ab604ac05c80091aba0d742808021014a016c0834009805e338c018808100ba18a410280071abe0d443a38009096233fc0a28d5300de15ac1b0406f9ace)) (q (ReplayFast.packedGroup 6 0xa7c0cd8ab90a5e1f9c802419b833610dc77380b11179066e291875882fb08246d54159a09a2722096c57b1e41048e08d8e650605047e26d82aa821b16ec29887fc81d3122426e85bf222210bc26840e79f32039c7cb40d395023cfc5a1409d83b621cc0ed82a51e622432045c1ad058a22a2037c2a9043901260378a23011628840248003007e064448c892b20fd022e44f806f1446034c84289f3011628742d785cf0e561b44399863f0e5a1b1c025809d140e103c3df830703ae0c9c07480d500b2043204ec06f1446034c842808b143a16bc2e7872b0d06047c0378a2301160124866803e8117034c0378a23210a012c02487b71f760bb42ea90f90e5a281c36384390006179c44f8e6d02b101be024806f09c2022c50e88230259022e258804900de13844f98f59140e45041838db280df066c50e8a210246246428b889f045e0274069804b0b5601240be800313c224ac045891b00de287a0bec003113e288448c822f02f9066e510889f02462464117804909ba000c0bec24d1b19053626e8d568247066c510889f046a0aec04e81231cd234fa091c191009102760c0800313c20a9c44f817d1446034c02585ab0092027428485250e3e28840a68122813b05f451180490376138404e41bb9d12012204ec00313c2288444f8235009205f4511809d0436071450e82a7037627cc045849f143e116c0ea8d87060e101450341d5800639a20e2ca1d13c2227c6de84e1144214c411a8dbf1726362204ec0d3009627cc1f38a070e3e02720ddc0490436287474284af143e022e069804b0b560124270889f144208d4296808a82fb00fc02440d382fa288c0698049000605444f08721123105f61b980490c12138429291e521ba208c0a4817c8337000c4f040d39f02034a0b2c2350ac5034e0698a2307c6012444f816502fa0dca0b2d07902c9048e8188a1c81a70f8c4f983ef140e479c02483870f6e17d4069814b10c9034e024803f01a606340cd40d3886a0e1c012868701ba03cc0698597062a4472069c0250bea034c2d2842302460f7c0508e4a83371edc7848fbc8297039430983b28093286c2d4800313c201245118f050e5e0a9c28c85368093227c0018a1b13e606ec0cd814b009602742a18a07009228720a5c14d0295066e44f80030336150c0a641bb8b86062c4f98a1b0096000c4f087b7054e06c450383e70b3e1f5451041b1976e14341978176813b227c00181b114360274511840502ee016c0a684e4813b261402585b3210a02720d8c00313c2227c0d88a2302a2421448c892b13a506c64f0889f02ca101450e8d0719ce28820cdc17d0296227a0bec17d143628744c2889f13e63b3c37786372386477c503417d8c1228744c284e10a4a47944f9890b140e0c1c44f91571add05360b28a1b13c20a9c0a6417b8c12137c28f853f1d6e36e42bc416589ba04b46ab8919049a278411682b11b2105664f08985144616cc0ac8a1b02a2393c48c4159823a288a0a6c9e1020628820a5ca21130a0cec50e412d8c1214947dd910105b205248f2812c82930b5479b412d8a4a020208fca231e0a1ccc3228a1d130a067c5118e0f1e0a287c39b866d023e12dc295800313c20ac4852891902a2489427381b11ad1047e38e8984819f2f9c1b640cd801e0dda05bc47d0d6d02c611a915480933d246ed8ece805713740f54015842602da007c525066200ac3b7800f007e012405880030322005482282cd033641ea00ac02b002a136c007803f0006063484f812e8163000c0c890708093003c001803f0322244c2d6804880f745ec39640498c2e003e00a84e10ede136c053802b001e0c140ac8149016201ec5988ac715ee0c1c17785ab162e012406780cd03462f8c86b8c5f07c60c841ef8e9f18910336015801509c2136c3b780a7016201ec067804915ee16ac56382ef16620e0c0668f5a819f000c2f1404980920054270802b0ede136c05380b100f62bdc56382ef16620e0c2f68fd5067e03341d186c50d9e380c329813d082a4162024c01509c200ac26d876f014e02c403d800f158e2bdc1778b31070601247ea80cd07461b1436a841d023628ba066c02b0ede03543bc81911fba47bc11f40498b562b1c17780cd18be012432b80030bc6186a066c6cb0c860d0a03dc50f00f62b7c46a822b136101ee287807b0dda0bbc19588c50492269a03dc0cf019a01ec4e140cd8a1e14d423f832b0199033e287853508fe0c4447580cd823e404c0668709025a3e52058c01509c2136c007876f029200ac00180b0819b0cac86b8bf5023d02c6053830501622b1c1838c45162d02c6053830508fe14d40588c4502f902c615380a7060a02c462286408163143c29a85b50b5632ba03dc5351c1e447c7b64049863a0d0a016cac70dfa3a92007c00f002a136c0ac85252282071439184a10722046402f8111021e09948ca400f802a0524015800f069a3ba42b2814c801f00542b280150aea361c007802b052a01ec00a84db09c205240168de1062206ec0dc814b1a9500b60078159002a15d4058802b052a1dbc270807b09b6029c0a480cd019e378c0168d6b03720752016c049183e360490a8ef1005a35247478dca819f029c37e8311037606e40b2853516622bdc17780ce82cb35346b88e8f1ba1033e20a84471602100c1ef8e9f1a2e129c685400f82b2) (ReplayFast.packedGroup 6 0x28207fc0ff017a47141bb40a187fe2e941c382d302ae02845d29135178e381c7c082cd184d028605080f707be0bac1ed4157978e2e947108e4d05aa055c40142d59c422f1c5d2913505a63e04703845d0bae309a169c0e523de26ea166ce93138e0ac45d4874d17aa2262164c1191d1638c20e5c4e303950b1645a815f11e50ab645a899d11e5098e1c9826310c604642664295894e2fea13fc519087909ee094851313b21dcc51b41ff8aca0d820f7cb0f123e2ca2028c4eb09ce14fc028407b84fe006e03d83e9003607bc4cb8a0083df006c01c818100f616c45ff401b83fe0a5401c81810036089c03d83e90556169c5758de503de45c457641ff80f616c41f482ab0b4e174439681ff07ba20d457541ff825e09ec03d83e9149e0a9c28c839680f7000c097825b00f60ab45698f0503fe1cb2156c07b000609ec097407b80060aac2d383dd16163c14153807a85570aac15683f503250ab61558295001e12fc79882a902a22522155c2ab1bca0fa4156815121bd0ab614a800f097e0e5a155c295001e12fc15583e902a2254c1548396855700e40c0800f0b4e0544005895b03de089c00d8552852b20cc13fc0e5003239f4097427b9e0a1cb4378856884cb0e9c555424f98163872108c081035a08bc7fe40a584220292124c29f0d6908fe2d487ee846f118c115c55706e508761f590ce842716fc24d420f97120d1470042099f4605ea0bec5a90d7d031e0be8b9b0c220ac406341ff8a321bc417a838b1e21070e11a81cc81fb144c1788c7681f314440e1409d821a22ac43d8925049a3e7c1b98239146614842f28077189a32ec191805f197d002e04e88f1035a000c45980f901aa039446983f10ce60bbc00540f981f2240c04e88f1000622cc0af82a7035a09bc13485970316234c2d583f1013a23c48608bd7110e06444b640fb81f6120443c40f981f2000c45940f9813a23c407c83f7010103e604e88f10baa1cdc33691f8813b000c07c88b301fa240c2d3811d11ea00fc0a88181110e02740f740fd81fa2292018c5b9006107ae8968490829f0a940a741dd8b721b320ebc29f0db907562cd8eaa839b14542b141c58a3a46220a7c51716b504c62858870821b011418040fd81fa23a408d8ddf203e237207ec36711a616ac00188b301f20a9c07e8903023a23d401f8191110e02744398e1c81fb0d9c46985ab000622cc21985e7054e182c2068bdd0bd6177c5c48509094a06042df853711ea3eac47d40f981f242ac4818f050e6e19b43958e030e5e169c13d88dd000622cc3ba8771114a426c1498e7f1e32056c0ae844d041601bc70c40f991d2229408d901f11ba100c07c40138c16377c20690ab08ee192471289630026055c07e40e998661d3c24a90f6811710146cd40818102222c045871e8103000c45481311176057c07485b9021a22dc0a781930b820ff41c38081079644944ce843b0d3a16042f4414f826222ec00188a9055a35f2086c003115204c445d815f0b560c34040c003115209c409888bb02be0a9c04580e9021a06b43568513010204a2086c0e90a1e1464086413181d21034305808b0bd504364608b2b0251022e045810d02621464094413181d2064427088770a2e06b2086c131000622a4074815f171222ea045c00311520604074808b0c1204340a788bb038a39ec44583cb061a0ab42d481931a0e04a20e2c8bb000622a415380e907c607140c982ad1ca235f42d4888b104604a20e2c40501d1053e074814f0a8622fa0a7c00f0252000c45482a70ea1043615380e902be22ec007840d02520b443a888be8117000c45480e9035a022c0af88bb215610344458b891c0216542cb85930b7e38d445f8191021a21da045c0030302022c0c881290b52000c18688a8811721dc03b808b049a053c0f740e9918a000c45480e91182143c11b40e9918a03a40c0803881d3071429180e9025223142d6800311523c1431e872d0e561a3470183ad113507164628003115203a4094851910ee0a9423341bba0822e6a074c8c502a2093a040c4dd0b7e020410d85f70bb902060dd80e90a4a402c04040e9911616e40d680e900060644454808b1d4221da074c5bf09021374295852f09a223046ea81cd01d1052626e85251f76052417b808083770ba444585bf09ba000c0c887fb1152022c43b8425054a3c8c30582ac83631a343ca419b956a27f4521815f05c104a64fa81290aae1fc43fa8003117a28ec14f819b157a169c2d685d105261d2c18787370e5e14ac1ac8147038a19b43078f19214a089c1198229127e3bfc29386310af2139c29b84b10a1e14f20cdc1290a86000c51d819b0362267c0948527053e22f455b904f0e1e1a1433f82270d1a1a746fd8f8b03823ad40ff41b18b3e04a20cdc003147622f449f86950d361a7434c868d0cfe380c0d8819b133d06c609482571bf6397464f81c1156e341455c419b825218248558bb7155a3afc0c94129837606b44fa829f03362af40948f308337066c0d889f5035a14540ea41b1833627d43fb8aad038a0b840d88192833727d40a9899f0f8e075c55b85bf03ba2ab40cd860b0bb9077614f8d7d133a057c46786dd1dcd075e0d68ce7117907565e290ab157907160af8aac8377000c51d419b835a0aec0cd893f04623c6434e872f1e0a2af412690ab057647720cdc1ad09d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac863844f0cd21f4c3ab8ebf1ce61f3c21d85c1071e10141eb805b09fe0442031c0030056004c3bf82a9017242ac3eb8761046e1f842a1882300c601743ec4013805602e403380690122004c3bd90ab0f1622743258eef02170c0c3be40138056024405c80670216057c3c58ddf00261e1c219901f0f11042e048802b00ce1a2c3be4091854e00ac05c806500d2045c090812502be1dac085864f016a053c005800f0122055c0f6410b81721034153802b0006019c032813d01aa044408582b117221d0c6554125854e019c032813b0ca21a848924121854e019c03281210276194435082c0824304840c0822d022e02e4034815f024a059c313804882cf02e409081578302048a092c7a50247182c20685ea824308b4153806500d225fc0f24117854e019403481210462045c0a741219c4e0a9c05c806500d20484005822d03ca19e432890ab2275048605c82a700ca01a44118fa300c6048428d847b0df21262090c06500d21db411681e5022f02d434f82bc81db0494134402b824200ac08b80ed009620b400187d70172019c0358069081601241818123203e1a3c1bf85850b1a208433f8f150b823e0421d83db1a9e1e92076c00307360a82015c1170172000c033806b02ae003c07687d30fc200ac3ae865d0eaa053462d80628057003c00187e1022e1f4c05c860b00ce1f2c0bc840704fa00ac15740ed817203b40ab800f00ce01ac0328069054e059c103829b0606048c349868d06fe194434d813d01aa430c40c8f010ec90a6e05c860b0c3e10dc3d8420782ce0a9c007800300ce01ac2d5875d0dbe1b54334921105b1059e153800f022e019c034883b0ece059c40685ab24223bbc14d4167822e003c41d80b90c16101c0158ce700c5055e076811702ae20bc00181170fa60a9c05c860b0c3e10dc15c880c82af03b405c860b00d601a40b38157040e187c21b88110706048c3dc4207854e01ac03285a90a320ae430d86570692187c17884370fd1055e001806700d601943ec81790a321d7417a81570db5059e05c860b0006019c0358065083e1b6c321861f086e059c3ec86d90f95059e033806b083e19743aa8447070a01a40918e7321561e7a076c0b90c16045c033806b00d2059c384865d01da081c14e875d083e05e4153850f174105e605c860b00061f2c0bc87ce853b045c001806b00d21f4c41782a71a81081e08b81670e12195c0078207142e20ea103c00f022e02e430581670e12197407687030e2a1c2c33486390006019c035875d083a15fc103840700560b641928062840f1f2c40c82a70a16163a0b3c0b90c16045c033806b00d2059c07684f709f6081c031800f005620ec203875d103103b6033806b106e1d7420f841b102e03b4413420780ce01ac03484f7174613ec7fa882f00c61d742df84df1cbe20420b3c0b900d601a432e8167040e13dc27d8ff50a86018a103c0030fba215415385a90a32186a0b3c6df0cd2000c033806902ce02e4035806909f6081a090c00302420a8c15387aa840f05340314121822e000c033806b00ca04843e98b850dbe194c09e80d51cfa1e8422787aa8243000c08b889d040e192a08bc1210006045c3f08a170a2a1ae43218eef0f56019c03482a3053a160429c41178006048408b85230172182462587cb0f560a8c15c90610fb10ae603580650a320bd45e481578c860d22090c12100ce01a4153889d0c96194c777830303ce1ee409081170172019c034889d0c963bbc181815720c21f020f3c5a90e79055e090889d0572193a0a5c5a91e79048608b85230172055c001812102f61f5a090c1170a4602e40ab812102f60122090c11700ce01a4181812100ce01a4181868d0d360a7c08b85230172055c0a5817b8c16463a0a5cf010ed504863498651053e148c05c815700ce01940f381210a9a1dac09e80d51cfa1e940bd880500c504868c78848822f000c03380690242045c3de87dd10d20c0c3498651113a153442341178242000c033806905a60b6416a811702961eaa08bc50f022d0b6603380690f820c0c3f042d580ce01a416a83030a9a1f5a16ac54d00910b4e090806b00d21a4434986470ca22e8c27d80630172000c0a687d910b222742a6884282430484001806700d21ef43ee83030d220ae63218a1683cf18243058848822f01ac03482a7113a193c3298647057102e608b886f00061f8c15387c305a61a3405c8776822f000c3f18117109a22743258eef05a9045e00187e3022e20f4007885b00d215343bb879b030a146c0f341178c1e045c36f866905ab0b4c3e1411780ce01ac3ae841b083a207421d8385022e20a2169c0030fc60b36033806906050ae627c857d0bdd0abe29880628543019c03580690fae20b4024804b1ece0c0a103c06700d23bbc10387d305370c0c3da42078daa019c0358b8482cf1ef418187dc82af3cac265414b85460a6a090c06b00ca01a45b18b9709ed03fe4df86e081bb0a7c6fd90fd1e02196a04cc0dd0032026206ec1db0241026600180dd054a124c15085ad013103762d6851b1c2d00b60b38e2122a2028417b802d01ba03468bc852901a21e4c014402d855e3e041fd80a102ce188c15c812f001e38841c380ff02963dac0ab80a7040e00b20a5c529070e38a443282ff02950abe0508f81057214a423841578bae0abc1bb40a181ca) (ReplayFast.packedGroup 6 0x1840c28d3f133646c400180450dc600ac08c84c5003e170c013825b05060554388800716ce08946b9816900da01ec25d8f6e80f7363c1388d8704c202945e682cf1b0901b62e5802680c3000c02286e3098a0014021801f0252170c040825b04e2248c48a806d0302266c0308f190d361a7437886631e7206f40cc828f02aa1c445b38205044a35cc6c781c702d219ac77981a70d4a12c418b8d8680db001419b883880c30014001805f8b3e0842022c0430b86096c403828a803f000c00f801100da461c3c2824b032e078a021c0050006208c12682110086461c6c14043800a000c4118211049a303407d800310460934002821104b6099c01385c3000a096c0ca818d0942000485584590ba6362a019c005025216a475e800316ea060404084671299009e12d826704b609a406d80411f0200cc0028043035a009c0958081000630946de80450312017c6c682350f92290c40f85450349017e10a8f568067010c013812b000a020412d8003219a00cc022818f032209a407080db00c2049c29188db2412418a022c24d04223632021c005008643340c9802702563e040198dbd1506003c07a80e122821bfc6d98b9507763702021cf8104b609a42e38027025630940198dbd008606240c88ea9238e453c6d4912b00f61352021c0271b7a00cc612825b04d2036c0208f810256171c0c080050102096c0018045061203ac027852509020aac25490250085013e5218ac7128e03e44fe4027804e4614001804f015208e408c816d0112096c1348f810082036c080828d230e00247e185451f76103c075852700bd009e02780a9012a103401340a984b6272a04ac239023202240b6804f000a096c00182691f023aa402080db02020a348c3800912f2042c6ff8fc30a8a0b8c0548193000a06b404080031dca13148a4870d02520a04046c10304f5022607f804f809e096c13485c70b8617242c980050102000c08280e50202418c2078289042e022412681f9032207c40e540898b8e170c2e48005001e183c070847303e9013e1428d9e808b418c5f0828a804f001412d85c30bc217742fc8e7d008205dc06d81010dc20a3c0d4804f0fbe11e2012d0d90a6a0b040af8ab0802f0014040800313ee28f434a8940800b009c0128017058e001408c871f1cfa011408080db01ca010412d8095011e028c8fe837b076a224c866840e808b04040728041000601148c386e306be0ad41bc889320b6103c6bd816d0195011614492311829009e73e8025002e0b1c00284730232009c2b88044804f42ac38f804101b6009400b82c7000a0404044811900be041c04684a516ae009a046c4eb008902261638119000602240468371020e11446ff4107858e009400b84e900890336273800f09d101166d491031b65009638f80cd004a005c12d8045245a046473e80e502021bd42e185c709ce0482066c02504b6061c012801704b6000c08c8107019a0b7c2e182690e3e04041db81219b66320c1908dbc819b000c066410784b6171c16f80cc8087129c0218c28819b1c7c4f684a70087461c6cf40359e8e06ba012c003004a1b8c2628f8105f6009e0668374804b00942e385c304b6099c1db8d9e804b48bc12d80030dc600ac083811901ca010c3924017806a0b9400b825b0042009c0908c1b0a8a009417183b52281048601a82e505c6005c0128021004e096c00182c90a8a0ed426282d681b303642408196806b048467987230a020b1c08c803504b613245dc83c712c5048667987230a020b1c08c80350006461c131825b1f4a0f440908e7504cd04860019218806b096c5d68035051503ee07d871e801316842458008822f45640534111849a33445c98111022e0944786411781920644294826f06aa00ea088c111227a062469b4111831e3042074c2570b5216e41c084411d7e0f9407485bc821705b4020800081db08e409140c9831603943ed4023a1ea008c0ec409b915e21f44944091a3362e02035c19f010d00ce05e8032806b0f4426640339c6200d4019923919d901a64b8800f21cd019e2d585ee80cb000c050402b9d9609aa009c0130e5a026a009c091002601940a880ed019203940c0868d00d21b5c378802b0576019c03580a10a321ecc24e841f05da1ba43da40c98072004a032c10b0d1a01a433a802b00ca03b43be8ebb0ebd01a6015806700d20322085c6750056004c0328069007e0604076877d21121d7a076c68d059a00aa048c0130056169c048811101da00fc3c682a506d103b60338675030203b4346802b00d2042a088c0670d1a00ac009806902a20322076c02b00ca01a41529144812319dc048868d0056019c03483030f61032618187b88173142c2ff409b9e0a004a048c06b00ca1b62015c0030055018e2e380c9219600a2015c01300ca01a401587e101221dfc28b8761045e3c14396867503d206040c280628123004c01587e10f5605443ec85131789018e01f87d88057004c01587d7001e1f6428c8bc50f5500ae00980630efe00ac3e583f30026054404d87d880c7004c01c81810b4e01a47cc402b802605447c0811d0fb1004e009800300c61e84015877f00ce02443258eef212a1eaa048c0030056004c3bf82a900ce019404887d70172035409e40b981da02e2048c003002602e403187a100561dfc154806700ca01a4231813d01aa)) (q (ReplayFast.packedGroup 6 0xc414f89fc806300040a98031035a000c5218001134e0204780869b0d1a16e411a8f210a563ea45639111038237ec4fe4031901200c44a385270002013c0a9403180622aac00180010102290c4d381531fda003c21f8ab4806301444a380030002020452189a7045a00c4852852b0d361a344fe81530c4e46740e09111158d01462938809000615345218ab5054e47e434d8cb70252013e019804e803b0fd400e404fa1a606441e984ab090a25e2022c5cf0e6a197c02780451211013e0cf8f5d04da25aa013c027025e0a4c29580c6808b0fdc33940418006167c022804109c23ab45ed8d9e808b010427086090a4a15e442b80830292003c06487051985010630480330476073c019c191000200ca01cca6f0d46156c53040338a52003c26d804100660df401c40418e0e06ca01cc4e109b600cc01c80070f2e00fc00784e109b6056400185290102225c45a88c7058a3edc21f805508be0fc412e850311a900e68f7803383f612141218cb112f21de2010c033006a2c242948825032200e43a080210c2602ea01cc035161200cc0a880a711b20644294800306aa2dbc78680ab02220df463140358a3200044dc8033006a2c4429385a900720cc457e8b0d141500e60018a5b0b522674581403591b2000c52d85130b5202c4505403392ae000c52d88d9214a1a6c4ab800314b600cc58482a51f6500ce0018a5b12ae0a94019800f162208c428b824d0006093c52d403392ae00cc05385ad175623640018a5b0d2a282a019c95711b2000c52d8b0302be0b0434d80c915a216ac759402b800200a60128a4d131a01ac45540258056292c0148024805700a452981510052294c011898d0b6629442e887330c4204bc2448925007e02744558fff0302157478f852b033206ea014c02900460dca014c02314a200a45258513047e2634015852b22ba276a015c029149600ac527803300462944289823f0b7e263426789db08022c3452340338052292c455802314a228cc492887b030a03f2015c02314a228cc23e852f0e2d00a60118a51131a16e40148131149d00a626e85bf0f9a1484386802903d60b9c66740298902152c2684025823a294a011c02314a6009448b8a891e6100960118a53005206040124029804600e4529402580520544525402380462934455859f004900a60118a4d005200cc23d85ed09321bbc341802a8067008c526847b04fd00ae4c689db209e22aa014c0290b3e294a014c02307522932012c06b1319008e2a180010046292c7f281811f760bb45298151124a120429285a701ce04ba011ca5300020472010c2f7036d007e29284ab001e0acc2b9401d87ee012a00dc1850302241c001898b23b209542d0898119ce0a7c0d685270036070414b866903cd006e2da81fd044e3c8429585350f52268a009c0131f7d005e00981148023004c77a400980261862002c0131dfd000612d82672262007c0b6802704460014015819300120204001800109ce30740d78c1f019a064425284a1011e10c40cd80791e0a1cdc3368045002e00940ef4001800a009c00f822302da004411c81190056096c2e384bd0b4a00045c08399004e007c11182390232096c2e380091dd6006c013873f173613aa00dc003003a007c0d58fd90b8e096c11c81191dd60014013822302da004425e85a5170200040c0802b0012429c010826912620354094801b04ca02b4563401b832616c400d8df3151a0adc55340218302066404080eb009e136c1088f1e803b171c12d801f047204647758005004e088c0b68011097a16945c08001030200ac0c9819900120204001801d01d6136c5cd8211037a013c33085b1185500762e3825b051a009c00f823902320a540d584c70962088c01580050ec6046474f802318f234846bb8d0f1b42365c6ca8143015e0d3a008c00300e2004400e802100e6461c014803522b618ac3ff402b803e0024013825b000600ac498871f09ce06240c78239097a04642a2918716d100ae73e801f000a096c0148b690e3e01040b68e8f05920362014c0810006461c3e48785049608b46c1401f9d02096c0138009005203347d285c70516055400f80050102000c5f084c50dc62d9c15a802b044a046463181d509fa014401940299cfa00140018193003e0024014819b007e16c42e881290e6e026433680459246010e49e91f7122900a60028003003e2dd406a81930012009c072840f021a2a0c6d285b7112a33241a08c2d00a61f1200fc009004e096c001826912621c7c02084e709d606242e38fa5051603148c382c90052207c393856509b1002612d85c3003e1c7c134804100860a2c1648003230e062414780c500521c9c0aa8931004e224c27280090d763de2021c01f0e3e08e408c80270446062412d8269008224c42e180050006010c2fb85f91ca618242ec82ff01be139425e842b0a8a00040318561010a11642e980ad0799010e002801f0e3e08e408c80430126096c13480410312009c04f8c15097a15140c985c30002000c2a181ad126204a42d480811dca0232021c5c304b6000c0218e9d0519010e2e189bf0bbd007e00f8027000615d4126401f800a000c02f8005008604a40408061030a000c02285c3004e096c1388d3f003e0a3c6808e8f0442088c25884c7056a3f646c78d870282362c1e180ee803f010c00281290102) (ReplayFast.packedGroup 6 0x13608f804d07ea3c1439586830e5a1b1c39785a705de0e7c2c6806f10ea0fb4497404d920a091c4c1402980220544001801b001e37c400e907b0a3a47e443f4011823a00a4001804d00c604bc008805f0f4e057c14989c50a56039487592250b460242031c04d00063c1439b866d00220a1c448404d800600444c840298006006c0088991135a0a9c78283f520f61cb428486c700be057c4e28029139a0cc4026405f802216b44c882a716b901367f18012808714840f58042808f0bc400d40358a5614c408b40298b4e1cb439587370bfe380c33685592005004e00d8047006a00a4594800314d200044e180130b7223ac17885a90a32079c70e8cdb1c8a18942c588d0806b006c0148013009a0f8c02f83e707e2018c01a8afb1bbe2c6a031c8d71bbe238201ac00100c6150c02d8035010e067c4d9406380360bcc1078b1f0a26058202fc0c900060004014801311922b6401585a900be150c56e85131e4d01360648003000200a40268ad90056017c2d485bf0a86380456e88810095017e46489a900d62b6a026c01b009a004c28c8496809b000c00080290026298c026815f163610340768ddf17e6366a026c00314c600044de88e30b560c34892869b0d3a1a64346867f1c063db450890c7209e017c5914029809a20040268cb10a52011c0148063009e2cca031c00100520134020814d00162cb403589c080530134023801300360004001851500c6232456f89a90052053411a844315b5018e009804d00c316ac17790491d8a089c03a8b70809b000c000804d008e018403189671bfa29a2030c24d12ca002c533817100c23ed4036c2b1181d018e0268003049a004c04d80631252247403b8bed03462dfa031c00301360134000801300c63c0434f86210399018e439888f0b722df4295852f0a62239c10988e4809b011c0098041001e259c4758b210002000c4e18a690b723fb485291e1088a1a6c34e866d0cfe19d43268967045a46d403b8eb300ce0d8c09f85810306030413c4047808e004c7984047809a004c02385ad1ec6018628e8964808f01344b08557008d017e0e085090a5613bc8ac8b24809b0544000811d137a000c0084047800600040098151009a003c78287370cda1cbc0a88046809b299c0b885511381011e023892923f2257a023c5a700dd004e15382a30006277a008c271023a004480089e304ae09c409785b31162310c5388f6314ea34140e08a190ba100460098271023a04bc2d985a70ba20a4c3a5872b0e6e1cbc341866d008e082c1ac84ed054e44940a380b3001246a429e40098c6a18c40048011009a09d2009c271025e1734258801300be089c030851f0c1e0a4c29584e70af10186138811d1096002c6218a2680bf09c408e85b30ba21cdc3368047a0020af2009c11d0b66174439b866d23f216cc2e887370cda1cac34187330c8a0a4c29d874b10820a9c89282bd02b6004c76488ed033e397413a858b04b2011c25c40058a9e39c41b583590a7a051c3188004808705d48ac403185de17b401883a50d961b1c32186e7069604dc23540318bda04d409c846b17620d2a012cd970036130c6ca831f047231e200dc0310086006c012860b081a177c2c885bf00be05ec552405f803600c4012860b081a177c2df8bb7032648d44fb40258002000c031812900c228e44c5805f00623b944ec806d032608dc07481ad004a102c168406d80da01c403089d91dca018c09485a9131616e402f8043006202040c289230a8606b4289814b0a7232bc33484f50a56431c0b18a3e80e30ac46a2406d80c2262c4ec8ee500c604a402f8181006201b40d68209201628fc709802a80db010c289814b02fa19a43a78f7f087a431c1968a3e80c7018451c8031008208dc0d640618102017c0188543035a08d415d91dd00be00c42a182bb1cd1017e00d8003147a017c09485a9155e14644ce405f8006006c557805f032611044d08d7d1479017e018805f0192006c018860d147a01040d68a8b0b56020411a851522aa27da02fcbb70061006e001808100be06b4000801b1bd2262a02fc0810036000c000898b13b2413c34280030062010409485a90a323b942ff401b810212c40008061025211ec00d818100be067c4c0829f04fd006e0008081096201ac15d80010562020400d8d4480c300c40208ce70359017e0008086808702040218529025200c42f985fb114206b429180030002017c0308235147e09044c54061808600c42f985fb114206b429180030002017c11a81b513b228fc4c5825706c9017e0008043006217cc2fd88a1035a14a4094805f0b52148c28480610a5e02c44fc4061a0324014389829f1c063db44c0405f806217cc2fd88a1035a148c0018509147e10844c54053830a24ea021c0530a3e020402f8003025216a45ba85090a72018431d8063008601b4116916d128501b64918a3f030a0f12031c0c90061018602f81290b52000c5ba85091c3a17bc4918a3f246e2762029c00300a5017e00185fb0be600c47e88053849a0844000800323b9010e49b822d005500c6021800316ea0004018815102a501460018001025d010e02180310002030a021c0310002000c021898b0b6605443378922808700c4040815100a206b40078f050e6e19b402140278006009a021d0a5008501460408f0508aa1cda018c0031486))) (q (q (ReplayFast.packedGroup 6 0x1a6c34e86750cfe17fc1b18581030209dc7f2810c80f7057c04840618006045400d8cb10a52200402780ed00f602140af802b00620182042cb07159a11945f5407b8a2a03b2034c0cd00f635f4024405780962674015405580b216f40354045843a006a00bc017008a200402a40458006005c02a80a10152002428c85a9018a01140608069015e478402b406980aa15340098773010901160048003018a011411a85190b520a9c70e40579f0202ea02ac08d0006031402a80c10462038415282bd0d3e18840b2804480ab01541f1808d002e000c0628069015e000405d8d7d00ae039a02ac003018a023403480af02be0152034c003018a0a94007800903ce199c101804480ab000c06282a500a9005e00b80df002e14240568069009e0412034c0e9002f01a404680c30b56000c0628017002602ac2a6899d015d02ae0228003018a030c2d580c101620212034c0c30b56021400180c5054a17fc34d86950089005e0618411002e039c03483830b561ebc0424069820a03a406f8509015a013a00bc01700d203d400780e080d3000c0628017011a0a9406185ab0bfe1a6c02286950109005e04280c30b56005c00080ba802f076c00180c5015601a412b85b9053e17fc2c78ee322aa09243428eef089611240598277041a37ea004c009002d00d600480348073002401c4069801201a208cc0092115045e00487c4822b0024162411180120ab2086c00902b1034e00480d2821700240a240a78012029a083c009136904160048970820700244b94101801248ca07fc009101503f6004882a81f700242bb40f98012151a07ac0091f3503c6004858881df002448640ed8012395a075c009242503a600490e681cf00247a640e380124152070c0091f91037e0048fd481b700247e040d980121e6206bc009109d03560048b18819f002450640cd801227aa065c00914dd031e0048a80818b002453f40c380122bda060c00916a502ee00489d4815f00245a040ad801221b2055c00910d502a60048b16814b00244ca409d801226c204dc00911e502660048954812b00244be4093801225ba048c00912690236004897a811300243ce408780122722042c009145d020e004892081030024518407b8012262203cc009140901d6004891080e700244eb40718012229a037c00912b901ae00488de80c70024444405f801222d202cc009112d014600488d4809b002457c404580122402021c389002500fe089917f0025005629181fd002a0802016c6e9002500a61e48012804f380c1d640258a321672010c3e70035005e00b800314ed005e0108017211e2ce46be8026802f0aec0108025002e28a2012c975004223dc51481ef0d2a18cc34d82812426446a010c2bb145200845878025167221841704025805200b447b89750d3608b48d5843b004a0e24577921304890096016869b0d1a19b4153825f022647b42c092130bdd0086514802512ea008459c81a1022600b434d868d212a009a010c2bb0041009615d8a2900522ce443091f70d3600fc122802515dd00fe5148029167247dc34e867f0d361a3447b857712e200fc6fc81c11a0a029c8278026807f095c01340298a9a00a4016cf1911ee08d434a8b4d0a9a25d2014c5e7169a0a7c42e869b0d3219b43468e0318b6029c0148b4b091200b4199857700ce2bbc1c486f7139e171c69d888322a2095458782990b6e044c0788604805b1cec58785b70c0a180c21d852b16be445c0338aee80531a64701869b0e061b0c7e685b706521cec58740278002273a00bc01303de29dc0168aef002e046c00084d505f60ac468986c919dd005e08d88f7246a0a7c06a80d71cfa273c2dc825721321064345868f0d1a112433f869b033a09e400b82bc804b075c7c089ce804329dc47b90a50d32380c34d868d0cda29dc15284630a3a019c2ff8aef0af6160430291ed08761aac847401da1b600740128a5f004e009452f801d0052150c0104029915a067c2588271010d009e2cf898e804b009452c85130aae16a400e87d10a7218847ef903117da337c52e80210fca14ac2df842b099d009600e80c9003a010452f802514ba14bc285802b0b562f243108027004205343f2855e804f02e43a7852f181100960128715003a010452f802903223e7c0138927049a1f9409940298a42086c1928020804f00740208a5f115a06040c88853124d009600e804114be145437580c900550076530800980020022008c0f307aa0f82004c011007e06340288151003a0024007856522221c1c0e840098022007402881510006173400d84e9001216b42e8872f1226169c8d44009984600fc0ca818d03a600a42588151049a13b42d6800b0ba21ccc39587370cca380c341866d004a009c114822d0466243c7398f6d224a0d6429e81470011009e2538181037e01640fb40258b5a174439781510b4e01bc499401d8022014400e80270e1a308c01f8195031a038c4188372803b0074008803f00a205442e68043004a13a2021c5210906033a012c01100a2010c001803f031a0654611802905620092014c521047a1304300401d809a014400881510006006c08f800f111a16b4782801d000e1cdc3368029214a0112026c0030b5a006c008815100560fd42e787330c421cb433b8051009a01440a8800300362474290848302a20bbc2a4817f1d05) (ReplayFast.packedGroup 6 0x2440498d7d00e900960058015003203fc07d8025001216a400280111eee035406780b100d5009600485a9003203fc07d85390c42009403881c3010100960028043003203fc07d80090b5203947c090ef015e00941f180b101a5005600c80ff01f600242d485ef0cd2031c0238001174e029400a80168017002c01480eb003203c400485a9000a004429c8643005600742db8f7700ee3b8c21d804700420ca41a4402b81d600242d48fb5003203c4002801100d600242d48fb5003200147bb804301ca43ac088402981d6006407880090b520014008809100de16dc4ce8ee303c2024a005c0eb003203c400485a9001602ec048400b8b5214e405a80190052002c06340298b5200645f8821f00bd002e101800a804b0014008805501350086021802880330064002c0030009004e049844100dd001601d80050026013406385ab054e008404082450bde14e434d86690c76009400b916d001214a40324025800a004c01d804d018e0a9c0108081048a1a6c3a785ab0a7218ec2f786690a460eb403291ad0011008601d80050026013406382a70b56002c0808e1c802b148c0668035218d004e009803b002a00ac028823500f200840588f190a561604140869b0362444200ac5ab0026001401d803301fe03342f785ff0cd21d3c01b80250302005401c402581fe033401d8005006e16ac2ff874f004a00e662d80a6804b004c2d5803b0bde19a429b867b002a06440128008802b122400280150382431c38f80a4806f16ac2ff871501de158a019c2a70b56004c276803b048a17bc342869b0e9e19a40008f0117e201c402c8c5b0b720372009c0170026001407c802180560a9c01d807900a208d409680b08027005c01d85ab0a5e004c01080ff01721c5480c807080430334009c017007616ac07f80b900ce2f243a786690c8e004c29786c31f9a05ac30385870b6e0ca421d8299007e0072009c01701fe02e43a7852f007602c43618fcd02d6181c2c385b7065210ec8f68113002601840354005800a00dc0048281006601e406680ff05ea00ec30d86590a72190c2ff869b00f247e4892804900421ce486b40338002001401b803301fe0a0401d800900722c3404e40398a7218ec2c78eef02360a642c591ac8067001401b8281007600840198056806f149c01c4033800a03fc019800905ea00dc0b98016806f0014019800901860bd401d80ff00ce19a468281c1052e162c66d4033832202ac2938032804300f43078085191d001601d804f01e2012c004828100a6001404882f5003f061402e8f97015a007a002c03b01e2012c14085390c76186c32c85ff0d36013c004805300c600944ce8093000a01bc0108f84800b002417a84d7014e036404485570106426c78c815d045206d401b91ad22da01d42c1858b0009018e2f786670bfe1a6c34a80b31d75014e04c80530055012e078804f0076003c03180990056045c025822d00e6057c5e5807d16f1018e027803b00f603c42d585ef0cd217fc34280630002029203dc00f01e216ac2ff869b00e6020c8fb809280e717fc34d86950582057c024406381e20334048904f233a431c05391ff002d013e02885ab0076017c03182a5020e04440078689001100ee02780fd01d6037c007851d010600ec03780030106024c2f28483012201ec04681dd00c2425c03a403b801e024c0018096806700cc869819100760f4a027c0b70a2a14242f680fb01d2000c06b80c5017e0ac403985b90906002c0c880151d0a0df40e090c70c4e1a3c33f804f21f902fe49880fa809f06d40dc8c64807300e402740b78a32143c0048017032202ae0198daa812f024403d82e0811b026404183bd012501960c88f8b0e3e01ca00fc0b7002d0046064800300ca039407f801f13760bb400840658c660dca008c0c9002200240b98017234a26ec04383ab0e3602aa00fc01101920194075401181ca38841b980e50192004442f84a7000600e4161401181ca26ec1ff82f90a4a43740728e2116da17e404380e10946007c04b85c506260044850808c80230394710852521ba2db404380e10bea0e1c7c083db07ae308c008409781ca2db42fc8e210a4a437417c808701c2128c00f810901ca388429290dd05f22db404380e101e6025c19a80bf01a205ba05fc707017e15543fc4097812e0b2a070cfe509e61c8c243868704323d7c72380f70119035e28a80c6818b145404040c3814e146407f80470e350306852800a817703bc70e40b380ee020a01ac1c1006a4572014c087005102be0218087076102b619480aba29e029a00dc31f003502a6190801a81430c8c00d408d88221172009c3190025021e21a8012810b10cc0094061871e004a01ec5e7002500e6658810a8063000c0658001006200e400480610a3a01ea01cc5190063000c065801b004600242d480390882119400e82f11d8e01ec032802b00621af201cc023001216a400180cb00360bc4763807b007a028401c403d8006032c00d8b07005600c41484023800608ac07680010036021403080f102be00f435e8022807b000c000822b01da02140af80e5007a038c22083bf003900f60018001045603b4042806102be039401e874f1ce6029201ec07b00ee19dc8b781c5068e0bb437489bb01c6040c22c803d17150216292811501ae021c065804f0b720a9c04990a5045a)) (q (ReplayFast.packedGroup 4 0x17c40048003001e12c40d980070022368488682531b3e004c2728b9b001a28940178272802714140024011896207fc6cf400f8be2001406480a3011e002c0078d9b080a0dec002800918f201042a182d71b2e006c17d8d94801f0014004809f07c6003c087805b0df5003e051808f06f6002e00280030016377c2068e010b7e00241588c791b3602a40508d97207a3652005d0ab0009002605e8ecb0391001600280091002004c00280e50012002c0078011002a10ec06d8021010e010c016832900fe0bb403b8f970a3a008c5bc401580260024005800f000a00440009037003218143ab87550cda197c00a8031214a045200ac0090016003c00c80f1000a004415f80cb0d4611a2009c0090016003c00280010022004c014400b802a03f400c80ef01e217fc005869b018e030404a401580320934077800100d9002e00c80f117d90026005801d06e6149c00e8019000a00440008009023201a2004c01901fe002428c8015001216a429c863b008e3b4400b829f0b5217bc2c78cdb0cd2009a00ec0250c1e001421b801900020ac460d8c8f01e203ac0089037001216a42048428802b007c00a8005003200242d48011003a146400f80ff008a032c21b85270c1e000416d401f8032024400485190b5203c402f821f018e011c00f40298032) (ReplayFast.packedGroup 2 0x80050006150c0058372800700142f8800918f2000c6cb9141000e3654050808a800f17c40018e291b2d000e002800f0366001c2f8800918f2000c006800b0152006c6cd8d9f0c2a09cc2028005019207ca006c00f096206cc00385f1001a4504008910c801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28551 : (runProg 6 (evenMask 217) (s28551,get4 s28551 0) p28551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h80 h84 h90 h92 h93 h94 h100 h102 h104 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28551 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4502 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),(R Z5547 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2274,Z6464,Z2274,Z2274⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z5067 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1379,Z5650,Z1379,Z1379⟩,⟨(R u121 Z2535 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩,⟨⟨(R u76 Z576 76),(R Z5188 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1762 u100 100),Z5794,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2767,(R (R Z7238 u28 28) u92 92),Z2767,Z2767⟩,Z3801⟩,⟨⟨Z864,(R (R Z5419 u93 93) u100 100),Z864,Z864⟩,⟨(R u57 Z2086 57),(R (R Z6064 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2937 57),Z7667,(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R Z5569 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2323,(R (R Z6556 u28 28) u92 92),Z2323,Z2323⟩,Z3335⟩,⟨⟨(R u71 Z331 71),(R (R Z5110 u84 84) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),(R Z5680 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2590,(R (R Z6891 u28 28) u92 92),Z2590,Z2590⟩,Z3618⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5233 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1827,Z5821,Z1827,Z1827⟩,⟨(R u126 Z2803 126),(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3835⟩,⟨⟨Z938,(R Z5449 u100 100),Z938,Z938⟩,⟨(R Z2159 u46 46),Z6188,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2962 121),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1217,(R Z5595 u100 100),Z1217,Z1217⟩,⟨(R u63 Z2407 63),Z6660,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3424⟩,⟨⟨(R u1 Z389 1),(R (R Z5134 u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5699 u100 100),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2645,Z6991,Z2645,Z2645⟩,Z3677⟩,⟨⟨Z705,(R Z5253 u100 100),Z705,Z705⟩,⟨(R u38 Z1943 38),Z5848,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2854,Z7515,Z2854,Z2854⟩,Z3875⟩,⟨⟨Z1023,Z5485,Z1023,Z1023⟩,⟨Z2202,Z6272,Z2202,Z2202⟩,⟨(R u121 Z3047 121),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4698,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u121 Z1276 121),Z5623,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2453 u127 127),(R Z6786 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3505⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5165 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2703,(R Z7086 u31 31),Z2703,Z2703⟩,Z3754⟩,⟨⟨(R Z783 u12 12),Z5286,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5980,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z7593 u28 28) u92 92),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,(R Z4139 u84 84)⟩,⟨⟨Z1080,(R Z5514 u93 93),Z1080,Z1080⟩,⟨Z2241,Z6372,Z2241,Z2241⟩,⟨(R (R Z3121 u92 92) u122 122),Z7820,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4508 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z5553 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2281 76),Z6492,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z318 71),(R Z5071 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1388 u92 92),(R Z5666 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2544 121),(R Z6849 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5215,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,⟨Z2772,(R Z7300 u80 80),Z2772,Z2772⟩,Z3808⟩,⟨⟨(R u90 Z895 90),(R Z5429 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2115 121),Z6088,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1187,(R Z5575 u93 93),Z1187,Z1187⟩,⟨Z2342,(R Z6572 u31 31),Z2342,Z2342⟩,Z3351⟩,⟨⟨(R u7 Z335 7),(R (R Z5115 u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5684 u100 100),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2607 u122 122),(R (R Z6922 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3644⟩,⟨⟨(R u14 Z653 14),Z5239,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R (R (R Z7450 u28 28) u80 80) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩,⟨⟨Z958,Z5465,Z958,Z958⟩,⟨Z2173,Z6204,Z2173,Z2173⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,Z5610,Z1228,Z1228⟩,⟨(R u63 Z2415 63),Z6715,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3430⟩,⟨⟨(R u65 Z421 65),(R Z5149 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5705 u100 100),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2655,(R (R Z6997 u28 28) u92 92),Z2655,Z2655⟩,Z3710⟩,⟨⟨(R u7 Z716 7),Z5268,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5857,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2864,Z7546,Z2864,Z2864⟩,Z3879⟩,⟨⟨Z1047,Z5492,Z1047,Z1047⟩,⟨Z2220,(R Z6304 u80 80),Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R Z7772 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4711,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z5630,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6804 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3519⟩,⟨⟨Z493,(R Z5169 u84 84),Z493,Z493⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7121,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3760⟩,⟨⟨(R u1 Z823 1),Z5292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),Z6008,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2912 104),(R (R Z7603 u31 31) u52 52),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4162 u84 84)⟩,⟨⟨Z1099,(R Z5518 u93 93),Z1099,Z1099⟩,⟨Z2245,Z6400,Z2245,Z2245⟩,⟨(R u62 Z3188 62),(R Z7830 u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4475 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4567,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1148 7),(R Z5560 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z6500 u31 31),Z2295,Z2295⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z322 71),(R Z5096 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1392 u92 92),(R Z5670 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2551 121),(R Z6861 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5220,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1805,Z5808,Z1805,Z1805⟩,⟨(R u62 Z2781 62),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3825⟩,⟨⟨(R u90 Z908 90),Z5437,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2123 121),(R Z6112 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),(R (R Z7703 u31 31) u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4630,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,(R Z5584 u93 93),Z1197,Z1197⟩,⟨Z2347,(R Z6592 u31 31),Z2347,Z2347⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R Z5121 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5689 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,Z3651⟩,⟨⟨(R u14 Z660 14),Z5243,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨(R u63 Z2830 63),(R (R Z7458 u31 31) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3861⟩,⟨⟨(R Z967 u84 84),Z5471,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2185 u122 122),(R Z6228 u52 52),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z7751 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4674,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1233 u84 84),Z5614,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2428,Z6724,Z2428,Z2428⟩,Z3456⟩,⟨⟨(R u65 Z430 65),(R Z5153 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),Z5756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z7012,Z2661,Z2661⟩,Z3716⟩,⟨⟨(R u71 Z745 71),Z5273,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2875 u127 127),(R (R Z7568 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3883⟩,⟨⟨(R Z1070 u93 93),Z5501,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2230,(R (R Z6316 u31 31) u80 80),Z2230,Z2230⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7781 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4436⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4724,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u104 Z2488 104),Z6822,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3525⟩,⟨⟨Z519,(R Z5175 u84 84),Z519,Z519⟩,⟨(R u38 Z1724 38),Z5779,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2735,(R (R Z7143 u31 31) u52 52),Z2735,Z2735⟩,Z3776⟩,⟨⟨(R u65 Z845 65),Z5299,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z2076 104),Z6028,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2921 104),Z7617,(R u104 Z2921 104),(R u104 Z2921 104)⟩,(R Z4177 u84 84)⟩,⟨⟨Z1103,(R (R Z5524 u93 93) u100 100),Z1103,Z1103⟩,⟨Z2253,(R Z6416 u31 31),Z2253,Z2253⟩,(R u126 Z3195 126),(R Z4489 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z5564 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6532,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3319⟩,⟨⟨(R u71 Z327 71),(R (R Z5102 u84 84) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5675 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2582 u52 52),Z6868,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3614⟩,⟨⟨(R u14 Z606 14),(R Z5228 u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1815 u100 100),Z5814,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7375 u52 52),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3829⟩,⟨⟨Z917,(R Z5445 u100 100),Z917,Z917⟩,⟨Z2131,Z6172,Z2131,Z2131⟩,⟨(R u121 Z2958 121),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4636,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R Z5591 u100 100),Z1203,Z1203⟩,⟨(R (R Z2396 u78 78) u102 102),Z6616,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3388⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5129 u84 84) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5694 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R Z6983 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3671⟩,⟨⟨(R u14 Z669 14),(R Z5249 u100 100),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1921 u102 102),Z5841,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u63 Z2840 63),(R (R Z7491 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3866⟩,⟨⟨Z976,Z5476,Z976,Z976⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z141,Z4683,Z141,Z141⟩,⟨(R u57 Z1251 57),Z5619,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2448 u127 127),(R (R Z6754 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3498⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5160 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u65 Z1689 65),Z5762,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R (R Z7058 u28 28) u92 92),Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u71 Z751 71),Z5281,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),Z5956,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2882,(R (R (R Z7588 u28 28) u31 31) u92 92),Z2882,Z2882⟩,Z3955⟩,⟨⟨(R Z1075 u93 93),(R (R Z5509 u93 93) u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2237,Z6357,Z2237,Z2237⟩,⟨Z3114,Z7804,Z3114,Z3114⟩,Z4447⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5063 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5643,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2507,(R (R (R Z6839 u28 28) u31 31) u92 92),Z2507,Z2507⟩,Z3533⟩,⟨⟨(R u76 Z529 76),(R Z5183 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨(R Z2744 u61 61),Z7167,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3783⟩,⟨⟨(R u65 Z853 65),Z5307,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6041 u80 80),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2926,(R (R Z7649 u28 28) u92 92),Z2926,Z2926⟩,(R Z4184 u84 84)⟩,⟨⟨Z1115,(R (R Z5528 u93 93) u100 100),Z1115,Z1115⟩,⟨(R Z2264 u12 12),Z6440,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u126 Z3202 126),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4505 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u94 94),(R Z5548 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2275 76),Z6468,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z5068 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z5663 u100 100),Z1384,Z1384⟩,⟨(R u121 Z2538 121),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩,⟨⟨(R u76 Z581 76),(R Z5190 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5797,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2769,(R (R Z7254 u28 28) u92 92),Z2769,Z2769⟩,Z3803⟩,⟨⟨Z876,(R Z5422 u93 93),Z876,Z876⟩,⟨(R u57 Z2089 57),(R Z6065 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R (R (R Z7688 u28 28) u31 31) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R Z5570 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,(R (R Z6560 u28 28) u92 92),Z2325,Z2325⟩,Z3337⟩,⟨⟨(R u71 Z332 71),(R (R Z5111 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5681 u100 100),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2596,(R Z6892 u31 31),Z2596,Z2596⟩,Z3619⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5235 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1833,Z5823,Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R (R (R Z7445 u28 28) u80 80) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩,⟨⟨Z940,(R Z5450 u100 100),Z940,Z940⟩,⟨(R Z2161 u46 46),Z6192,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2963 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,(R Z5596 u100 100),Z1222,Z1222⟩,⟨(R u63 Z2409 63),Z6664,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R (R Z5135 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5700 u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2646,(R (R (R Z6992 u28 28) u31 31) u92 92),Z2646,Z2646⟩,Z3679⟩,⟨⟨(R u7 Z707 7),(R Z5254 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z5850,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2855,(R Z7520 u52 52),Z2855,Z2855⟩,Z3876⟩,⟨⟨Z1032,Z5486,Z1032,Z1032⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R (R Z7767 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z194,Z4699,Z194,Z194⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R (R Z6796 u28 28) u92 92),Z2454,Z2454⟩,Z3510⟩,⟨⟨(R u76 Z481 76),(R Z5166 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),Z5769,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2713 u100 100),(R (R Z7097 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3756⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨(R u71 Z2016 71),Z5984,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z7594 u28 28) u92 92),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z1088,(R Z5515 u93 93),Z1088,Z1088⟩,⟨Z2242,Z6376,Z2242,Z2242⟩,⟨(R (R Z3123 u92 92) u122 122),Z7822,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4554,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R Z5554 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2284 76),(R (R Z6493 u28 28) u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z319 71),(R (R Z5090 u84 84) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1389 u92 92),(R Z5667 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2547 121),(R Z6852 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5216,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1788,Z5803,Z1788,Z1788⟩,⟨(R u62 Z2774 62),Z7313,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3809⟩,⟨⟨Z897,(R Z5431 u100 100),Z897,Z897⟩,⟨(R u121 Z2117 121),Z6089,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),(R (R Z7694 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1191,(R Z5579 u93 93),Z1191,Z1191⟩,⟨Z2344,(R Z6576 u31 31),Z2344,Z2344⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5117 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1584,(R Z5685 u100 100),Z1584,Z1584⟩,⟨(R Z2608 u122 122),(R Z6923 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3645⟩,⟨⟨(R u14 Z654 14),Z5240,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u38 Z1879 38),Z5828,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2825,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u92 92),Z2825,Z2825⟩,Z3858⟩,⟨⟨Z961,Z5466,Z961,Z961⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7747 u28 28) u92 92),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),Z5611,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u63 Z2417 63),(R Z6716 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3451⟩,⟨⟨(R u65 Z422 65),(R Z5150 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u94 94),Z5753,(R (R (R Z1658 u80 80) u92 92) u94 94),(R (R (R Z1658 u80 80) u92 92) u94 94)⟩,⟨Z2658,(R (R (R Z6999 u28 28) u52 52) u92 92),Z2658,Z2658⟩,Z3712⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5858,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R Z2872 u127 127),Z7549,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3880⟩,⟨⟨Z1049,Z5495,Z1049,Z1049⟩,⟨Z2221,(R Z6305 u80 80),Z2221,Z2221⟩,⟨(R Z3069 u127 127),(R Z7776 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5632,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6808 u28 28) u92 92),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R Z514 u12 12),(R Z5170 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1706,Z5775,Z1706,Z1706⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z7133 u28 28) u92 92),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3762⟩,⟨⟨(R u1 Z828 1),Z5293,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u104 Z2914 104),Z7612,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4163 u84 84)⟩,⟨⟨Z1100,(R Z5519 u93 93),Z1100,Z1100⟩,⟨Z2247,Z6404,Z2247,Z2247⟩,⟨(R u62 Z3190 62),Z7831,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1158 71),(R Z5561 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2308,Z6508,Z2308,Z2308⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z324 71),(R Z5098 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1455,(R Z5672 u100 100),Z1455,Z1455⟩,⟨Z2560,Z6863,Z2560,Z2560⟩,Z3595⟩,⟨⟨Z599,(R Z5222 u93 93),Z599,Z599⟩,⟨Z1808,Z5809,Z1808,Z1808⟩,⟨(R u62 Z2783 62),(R Z7362 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3826⟩,⟨⟨Z909,Z5439,Z909,Z909⟩,⟨(R u121 Z2125 121),(R Z6136 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z7732 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4237⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4631,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,(R Z5588 u100 100),Z1199,Z1199⟩,⟨(R u126 Z2377 126),(R (R Z6596 u31 31) u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3384⟩,⟨⟨(R u7 Z342 7),(R Z5124 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5690 u100 100),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2632,Z6960,Z2632,Z2632⟩,Z3653⟩,⟨⟨(R u14 Z663 14),Z5244,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1914,Z5835,Z1914,Z1914⟩,⟨Z2832,(R (R Z7466 u52 52) u80 80),Z2832,Z2832⟩,Z3862⟩,⟨⟨(R Z968 u84 84),Z5473,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2186 u122 122),Z6232,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3022 57),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4675,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1234 u84 84),Z5615,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2432,(R (R Z6738 u28 28) u92 92),Z2432,Z2432⟩,Z3458⟩,⟨⟨Z436,(R Z5154 u84 84),Z436,Z436⟩,⟨(R u1 Z1672 1),Z5757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R Z7014 u52 52),Z2662,Z2662⟩,Z3729⟩,⟨⟨(R u71 Z746 71),Z5274,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),(R (R Z7578 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3884⟩,⟨⟨Z1072,Z5503,Z1072,Z1072⟩,⟨Z2233,(R Z6328 u80 80),Z2233,Z2233⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7796 u31 31) u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4439⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5059 u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1355,Z5639,Z1355,Z1355⟩,⟨(R u104 Z2491 104),(R (R Z6829 u28 28) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3527⟩,⟨⟨(R u76 Z523 76),(R Z5176 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1726,Z5781,Z1726,Z1726⟩,⟨(R Z2740 u61 61),Z7149,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),Z5300,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6032,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2922,(R (R Z7633 u28 28) u92 92),Z2922,Z2922⟩,(R Z4178 u84 84)⟩,⟨⟨Z1105,(R (R Z5525 u93 93) u100 100),Z1105,Z1105⟩,⟨Z2254,Z6424,Z2254,Z2254⟩,(R u126 Z3197 126),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z5566 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z6536 u28 28) u31 31) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3322⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5676 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2585,Z6878,Z2585,Z2585⟩,Z3615⟩,⟨⟨(R u14 Z609 14),(R Z5229 u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1816 u100 100),Z5817,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u62 Z2790 62),(R Z7397 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩,⟨⟨Z919,(R Z5446 u100 100),Z919,Z919⟩,⟨Z2136,(R Z6176 u80 80),Z2136,Z2136⟩,⟨(R u121 Z2959 121),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1205,(R Z5592 u100 100),Z1205,Z1205⟩,⟨Z2401,Z6632,Z2401,Z2401⟩,Z3390⟩,⟨⟨(R u71 Z366 71),(R (R Z5131 u84 84) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1606,(R Z5695 u100 100),Z1606,Z1606⟩,⟨Z2642,Z6984,Z2642,Z2642⟩,Z3672⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5250 u100 100),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1923,Z5843,Z1923,Z1923⟩,⟨(R u63 Z2842 63),Z7494,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3868⟩,⟨⟨Z982,Z5479,Z982,Z982⟩,⟨Z2194,(R (R Z6256 u28 28) u92 92),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R (R Z7763 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4687,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5620,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2450 u127 127),(R Z6764 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3500⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5161 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1692 65),Z5763,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,(R Z7059 u31 31),Z2693,Z2693⟩,Z3738⟩,⟨⟨(R u14 Z761 14),Z5282,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5968,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R Z7589 u28 28) u92 92),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,(R Z4121 u84 84)⟩,⟨⟨Z1076,(R Z5511 u93 93),Z1076,Z1076⟩,⟨Z2238,Z6360,Z2238,Z2238⟩,⟨(R Z3118 u122 122),Z7812,(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4451⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z5064 u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1365 u28 28),Z5645,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩,⟨⟨Z535,(R Z5184 u84 84),Z535,Z535⟩,⟨(R (R Z1759 u100 100) u102 102),Z5790,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),(R Z7172 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3784⟩,⟨⟨(R u65 Z854 65),Z5308,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6044 u80 80),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u57 Z2933 57),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4195⟩,⟨⟨(R Z1123 u94 94),(R (R Z5529 u93 93) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2269,Z6452,Z2269,Z2269⟩,(R u126 Z3207 126),(R Z4495 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4506 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R Z5549 u93 93),Z1129,Z1129⟩,⟨(R u76 Z2278 76),Z6472,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z5069 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1385,(R Z5664 u100 100),Z1385,Z1385⟩,⟨(R u121 Z2541 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨(R u76 Z587 76),Z5209,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨Z2770,(R (R (R Z7297 u28 28) u80 80) u92 92),Z2770,Z2770⟩,Z3805⟩,⟨⟨Z877,(R Z5424 u93 93),Z877,Z877⟩,⟨(R u57 Z2095 57),(R Z6068 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R (R Z7689 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R Z5573 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2332,Z2332⟩,Z3339⟩,⟨⟨(R u71 Z333 71),(R (R Z5112 u84 84) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1515 62),(R Z5682 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2599,Z6919,Z2599,Z2599⟩,Z3620⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5237,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5824,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2809 126),(R (R (R Z7446 u28 28) u80 80) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3839⟩,⟨⟨Z942,(R Z5451 u100 100),Z942,Z942⟩,⟨(R Z2162 u46 46),(R (R Z6196 u28 28) u92 92),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7744 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4655,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,Z5608,Z1223,Z1223⟩,⟨(R u63 Z2411 63),Z6672,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R (R Z5136 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z5702 u100 100),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨Z2647,(R (R Z6993 u28 28) u92 92),Z2647,Z2647⟩,Z3707⟩,⟨⟨(R u7 Z710 7),(R Z5255 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z5854,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2857,(R (R (R Z7522 u28 28) u31 31) u92 92),Z2857,Z2857⟩,Z3877⟩,⟨⟨Z1044,Z5488,Z1044,Z1044⟩,⟨Z2213,(R Z6296 u80 80),Z2213,Z2213⟩,⟨(R u121 Z3058 121),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4703,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1322 90),Z5628,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2461,(R Z6797 u31 31),Z2461,Z2461⟩,Z3512⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5167 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1701 65),Z5770,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7098 u31 31),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3757⟩,⟨⟨(R u1 Z814 1),Z5289,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),Z5988,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2910 104),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R Z4151 u84 84)⟩,⟨⟨Z1097,(R Z5516 u93 93),Z1097,Z1097⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7827,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1141 7),(R Z5557 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2287 76),(R (R Z6496 u28 28) u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z320 71),(R Z5092 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u92 92),(R Z5668 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2548 121),Z6856,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5218,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1790,Z5804,Z1790,Z1790⟩,⟨(R u62 Z2777 62),(R (R Z7322 u28 28) u92 92),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩,⟨⟨(R u90 Z899 90),Z5433,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2119 121),Z6092,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4623,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,(R Z5581 u93 93),Z1193,Z1193⟩,⟨Z2345,(R Z6580 u31 31),Z2345,Z2345⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R Z5118 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1585,(R Z5687 u100 100),Z1585,Z1585⟩,⟨(R Z2611 u122 122),(R (R (R Z6936 u28 28) u80 80) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨(R u14 Z657 14),Z5241,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1885,Z5829,Z1885,Z1885⟩,⟨Z2826,(R (R (R Z7452 u28 28) u80 80) u92 92),Z2826,Z2826⟩,Z3859⟩,⟨⟨(R Z964 u84 84),Z5467,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7748 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4667,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1230 u84 84),Z5612,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u63 Z2418 63),Z6720,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3452⟩,⟨⟨(R u65 Z424 65),(R Z5151 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨Z2659,(R (R Z7000 u28 28) u92 92),Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,⟨(R Z2873 u127 127),Z7551,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3881⟩,⟨⟨Z1053,Z5496,Z1053,Z1053⟩,⟨Z2223,(R Z6308 u80 80),Z2223,Z2223⟩,⟨Z3071,(R Z7778 u31 31),Z3071,Z3071⟩,Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4716,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5634,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u104 Z2482 104),Z6811,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3522⟩,⟨⟨(R Z515 u12 12),(R Z5172 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨Z2719,(R (R (R Z7135 u28 28) u52 52) u92 92),Z2719,Z2719⟩,Z3763⟩,⟨⟨(R u65 Z840 65),Z5294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2023 71),Z6020,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2916 104),Z7615,(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1101,(R (R Z5522 u93 93) u100 100),Z1101,Z1101⟩,⟨Z2248,Z6408,Z2248,Z2248⟩,⟨(R u62 Z3192 62),(R Z7838 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4480 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4571,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1161 71),(R Z5562 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,Z3317⟩,⟨⟨(R u71 Z325 71),(R Z5099 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1464,(R Z5673 u100 100),Z1464,Z1464⟩,⟨Z2566,Z6866,Z2566,Z2566⟩,Z3596⟩,⟨⟨(R u14 Z603 14),(R (R Z5223 u93 93) u100 100),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1813 u100 100),Z5811,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R Z7368 u31 31) u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3827⟩,⟨⟨(R u90 Z910 90),Z5441,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2126 121),Z6148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R Z5589 u100 100),Z1200,Z1200⟩,⟨(R u126 Z2380 126),(R Z6597 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3385⟩,⟨⟨(R u71 Z361 71),(R Z5125 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5691 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z6961 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3656⟩,⟨⟨(R u14 Z664 14),Z5245,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1919 u102 102),Z5839,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2836 63),(R (R Z7484 u52 52) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3863⟩,⟨⟨Z971,Z5474,Z971,Z971⟩,⟨(R Z2187 u122 122),(R Z6236 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7753 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4679,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z5617,Z1235,Z1235⟩,⟨Z2438,(R Z6739 u31 31),Z2438,Z2438⟩,Z3471⟩,⟨⟨Z440,(R Z5155 u84 84),Z440,Z440⟩,⟨(R u1 Z1677 1),Z5758,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2663,Z7023,Z2663,Z2663⟩,Z3733⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),Z5886,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),Z7581,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3885⟩,⟨⟨(R Z1073 u93 93),Z5504,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2235,(R Z6340 u80 80),Z2235,Z2235⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7800,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4440⟩⟩,⟨⟨⟨Z247,(R Z5060 u84 84),Z247,Z247⟩,⟨(R (R Z1362 u28 28) u31 31),Z5640,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u104 Z2497 104),Z6832,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3528⟩,⟨⟨(R u76 Z525 76),(R Z5180 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u38 Z1729 38),Z5783,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2741 u61 61),Z7155,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6036,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u104 Z2923 104),(R Z7634 u31 31),(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R Z4179 u84 84)⟩,⟨⟨Z1112,(R (R Z5526 u93 93) u100 100),Z1112,Z1112⟩,⟨Z2256,Z6428,Z2256,Z2256⟩,(R u126 Z3198 126),(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z5567 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6544 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3326⟩,⟨⟨(R u71 Z329 71),(R (R Z5107 u84 84) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u61 61),(R Z5677 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2586 u52 52),(R Z6879 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3616⟩,⟨⟨Z615,(R Z5231 u93 93),Z615,Z615⟩,⟨Z1820,Z5819,Z1820,Z1820⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R (R Z7413 u28 28) u80 80) u92 92),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3832⟩,⟨⟨Z922,(R Z5447 u100 100),Z922,Z922⟩,⟨Z2151,Z6180,Z2151,Z2151⟩,⟨(R u121 Z2960 121),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4643,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,(R Z5593 u100 100),Z1210,Z1210⟩,⟨Z2402,Z6644,Z2402,Z2402⟩,Z3413⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5132 u84 84) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5696 u100 100),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2643,Z6985,Z2643,Z2643⟩,Z3674⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5251 u100 100),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u38 Z1931 38),Z5845,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2848,(R Z7499 u52 52),Z2848,Z2848⟩,Z3873⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5482,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2196,(R Z6260 u31 31),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R (R (R Z7764 u28 28) u52 52) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4688,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5621,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2451 u127 127),Z6772,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩,⟨⟨(R u76 Z470 76),(R Z5162 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1694 65),Z5765,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,(R (R (R Z7072 u28 28) u80 80) u92 92),Z2694,Z2694⟩,Z3739⟩,⟨⟨(R u14 Z772 14),Z5283,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5972 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7590 u28 28) u92 92),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1077,(R Z5512 u93 93),Z1077,Z1077⟩,⟨Z2239,(R (R Z6364 u28 28) u92 92),Z2239,Z2239⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7813 u52 52),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩,Z4455⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R Z5065 u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5647,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u57 Z2512 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩,⟨⟨Z545,(R Z5185 u84 84),Z545,Z545⟩,⟨(R (R Z1760 u100 100) u102 102),Z5791,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2755,(R Z7195 u80 80),Z2755,Z2755⟩,Z3787⟩,⟨⟨(R u65 Z856 65),Z5310,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6056,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u57 Z2935 57),(R (R Z7651 u28 28) u92 92),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5530 u93 93) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2271,(R (R Z6456 u28 28) u92 92),Z2271,Z2271⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4498 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4507 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z5552 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2280,Z6484,Z2280,Z2280⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z317 7),(R Z5070 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1386,(R Z5665 u100 100),Z1386,Z1386⟩,⟨(R u121 Z2542 121),(R Z6848 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5210 u100 100),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1773,Z5800,Z1773,Z1773⟩,⟨Z2771,(R (R Z7298 u31 31) u80 80),Z2771,Z2771⟩,Z3806⟩,⟨⟨(R Z885 u26 26),(R Z5425 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2112 121),Z6080,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),(R (R Z7690 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4607,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5574 u93 93),Z1182,Z1182⟩,⟨Z2336,(R (R Z6568 u28 28) u92 92),Z2336,Z2336⟩,Z3341⟩,⟨⟨Z334,(R (R Z5113 u84 84) u93 93),Z334,Z334⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5683 u100 100),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩,Z3642⟩,⟨⟨(R Z651 u93 93),Z5238,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5825,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z2813 126),(R (R (R Z7449 u28 28) u80 80) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩,⟨⟨Z943,(R Z5452 u100 100),Z943,Z943⟩,⟨Z2171,(R Z6200 u31 31),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7745 u28 28) u92 92),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4348⟩⟩,⟨⟨⟨Z88,Z4659,Z88,Z88⟩,⟨Z1224,Z5609,Z1224,Z1224⟩,⟨(R u63 Z2413 63),Z6708,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),(R Z5148 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R Z5703 u100 100),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,⟨Z2649,(R (R Z6994 u28 28) u92 92),Z2649,Z2649⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R Z5256 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5855,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2863,(R (R (R Z7529 u28 28) u52 52) u92 92),Z2863,Z2863⟩,Z3878⟩,⟨⟨Z1046,Z5490,Z1046,Z1046⟩,⟨Z2217,(R Z6300 u80 80),Z2217,Z2217⟩,⟨(R u121 Z3059 121),(R Z7769 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4704,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z5629,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6799,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3515⟩,⟨⟨(R u90 Z486 90),(R Z5168 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1703 65),Z5771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7100,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z5290,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),(R (R Z5992 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2911,(R (R Z7596 u28 28) u92 92),Z2911,Z2911⟩,(R Z4159 u84 84)⟩,⟨⟨Z1098,(R Z5517 u93 93),Z1098,Z1098⟩,⟨Z2244,Z6392,Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7828 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4562,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),(R Z5559 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2289 u100 100),(R Z6497 u31 31),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z321 71),(R Z5094 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1391 u92 92),(R Z5669 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2550 121),Z6860,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5219,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1791,Z5805,Z1791,Z1791⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3824⟩,⟨⟨(R u90 Z907 90),Z5434,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2121 121),Z6108,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7696 u28 28) u92 92),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4627,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,(R Z5582 u93 93),Z1195,Z1195⟩,⟨Z2346,(R Z6588 u31 31),Z2346,Z2346⟩,Z3357⟩,⟨⟨(R u7 Z339 7),(R Z5119 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1600 u93 93),(R Z5688 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2612 u122 122),(R (R Z6937 u31 31) u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3649⟩,⟨⟨(R u14 Z658 14),Z5242,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨(R u63 Z2827 63),(R (R Z7454 u31 31) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3860⟩,⟨⟨(R Z966 u84 84),Z5469,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2183 u122 122),Z6224,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3020 57),(R (R Z7750 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4668,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1231 u84 84),Z5613,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2423,(R (R Z6721 u28 28) u92 92),Z2423,Z2423⟩,Z3455⟩,⟨⟨(R u65 Z427 65),(R Z5152 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),Z5755,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R Z7007 u31 31) u52 52),Z2660,Z2660⟩,Z3715⟩,⟨⟨(R u71 Z742 71),Z5272,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),Z5864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z7553,Z2874,Z2874⟩,Z3882⟩,⟨⟨Z1056,Z5497,Z1056,Z1056⟩,⟨Z2224,(R (R (R Z6312 u28 28) u80 80) u92 92),Z2224,Z2224⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7779 u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4435⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4723,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z5636,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,⟨(R u104 Z2485 104),(R Z6816 u52 52),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3524⟩,⟨⟨(R Z518 u12 12),(R Z5173 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u38 Z1723 38),Z5777,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2723,(R Z7137 u31 31),Z2723,Z2723⟩,Z3775⟩,⟨⟨(R u65 Z843 65),Z5296,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z2064 104),(R Z6024 u52 52),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2920 104),(R Z7616 u52 52),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1102,(R (R Z5523 u93 93) u100 100),Z1102,Z1102⟩,⟨Z2250,(R (R Z6412 u28 28) u92 92),Z2250,Z2250⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7851 u52 52),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1163 71),(R Z5563 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6528 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3318⟩,⟨⟨(R u71 Z326 71),(R Z5100 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5674 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2581 u52 52),(R Z6867 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3613⟩,⟨⟨(R u14 Z605 14),(R Z5225 u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1814 u100 100),Z5812,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2787 62),Z7370,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3828⟩,⟨⟨(R Z913 u84 84),(R Z5444 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),Z6160,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1202,(R Z5590 u100 100),Z1202,Z1202⟩,⟨(R u126 Z2386 126),(R Z6600 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u71 Z363 71),(R (R Z5128 u84 84) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1604 u127 127),(R Z5693 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2635 u52 52),Z6976,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩,⟨⟨(R u14 Z666 14),(R Z5248 u100 100),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1920 u102 102),Z5840,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2839 63),(R (R Z7488 u52 52) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3864⟩,⟨⟨Z973,Z5475,Z973,Z973⟩,⟨(R Z2188 u122 122),Z6244,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7756 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4680,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z5618,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2440,Z6741,Z2440,Z2440⟩,Z3488⟩,⟨⟨(R u14 Z447 14),(R Z5157 u84 84),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u1 Z1678 1),Z5759,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2664,(R Z7025 u52 52),Z2664,Z2664⟩,Z3735⟩,⟨⟨(R u71 Z749 71),Z5280,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),(R Z5918 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,(R Z7586 u52 52),Z2878,Z2878⟩,Z3886⟩,⟨⟨(R Z1074 u93 93),Z5506,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,⟨Z3105,(R Z7801 u52 52),Z3105,Z3105⟩,Z4443⟩⟩,⟨⟨⟨(R u38 (R u14 Z267 14) 38),(R (R Z5061 u84 84) u100 100),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5641,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2503 u80 80),(R Z6837 u52 52),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3531⟩,⟨⟨(R u76 Z526 76),(R Z5181 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨(R Z2743 u61 61),(R Z7156 u52 52),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3782⟩,⟨⟨(R u65 Z851 65),Z5305,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6040,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 Z2924 104),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R Z4183 u84 84)⟩,⟨⟨Z1114,(R (R Z5527 u93 93) u100 100),Z1114,Z1114⟩,⟨Z2259,Z6436,Z2259,Z2259⟩,(R u126 Z3201 126),(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5568 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2321 u61 61),(R (R Z6548 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3333⟩,⟨⟨(R u71 Z330 71),(R (R Z5108 u84 84) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1504 62),(R Z5678 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2589,(R Z6881 u52 52),Z2589,Z2589⟩,Z3617⟩,⟨⟨Z638,(R Z5232 u93 93),Z638,Z638⟩,⟨Z1822,Z5820,Z1822,Z1822⟩,⟨(R u126 Z2800 126),(R Z7437 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3833⟩,⟨⟨Z926,(R Z5448 u100 100),Z926,Z926⟩,⟨(R Z2157 u46 46),Z6184,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2961 121),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4644,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,(R Z5594 u100 100),Z1212,Z1212⟩,⟨(R u63 Z2404 63),Z6652,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3422⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5133 u84 84) u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5698 u100 100),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2644,Z6988,Z2644,Z2644⟩,Z3675⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5252 u100 100),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u38 Z1934 38),Z5847,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2852,(R (R Z7512 u28 28) u92 92),Z2852,Z2852⟩,Z3874⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5484,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2198,Z6268,Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R (R Z7765 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨Z164,Z4695,Z164,Z164⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5622,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2452 u127 127),(R (R (R Z6783 u28 28) u80 80) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3503⟩,⟨⟨(R u90 Z476 90),(R Z5163 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2697,(R (R Z7073 u31 31) u80 80),Z2697,Z2697⟩,Z3741⟩,⟨⟨(R u14 Z774 14),Z5285,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5976,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2902 u40 40) u64 64),(R (R Z7591 u28 28) u92 92),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z1079,(R Z5513 u93 93),Z1079,Z1079⟩,⟨Z2240,(R Z6368 u31 31),Z2240,Z2240⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z7815 u52 52),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩,Z4456⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z5066 u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1378,Z5648,Z1378,Z1378⟩,⟨(R u57 Z2518 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3547⟩,⟨⟨(R u76 Z574 76),(R Z5187 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5792,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2766,(R (R Z7217 u28 28) u92 92),Z2766,Z2766⟩,Z3789⟩,⟨⟨Z859,(R Z5418 u93 93),Z859,Z859⟩,⟨Z2083,Z6057,Z2083,Z2083⟩,⟨(R u57 Z2936 57),Z7663,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4203⟩,⟨⟨(R Z1126 u94 94),(R Z5544 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2272 76),(R Z6460 u31 31),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u63 Z3228 63),(R Z4500 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28551 ok28551)
