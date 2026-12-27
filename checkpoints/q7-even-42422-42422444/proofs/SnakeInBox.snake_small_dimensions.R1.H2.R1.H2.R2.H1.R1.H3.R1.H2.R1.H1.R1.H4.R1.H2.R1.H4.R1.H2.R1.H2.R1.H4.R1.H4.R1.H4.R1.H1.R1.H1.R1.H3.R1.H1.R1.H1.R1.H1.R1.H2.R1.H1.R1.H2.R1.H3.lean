import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 999917870841004112) (lf 57349)) (node (lf 55528894341157) (lf 9371900851529957670964) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862875) (lf 828752501322055700) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 900799099506311300) (lf 1080958477897957420) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26391299260428) (lf 8412616123096857378880) (lf 26391299260428) (lf 26391299260428)) (node (lf 57729796874311) (lf 1103500667102363686) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 7969885235038023893014) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 1080973869248479239) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 9372026963314640552008) (lf 12148170899) (lf 12148170899)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 7453277329477995986980) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094669) (lf 1117019159478976523) (lf 10403094669) (lf 10403094669)) (node (lf 855787295844155546) (lf 1144046255204073558) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348821) (lf 8781623031379431981064) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941693) (lf 7969903263730184568880) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 9371954894725486215220) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1103512760522489876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332622901328) (lf 7453340371076686266388) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 11611021453) (lf 1080962875944468532) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 9150593972437638709312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502125765) (lf 134702926594110) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 7453232287984164061210) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5704425491) (lf 1035944471856726100) (lf 5704425491) (lf 5704425491)) (node (lf 9002839869819446395028) (lf 8855464088253328293964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843434569) (lf 8191075019440519381000) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175186096) (lf 7453277330577507614758) (lf 16175186096) (lf 16175186096))) (node (node (lf 4228112411) (lf 7379562415175108132908) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 9372063002007264231514) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769417) (lf 666609716033650700) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 972886383511928902) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8043681238323460374586) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311429) (lf 134702523695130) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 7453178242589612261398) (lf 1892579) (lf 1892579))) (node (node (lf 1302673) (lf 1116994970222805003) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8265096218100487585864) (lf 11745452199) (lf 11745452199)) (node (lf 12175256455500754599946) (lf 134703462613062) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 828753601639006240) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10671546515) (lf 136348502523990) (lf 10671546515) (lf 10671546515)) (node (lf 16577454231) (lf 9150566961834990714964) (lf 16577454231) (lf 16577454231)) (node (lf 6107619411) (lf 792708308187611144) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969903258232626429990) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 1008900880974135340) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 9150666050922397696102) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 1071978769453793374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 8412697184591615311930) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 98531217821735768159698950) (lf 1103473179177041956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008066820260004) (lf 828755799991205910) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288473613) (lf 1080969473014235200) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8855419050058031251528) (lf 12953460911) (lf 12953460911)) (node (lf 42336164282380) (lf 7453115184498247565320) (lf 42336164282380) (lf 42336164282380)) (node (lf 13503521126143398363182) (lf 7969876233336327274528) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 1035947767908483158) (lf 16711622837) (lf 16711622837)) (node (lf 119311307415701) (lf 7453376393276635529224) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 909820588586516522) (lf 16712130791) (lf 16712130791))) (node (node (lf 6644080675) (lf 9150449850652492824628) (lf 6644080675) (lf 6644080675)) (node (lf 106115557171377) (lf 1103490769484300296) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690034775) (lf 8781559983183671934988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 8191327254005001420868) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 1071978764487688286) (lf 548869)) (node (lf 11611185315) (lf 1035926877187522612) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 1103464382010146836) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612367) (lf 7453232284685629177876) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 352267) (lf 837768495797583924) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 1103492970789290026) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 7969903249436533407766) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10134659219) (lf 1117002667811340360) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8855392030659290234956) (lf 12550824099) (lf 12550824099)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 101166076264484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684796045) (lf 1117024657037197319) (lf 12684796045) (lf 12684796045)) (node (lf 12685107381) (lf 8855446081551400173658) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348809) (lf 5534689831825006821388) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826908110942) (lf 999895880608383024) (lf 69826908110942) (lf 69826908110942)))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 1324114368157466630) (lf 8855473082258443518004) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125907571876035) (lf 1103473178237517846) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 8191246162823429537812) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 13758472325) (lf 1116991672963498036) (lf 13758472325) (lf 13758472325)) (node (lf 4228259887) (lf 9150666030031676768320) (lf 4228259887) (lf 4228259887)) (node (lf 118760746303684) (lf 16443179088) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040960227) (lf 909828290133966874) (lf 16040960227) (lf 16040960227))) (node (node (lf 10182981059645083369476) (lf 1144030862645379156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416606375) (lf 9150666036628746534988) (lf 12416606375) (lf 12416606375)) (node (lf 62128917192781) (lf 738665112659066888) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 909828290939273254) (lf 974899) (lf 974899))) (node (node (lf 6375858207) (lf 900814489246040108) (lf 6375858207) (lf 6375858207)) (node (lf 11732696719070832476190) (lf 8855473106447699329120) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709622493385) (lf 8781316788803793485836) (lf 123709622493385) (lf 123709622493385)) (node (lf 3252619) (lf 111063023091786) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 9150485882748046737466) (lf 12416491657) (lf 12416491657)) (node (lf 8412634141899923931268) (lf 1103472079396962336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 7305631311597431685142) (lf 1859747) (lf 1859747))) (node (node (lf 1433739) (lf 900825487919087680) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 9150539933640156676168) (lf 16040452263) (lf 16040452263)) (node (lf 14698520779) (lf 1103512763877933126) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 7453250305681208459296) (lf 1941709) (lf 1941709))) (node (node (lf 5972877333) (lf 139646433148939) (lf 5972877333) (lf 5972877333)) (node (lf 1107989974287270038) (lf 8855446078252865290324) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14698569923) (lf 101164197216264) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 999890383721447462) (lf 2040053) (lf 2040053))) (node (node (lf 10625756967207516225552) (lf 8486484153190006341676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371810785588751483038) (lf 1103458883646619656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 51683154018330) (lf 7010555458514021908492) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162383) (lf 7453376422963449479230) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 98965106622475) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 8855446063959214129210) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 1103486373316771876) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 882806692101259286) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 1144019867529101376) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 8486511190180933402696) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871693) (lf 7305577260705321746440) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 891800694129475616) (lf 16175194343) (lf 16175194343))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1026943867054456918) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098997070629994644) (lf 891787499989942280) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023655) (lf 8781559999676346351658) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 8043681235024925491252) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118368) (lf 1103503963624030216) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690001951) (lf 7453160227091591118868) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 909835981749305414) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 8265123228703135580212) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 1103478675661520916) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144037465621479582) (lf 7969786154746709934100) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1400971) (lf 900818890580885556) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 981890277923536960) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 1103489672657010736) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755045) (lf 82470352060438) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 1026932874555457612) (lf 10403111059) (lf 10403111059)) (node (lf 3557179428) (lf 1026932871938097228) (lf 3557179428) (lf 3557179428)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 62129789796432) (lf 1071957877390688292) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 103364428988556) (lf 1144046256076603504) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953559213) (lf 8855464095949909688410) (lf 12953559213) (lf 12953559213)) (node (lf 5973401673) (lf 6124985642184786214924) (lf 5973401673) (lf 5973401673)) (node (lf 140204310388927) (lf 972881985465417790) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 9372026952319524274228) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 1103489670912180246) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958062240) (lf 8191264177221939052564) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 253969) (lf 102263641784378) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8043699260418551283784) (lf 7449468971) (lf 7449468971)) (node (lf 118760746303624) (lf 134706147819630) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906463915) (lf 7453340374375221149722) (lf 15906463915) (lf 15906463915))) (node (node (lf 12147925125) (lf 123154631229526) (lf 12147925125) (lf 12147925125)) (node (lf 16577454265) (lf 1026937269984608340) (lf 16577454265) (lf 16577454265)) (node (lf 101553310987325458780586000) (lf 747672310303211528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 64877763379250) (lf 101166210678822) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14966595743) (lf 8855337969871575646252) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 9372026976508780085344) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454554312) (lf 6272586616372495335436) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 1071967774337515594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 8043735281518988918842) (lf 96768164659336) (lf 96768164659336)) (node (lf 1630279) (lf 134702523744288) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 720658410730946582) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695879) (lf 105562176667712) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 1026930672914841672) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043708269824413548682) (lf 134706147213392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 909828290536620064) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214764553) (lf 1080983766665396314) (lf 2214764553) (lf 2214764553)) (node (lf 12953526453) (lf 8855464092651374805076) (lf 12953526453) (lf 12953526453)) (node (lf 48933972254741) (lf 1071957875511640072) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 909828291207708714) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 8486529189186280128556) (lf 15100813457) (lf 15100813457)) (node (lf 4362584096) (lf 1103469878763061256) (lf 4362584096) (lf 4362584096)) (node (lf 122610245066907) (lf 972878683977744396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 909831585313407038) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 810742500255236140) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150620990736868098106) (lf 1417261) (lf 1417261)) (node (lf 1035941177416278150) (lf 134701181108260) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57731273252903) (lf 972878684648833046) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 109960491614280) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 8486529204579442917448) (lf 16174817457) (lf 16174817457)) (node (lf 129756131049612) (lf 8191020976244990836744) (lf 129756131049612) (lf 129756131049612)) (node (lf 140203907735783) (lf 8781559994178788212768) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627475) (lf 1080989264223535204) (lf 12550627475) (lf 12550627475)) (node (lf 32438948806682) (lf 1035953265466703958) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232641470487) (lf 8191264170624869285896) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121139288) (lf 101166881767472) (lf 8121139288) (lf 8121139288))) (node (node (lf 11476983971) (lf 8855337974269622157364) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1103464381473275916) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 7453178241490100633620) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 1071965570347958342) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9150566944242804670516) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128261) (lf 1103492969312894996) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 101165002522644) (lf 1843297) (lf 1843297))) (node (node (lf 9887797105876965343236) (lf 1008905281906409524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 8412697187890150195264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 1103500667773452336) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755017) (lf 6125039693076896153626) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 116557292945492) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 9150566957436944203852) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 7305631303900850290696) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107185) (lf 909817291662245924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 1548461) (lf 9150621008329054142554) (lf 1548461) (lf 1548461)) (node (lf 6510288981) (lf 7010429357724455305228) (lf 6510288981) (lf 6510288981)) (node (lf 140204243271870) (lf 972885284000301124) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 9150449853951027707962) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853765) (lf 1103500666028621846) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 8191327227616722354196) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 1035930175722176523) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8855355999663247949896) (lf 11879702699) (lf 11879702699)) (node (lf 50032947060803) (lf 1103490773510832196) (lf 50032947060803) (lf 50032947060803)) (node (lf 15235375275) (lf 8191264180520473935898) (lf 15235375275) (lf 15235375275))) (node (node (lf 954862087049461892) (lf 131948912230407) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259559) (lf 1144030862041071700) (lf 12819259559) (lf 12819259559)) (node (lf 101553901350691461164236816) (lf 7453250292487068925960) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 882796793409601574) (lf 2007219) (lf 2007219))) (node (node (lf 12819095703) (lf 954857684774584364) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 9371981942711529554020) (lf 140200686117023) (lf 140200686117023)) (node (lf 136354476007624) (lf 828752500785184780) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293449) (lf 999917876880851032) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1026922976333447226) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 134700912476192) (lf 56630687899719) (lf 56630687899719)) (node (lf 57181383196708) (lf 828753600967917590) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 7600842271574581133446) (lf 1035933476472012864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126800) (lf 1144024264971305032) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336231399437) (lf 134705073422430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 7453340377673756033056) (lf 1957999) (lf 1957999))) (node (node (lf 48379988181000) (lf 1117012563684425818) (lf 48379988181000) (lf 48379988181000)) (node (lf 16711688377) (lf 9150666041026793046100) (lf 16711688377) (lf 16711688377)) (node (lf 48384216432660) (lf 7453367386077380771848) (lf 48384216432660) (lf 48384216432660)) (node (lf 8523800679) (lf 7453340383171314171946) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 9372062976718496792620) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 1103478674856214536) (lf 106115691421857) (lf 106115691421857)) (node (lf 122060489179290) (lf 909804095912099852) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 891820485338775620) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 7527172407557188288576) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 1103489671985922086) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 7453367393773962166294) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 1026930675532202056) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8855473093253559795784) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 6124994647185017716744) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 828755800930730020) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539877081226) (lf 1144039659006836836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 1080990361923141718) (lf 105015911211163) (lf 105015911211163)) (node (lf 4353854988144777773126) (lf 999873890375827464) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 1121531563521802424) (lf 7453367408067613327408) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1351717) (lf 9150503893848021368884) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1103475376589717516) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 7453205263087864905748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 8781650087062056714310) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 118754235842640) (lf 90117)) (node (lf 55528894275589) (lf 981883680853770292) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 134699570298892) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195679) (lf 7453223277486374420500) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1138699) (lf 1116987274648551468) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 8486403099391829803072) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 134701315325990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 8191246163922941165590) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812111379) (lf 1080973870792310856) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 9372062992111659581512) (lf 1532083) (lf 1532083)) (node (lf 6375989323) (lf 7453160220494521352200) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 8191147092427720228900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805747853) (lf 1117019160754192486) (lf 10805747853) (lf 10805747853)) (node (lf 846779546229620890) (lf 1144050653250650198) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 48934106603593) (lf 999873891047030792) (lf 48934106603593) (lf 48934106603593)) (node (lf 16376496316) (lf 8191264192615101841456) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 1103466581167652886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332622901280) (lf 7453367392674450538516) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 13758505101) (lf 1116991671687872519) (lf 13758505101) (lf 13758505101)) (node (lf 1433647) (lf 9150611986836148224064) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 134703329247300) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 7453250302382673575962) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3556941829) (lf 1080980468130512980) (lf 3556941829) (lf 3556941829)) (node (lf 9002857884217955877012) (lf 9150611993433217990732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 720650714149552136) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175169712) (lf 855785095410728998) (lf 16175169712) (lf 16175169712))) (node (node (lf 6375596059) (lf 9150449846254446313516) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956063) (lf 8486529217773582450784) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288969) (lf 7969660049559096819724) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 8412616119798322495546) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182341) (lf 1103492969715548186) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 6125039690877872898070) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8412670170690432434248) (lf 12819226795) (lf 12819226795)) (node (lf 13893214411) (lf 1103500669249847366) (lf 13893214411) (lf 13893214411)) (node (lf 130857051963562) (lf 7305658338692754096160) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 86871553228934) (lf 136347495612427) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577257623) (lf 9371927890719907987540) (lf 16577257623) (lf 16577257623)) (node (lf 14698586323) (lf 882806691161735176) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8191264187117543702566) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293663) (lf 1026915279752052780) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551866527) (lf 9372026979807314968678) (lf 140200551866527) (lf 140200551866527)) (node (lf 50033349713947) (lf 828755799320117260) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 130854232637544) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 8486484160886587736122) (lf 11745468587) (lf 11745468587)) (node (lf 113812943986883) (lf 1103475378200330276) (lf 113812943986883) (lf 113812943986883)) (node (lf 1099004218327990436) (lf 7453250300183650320406) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5435957261) (lf 1116998269764829248) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 9150566955237920948296) (lf 16174686383) (lf 16174686383)) (node (lf 43985633050636) (lf 630578721601978376) (lf 43985633050636) (lf 43985633050636)) (node (lf 13503584177088541343790) (lf 8191237162221244547104) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10404224882845061103626) (lf 1080987065200279648) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 1080983764853276758) (lf 16711688377) (lf 16711688377)) (node (lf 1098997070630109380) (lf 891787498379329544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2040055) (lf 7969903260431649685546) (lf 2040055) (lf 2040055))) (node (node (lf 2886000675) (lf 7527172400960118521908) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 1103492968507588616) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825498701915) (lf 972854492306014220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 972885278631592004) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 548871) (lf 548871)) (node (lf 12148056227) (lf 1080962874132316212) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 1103469879568367636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612319) (lf 828755799856988180) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 614411) (lf 837768496066019380) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 954868679890862144) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 134701583761450) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 8191264178321450680342) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10403094675) (lf 1117002668079775816) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150539935839179931724) (lf 12550824083) (lf 12550824083)) (node (lf 7449862223) (lf 675614717875765256) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 972878685588357156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87971266199692) (lf 1117024658043895920) (lf 87971266199692) (lf 87971266199692)) (node (lf 12685107373) (lf 9150593986731289870426) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826908110910) (lf 999895881279586352) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 1324114368627269638) (lf 9150620987438333214772) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747289283) (lf 1103475377260806166) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101313240) (lf 891794097059708948) (lf 15101313240) (lf 15101313240))) (node (node (lf 112711552835717) (lf 1144013270727770164) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 9372062987713613070400) (lf 7449485359) (lf 7449485359)) (node (lf 972888033719779464) (lf 134704671424600) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960203) (lf 972878684917268506) (lf 16040960203) (lf 16040960203))) (node (node (lf 12147925139) (lf 119855827861590) (lf 12147925139) (lf 12147925139)) (node (lf 12416606359) (lf 9372062994310682837068) (lf 12416606359) (lf 12416606359)) (node (lf 62127843418129) (lf 828753600028393480) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 101166210482214) (lf 811091) (lf 811091))) (node (node (lf 10805829787) (lf 8043681230626878980140) (lf 10805829787) (lf 10805829787)) (node (lf 12953575611) (lf 9150621011627589025888) (lf 12953575611) (lf 12953575611)) (node (lf 136904298930389) (lf 828744804203675660) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293443) (lf 972888582535184458) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 12416589961) (lf 9371846811632964010042) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 1103473178908606496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7453205264187376533526) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 918839882200645639) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 9371900862525073948744) (lf 16040583343) (lf 16040583343)) (node (lf 13893198019) (lf 134703731245130) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 7453277327278972731424) (lf 1941677) (lf 1941677))) (node (node (lf 2214780937) (lf 139647305891926) (lf 2214780937) (lf 2214780937)) (node (lf 1107986675349635222) (lf 9150593983432754987092) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14698569875) (lf 972878683709308936) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 8781650069469870669862) (lf 2007269) (lf 2007269))) (node (node (lf 12953329823) (lf 8855419034664868462636) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 1103463281693196296) (lf 1581121) (lf 1581121)) (node (lf 50033282596890) (lf 7453277316283856453644) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211535) (lf 909831583702794302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 9060401163) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 9150593969139103825978) (lf 11745452195) (lf 11745452195)) (node (lf 927851487757353094) (lf 1103489671851704356) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029942616135) (lf 891813891356016662) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8855446071655795523656) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 7453151213295266594824) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734831) (lf 909815091028377632) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579283) (lf 1117015862219309152) (lf 10671579283) (lf 10671579283)) (node (lf 34088820293674) (lf 1035951066443415638) (lf 34088820293674) (lf 34088820293674)) (node (lf 52232775721031) (lf 8781541966586139164680) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 909828291610361904) (lf 2039929) (lf 2039929))) (node (node (lf 11476967587) (lf 8265042163909842763828) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305052832) (lf 134699302060040) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69825498701903) (lf 7969669061156398088212) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 972886377069412422) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8412697181293080428596) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 134702523645972) (lf 55530505183301) (lf 55530505183301)) (node (lf 9371954918371161129118) (lf 855785094202769428) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1663115) (lf 900818890849321012) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 1026926274868330560) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 1103490772168654896) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273498697) (lf 8191327228716233981974) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 1035940071326973963) (lf 12013723795) (lf 12013723795)) (node (lf 3557179412) (lf 1117004865827684428) (lf 3557179412) (lf 3557179412)) (node (lf 14966972615) (lf 8191047997842755108872) (lf 14966972615) (lf 14966972615)) (node (lf 62129789796400) (lf 7453340379872779288612) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 103364831641740) (lf 1144050653250650119) (lf 103364831641740) (lf 103364831641740)) (node (lf 1581245) (lf 9150612001129799385178) (lf 1581245) (lf 1581245)) (node (lf 8120901719) (lf 6272559594774731063308) (lf 8120901719) (lf 8120901719)) (node (lf 140204310257855) (lf 999903583229689918) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 9372062981116543303732) (lf 1892519) (lf 1892519)) (node (lf 125907840344261) (lf 1103490770423824406) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101264032) (lf 8781559987581718446100) (lf 15101264032) (lf 15101264032))) (node (node (lf 647185) (lf 981886982677020730) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 8265060189303468556360) (lf 4228243495) (lf 4228243495)) (node (lf 118760746287240) (lf 1103492972131467326) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040878283) (lf 882790196339834906) (lf 16040878283) (lf 16040878283))) (node (node (lf 14295408773) (lf 125353386082390) (lf 14295408773) (lf 14295408773)) (node (lf 12416508055) (lf 1035944469373567060) (lf 12416508055) (lf 12416508055)) (node (lf 101553901283135817486237712) (lf 7969741112153366380552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 10671579287) (lf 9150485875051465343020) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 9372063005305799114848) (lf 12953575583) (lf 12953575583)) (node (lf 123159866671304) (lf 7453178237092054122508) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178761) (lf 118759604551760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 101166211170440) (lf 9150539925943575281722) (lf 101166211170440) (lf 101166211170440)) (node (lf 43435608825923) (lf 1103489671583268896) (lf 43435608825923) (lf 43435608825923)) (node (lf 57181383442500) (lf 828752501456273430) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433759) (lf 981890280943468608) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 1035937872303800392) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 1103503968992739416) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 972878685319921696) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959253) (lf 1117012562409111559) (lf 5972959253) (lf 5972959253)) (node (lf 1515701) (lf 9150611997831264501844) (lf 1515701) (lf 1515701)) (node (lf 48384216547396) (lf 7305766411889671651336) (lf 48384216547396) (lf 48384216547396)) (node (lf 8523817079) (lf 972878685991010346) (lf 8523817079) (lf 8523817079))) (node (node (lf 15101075617) (lf 9150611975841031946284) (lf 15101075617) (lf 15101075617)) (node (lf 35738289045536) (lf 1103472077786349576) (lf 35738289045536) (lf 35738289045536)) (node (lf 122610245001371) (lf 101164465848332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 8781560010671462629438) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 837764098019508268) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9150666026733141884986) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035941177349128326) (lf 1103478676869480486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 999900282413105174) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 981894679258415176) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 8855464086054305038408) (lf 16174686353) (lf 16174686353)) (node (lf 1062962225558880396) (lf 666607518621007880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735759) (lf 8191327234213792120864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14698111123) (lf 1117018059967332359) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559979) (lf 1080989262411497558) (lf 105016045559979) (lf 105016045559979)) (node (lf 47834326425623) (lf 909801898499457032) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121024600) (lf 1071957878195994672) (lf 8121024600) (lf 8121024600))) (node (node (lf 12013887651) (lf 9150485879449511854132) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1103469879031496716) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 6493974571253223391252) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 8191327255104513048646) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 9371927873127721943092) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150469) (lf 134700107169812) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690018385) (lf 972878684514615316) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 1026919680415924276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 8855419045659984740416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 1103503966308384816) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642341) (lf 7453205266386399789082) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 116557561380948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9371927886321861476428) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 7453205256490795139080) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186156) (lf 828755801064947750) (lf 16175186156) (lf 16175186156))) (node (node (lf 4228128799) (lf 9150395803058917769260) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 9371981937213971415130) (lf 1564735) (lf 1564735)) (node (lf 66526426865737) (lf 7231790286609372577804) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243140798) (lf 999906881764573252) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 7527172404258653405242) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 134700241584150) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 972858890352525332) (lf 1876195) (lf 1876195))) (node (node (lf 81605370723245044590002182) (lf 1035930178205564986) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 9150503904843137646664) (lf 11879702695) (lf 11879702695)) (node (lf 99739700883462732043010058) (lf 134703328395332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 909811794104107034) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1237015) (lf 131950455947350) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 8265123246295321624660) (lf 12819259543) (lf 12819259543)) (node (lf 1728595) (lf 765686710423339016) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7453376409769309945894) (lf 2023651) (lf 2023651))) (node (node (lf 14966579351) (lf 8265096202707324796972) (lf 14966579351) (lf 14966579351)) (node (lf 12819325103) (lf 9150666049822886068324) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454554312) (lf 7453223273088327909388) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 118759604682840) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1080966172667199546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98530627489893313900199942) (lf 1103500666699710496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 7453232285785140805654) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187857) (lf 1035933474257109003) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 8265123239698251857992) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535388872717) (lf 134706147213416) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 8191210140623480274976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48380659269640) (lf 1144034161180262490) (lf 48380659269640) (lf 48380659269640)) (node (lf 2039993) (lf 9372062998708729348180) (lf 2039993) (lf 2039993)) (node (lf 119311307530437) (lf 882780299124572168) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 7453367404769078444074) (lf 8523800663) (lf 8523800663))) (node (node (lf 2617548835) (lf 8043618184630142189620) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 134702523547656) (lf 106115691389105) (lf 106115691389105)) (node (lf 120410617757850) (lf 7969903243938975268876) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 909834883848290372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 981879286095626284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299309604) (lf 7822320312737077985344) (lf 26391299309604) (lf 26391299309604)) (node (lf 57729259987013) (lf 1103490771497566246) (lf 57729259987013) (lf 57729259987013)) (node (lf 127008828350631) (lf 7969876227838769135638) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 1035937874518523976) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 9150620998433449492552) (lf 1482931) (lf 1482931)) (node (lf 5436465223) (lf 6272568599774962565128) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797013) (lf 1080990363466727526) (lf 10805797013) (lf 10805797013)) (node (lf 102816351084699) (lf 1117019159478976598) (lf 102816351084699) (lf 102816351084699)) (node (lf 4353854988144777773078) (lf 74773770665992) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 136905573990584) (lf 7453376415266868084784) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 29140078338083) (lf 954862082821095476) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 1103478675124649996) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424664121374) (lf 7969714097152671875092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 972888576092667978) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 122052770775120) (lf 155653)) (node (lf 10773348923200854310916) (lf 1008905279020646452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1103500665357533196) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862863) (lf 738671708118220820) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 106507) (lf 1116987273641295883) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8855337980866691924032) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 1103512761730449446) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 891795196571336726) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812127763) (lf 1080973869248479243) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 954875276960628812) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 675614716265152520) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 891813892295540772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12684894357) (lf 1144040757645852683) (lf 12684894357) (lf 12684894357)) (node (lf 855786745484361882) (lf 8412724223781565628506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882133) (lf 8781650052977196253192) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 909823888732012592) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 1324083581831888902) (lf 8855464075059188760628) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 112713432342723) (lf 1103469879702585366) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332622835744) (lf 7453376399873705295892) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 112711552868493) (lf 1116991672695062580) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9371972915721065496640) (lf 3288719403) (lf 3288719403)) (node (lf 119310502125705) (lf 134703463465030) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044872) (lf 765696606027989018) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5704687637) (lf 1117009264881107028) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 8855473095452583051340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 7453223270889304653832) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 882806693175001126) (lf 974947) (lf 974947))) (node (node (lf 4228112407) (lf 7527172396562072010796) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 9150612004428334268512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120967257) (lf 8191020978444014092300) (lf 8120967257) (lf 8120967257)) (node (lf 3195139) (lf 108864000032838) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 8486403096093294919738) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 1103500666297057306) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 6493974572352735019030) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 900825487650652224) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8486457146985404858440) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221763) (lf 1103503967784779846) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974509) (lf 7453232291282698944544) (lf 1974509) (lf 1974509))) (node (node (lf 2214780949) (lf 136348770959446) (lf 2214780949) (lf 2214780949)) (node (lf 855785096216887446) (lf 8412724220483030745172) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14295916739) (lf 891813890416492552) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 909818391173873702) (lf 1728691) (lf 1728691))) (node (node (lf 6509830161) (lf 1116987273641639980) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 9372063008604333998182) (lf 17114325167) (lf 17114325167)) (node (lf 51683154083914) (lf 7453250294686092181516) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293453) (lf 7453367415764194721854) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 9150566947541339553850) (lf 102815948431523) (lf 102815948431523)) (node (lf 127007083520195) (lf 1103478676735262756) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074083391570215076) (lf 7453277321781414592534) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731785) (lf 1116998268757737483) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 9371927884122838220872) (lf 12953460909) (lf 12953460909)) (node (lf 130305886871749) (lf 6493920521460625080328) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332299202606) (lf 7969885240535582031904) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10404368998033136959498) (lf 1117015860944044039) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1531963) (lf 1117012562409111638) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109332) (lf 7969885227341442498568) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783975) (lf 8191264189316566958122) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 7822320306140008218676) (lf 3422871587) (lf 3422871587)) (node (lf 106115288670369) (lf 134699301863432) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001999) (lf 6493929535256949604372) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 999906876395864132) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 1116991671688151092) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479630) (lf 7453250299084138692628) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1155211) (lf 864790093561856052) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 9150539929242110165056) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 134702523875376) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870067985174806694) (lf 909809595080851478) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 1144024265575612488) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 981896874993303628) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 8781325793804024987656) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 999900283352629284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103364831690900) (lf 1117024657037197323) (lf 103364831690900) (lf 103364831690900)) (node (lf 1548475) (lf 9371954915616207143002) (lf 1548475) (lf 1548475)) (node (lf 6510288983) (lf 5903624713299868942348) (lf 6510288983) (lf 6510288983)) (node (lf 69826907979838) (lf 909831590682116158) (lf 69826907979838) (lf 69826907979838)))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 9371981916323250487348) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 1103478675795738646) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709958062240) (lf 909808493958610964) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 13758734477) (lf 864793392096739386) (lf 13758734477) (lf 13758734477)) (node (lf 3154468903) (lf 7822338331533634011208) (lf 3154468903) (lf 3154468903)) (node (lf 110514207752328) (lf 134705074077790) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960171) (lf 999900282681540634) (lf 16040960171) (lf 16040960171))) (node (node (lf 14295408787) (lf 119856096297046) (lf 14295408787) (lf 14295408787)) (node (lf 12819308711) (lf 981901273039814740) (lf 12819308711) (lf 12819308711)) (node (lf 62128917192777) (lf 7305658325498614562824) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 972878685722574886) (lf 811059) (lf 811059))) (node (node (lf 10805829783) (lf 8265042159511796252716) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405471) (lf 9371981940512506298464) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026697) (lf 7453160222693544607756) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 999910180299456586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 828759099600830600) (lf 8855355991966666555450) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 1103475377931894816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264549) (lf 7969714098252183502870) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 981894675970048072) (lf 1450033) (lf 1450033)) (node (lf 14698537163) (lf 134704670638160) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 882806692772347936) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972959255) (lf 1026940571136852058) (lf 5972959255) (lf 5972959255)) (node (lf 1107989974287171734) (lf 9371954912317672259668) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 981901281160872082) (lf 999900281473581064) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 828759099868315690) (lf 2007253) (lf 2007253))) (node (node (lf 15100813471) (lf 9150566939844758159404) (lf 15100813471) (lf 15100813471)) (node (lf 35738356162593) (lf 1103464381204840456) (lf 35738356162593) (lf 35738356162593)) (node (lf 423388398255423514) (lf 909828289194442764) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3244303) (lf 7969903271426765963326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 126452897726475) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 9371954898024021098554) (lf 12550758563) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 134701180911652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 909828289865531414) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 954873081494143048) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 9150593976835685220424) (lf 132504104607917) (lf 132504104607917)) (node (lf 129756131049668) (lf 666607517010395144) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194319) (lf 8191264183819008819232) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550660251) (lf 1144037459715145824) (lf 12550660251) (lf 12550660251)) (node (lf 34088820293658) (lf 1080987063388209238) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232775720983) (lf 909801896888844296) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528373178456) (lf 101166881570864) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12013838499) (lf 8412616116499787612212) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 1103512759717183496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825498701855) (lf 8191029990041315360788) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 999907975236288582) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8486484157588052852788) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 1103489670777962516) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621381278) (lf 891813891221798932) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1155085) (lf 918833289358835764) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1080969471202082880) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1103492971191943216) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 972859989864153110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 1080976070084001868) (lf 14161207443) (lf 14161207443)) (node (lf 29140413874196) (lf 1144026463994560588) (lf 29140413874196) (lf 29140413874196)) (node (lf 16040714439) (lf 6493974564656153624584) (lf 16040714439) (lf 16040714439)) (node (lf 62129789599792) (lf 8191210142822503530532) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1302559) (lf 1144050653854679160) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9371972930014716657754) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203773386943) (lf 104465953521726) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 7379562422871689527354) (lf 15503515811) (lf 15503515811)) (node (lf 112713432342661) (lf 1103492969447112726) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 972858889278717972) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 1008908580441292858) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 8412634141893413404744) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 134702925742142) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 909811792493494298) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295670933) (lf 126452897726550) (lf 14295670933) (lf 14295670933)) (node (lf 16577405095) (lf 1080980466318360660) (lf 16577405095) (lf 16577405095)) (node (lf 101553901350691461298487312) (lf 747672311913824264) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 7453340380972290916390) (lf 2007267) (lf 2007267))) (node (node (lf 12819095707) (lf 918828887755554860) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 8855473108646722584676) (lf 17114341567) (lf 17114341567)) (node (lf 136354476007636) (lf 6272613637970259607564) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 12348883024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275464) (lf 981886979388653626) (lf 101166882275464) (lf 101166882275464)) (node (lf 47834058006599) (lf 1103490771094913056) (lf 47834058006599) (lf 47834058006599)) (node (lf 57181383442468) (lf 7453223278585886048278) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695903) (lf 1026926277217255488) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 1080973869248593992) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 134704670769240) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 999900283084193824) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972860937) (lf 1117012563415990362) (lf 5972860937) (lf 5972860937)) (node (lf 16711622837) (lf 8855473099850629562452) (lf 16711622837) (lf 16711622837)) (node (lf 48384216547348) (lf 7453340364479616499720) (lf 48384216547348) (lf 48384216547348)) (node (lf 8121147495) (lf 999900283755282474) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454609) (lf 9150620983040286703660) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362469408) (lf 1103473177297993736) (lf 4362469408) (lf 4362469408)) (node (lf 122060489244874) (lf 1071957875780075532) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195157) (lf 891820483728162884) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 864785695515344940) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 9372026955618059157562) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 134702523793446) (lf 1646665) (lf 1646665)) (node (lf 4353927054535982596166) (lf 101165136936982) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 11879456909) (lf 1008916276754251848) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 9150611991234194735176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 129756131000460) (lf 5903633718300100444168) (lf 129756131000460) (lf 129756131000460)) (node (lf 140203907735727) (lf 828753601907441700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14698373275) (lf 1117018059967332363) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276715) (lf 1117018059967332438) (lf 105015911276715) (lf 105015911276715)) (node (lf 65427317907527) (lf 8781559980984648679432) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905708437720) (lf 7305766433879904206896) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15235113123) (lf 9371846808334429126708) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 828750302298767380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 972886378143219782) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3244351) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8855446060660679245876) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1103500665894404116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 999900282278887444) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797121270329483274) (lf 1035926877187244043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709976289488486540) (lf 9150566950839874437184) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 134701986414640) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227529) (lf 7453223280784909303834) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 1026937272601968724) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 9150593979034708475980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434573) (lf 720650712538939400) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990128) (lf 7453250308979743342630) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6375612447) (lf 8043618180232095678508) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244527) (lf 9150666044325327929434) (lf 35738356244527) (lf 35738356244527)) (node (lf 5973385289) (lf 7305577262904345001996) (lf 5973385289) (lf 5973385289)) (node (lf 140203706269886) (lf 909835988728627270) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 7822320309438543102010) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 1103512760656707606) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 8781650059574266019860) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 1080966174479351866) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 954873077937373256) (lf 12819243183) (lf 12819243183)) (node (lf 12175202411205714526218) (lf 1103500669115629636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 972862188887408666) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5838725143) (lf 131948912230411) (lf 5838725143) (lf 5838725143)) (node (lf 12819161239) (lf 8412697198885266473044) (lf 12819161239) (lf 12819161239)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8191246172719034187814) (lf 2023635) (lf 2023635))) (node (node (lf 14966841503) (lf 9150539918246993887276) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 9372026978707803340900) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 8191093036038052151308) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 1116994970223034426) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 98531217785703672605851654) (lf 134700912672800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 7969741119849947774998) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1140957193) (lf 1035933476740448320) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8412697192288196706376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099844) (lf 5460866824533992112136) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856897103) (lf 7305793446681575456800) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1008926169741606998) (lf 12953526453) (lf 12953526453)) (node (lf 119311307530389) (lf 7969876220142187741192) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 882798992432857130) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 9150422829054728552500) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 1103486371437723656) (lf 106115691389089) (lf 106115691389089)) (node (lf 999919527894007962) (lf 8191264172823892541452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 972885277557784644) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490004101) (lf 1026915282369413164) (lf 13490004101) (lf 13490004101)) (node (lf 26391299309580) (lf 8043681241621995257920) (lf 26391299309580) (lf 26391299309580)) (node (lf 40136939708425) (lf 1103492970520854566) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 7453376400973216923670) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 792721505079361672) (lf 1035937872303685643) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550840499) (lf 9371981927318366765128) (lf 12550840499) (lf 12550840499)) (node (lf 6376005711) (lf 6493929528659879837704) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 8191120070829955956772) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805797005) (lf 1080990361923141643) (lf 10805797005) (lf 10805797005)) (node (lf 855787295844221098) (lf 1144040757645852758) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 4353854987594686316566) (lf 8191327221019652587528) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 2007277) (lf 891809490222497840) (lf 2007277) (lf 2007277))) (node (node (lf 55528357404707) (lf 8265096207105371308084) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161584323) (lf 134702523580428) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424395685918) (lf 8191075026037589147668) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 972888577166475338) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 999917871512141912) (lf 286725)) (node (lf 10773348927598900822020) (lf 1026919677798563892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 134699570495500) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 828753600833699860) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 221195) (lf 1116987274916986924) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 9150485886046581620800) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964745) (lf 1103478677137915946) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 909809593470238742) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5570256915) (lf 1080973871060746312) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 8265096220299510841420) (lf 1466515) (lf 1466515)) (node (lf 6375989319) (lf 7969669054559328321544) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 909828290805055524) (lf 1974385) (lf 1974385))) (node (node (lf 12684894349) (lf 1144040758518464614) (lf 12684894349) (lf 12684894349)) (node (lf 12953559227) (lf 8486511200076538052698) (lf 12953559227) (lf 12953559227)) (node (lf 5973401685) (lf 1071931485487693832) (lf 5973401685) (lf 5973401685)) (node (lf 69826438225983) (lf 8781560002974881234992) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 1103472078725873686) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332220182560) (lf 891794095449096212) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 11610988677) (lf 1116991671687872523) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 9150620994035402981440) (lf 3288719399) (lf 3288719399)) (node (lf 119310502109321) (lf 134703731900490) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860028488) (lf 7453277323980437848090) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 46732801122309) (lf 1117009265149542484) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819308723) (lf 9150621000632472748108) (lf 12819308723) (lf 12819308723)) (node (lf 62127843418185) (lf 738665111048454152) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 891813892429758502) (lf 974931) (lf 974931))) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719620923834398) (lf 9371972933313251541088) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8120901705) (lf 666609717644263436) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 8855337977568157040698) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 134700510019610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 828750302432985110) (lf 1859779) (lf 1859779))) (node (node (lf 1302667) (lf 900825483422728203) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8855392028460266979400) (lf 12819226791) (lf 12819226791)) (node (lf 13758980291) (lf 134703462809670) (lf 13758980291) (lf 13758980291)) (node (lf 1941733) (lf 8191102054232423186464) (lf 1941733) (lf 1941733))) (node (node (lf 1543675913) (lf 139647037456470) (lf 1543675913) (lf 1543675913)) (node (lf 1107989974287270054) (lf 8486511196778003169364) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14295916691) (lf 909828288926007304) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 999890383050244134) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6510092321) (lf 1144008871808516140) (lf 6510092321) (lf 6510092321)) (node (lf 17114325151) (lf 9372063014101892137072) (lf 17114325151) (lf 17114325151)) (node (lf 51683154083866) (lf 828759097855049740) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326221) (lf 882809987549134910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 9371927876426256826426) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 134702523777060) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820014244) (lf 855785094336987158) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 8412724213885960978504) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 828743704423596040) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 8191246169420499304480) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404369013426501148682) (lf 1117015861950873696) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638576115739) (lf 1144034160575987798) (lf 34638576115739) (lf 34638576115739)) (node (lf 1098995421161226388) (lf 8191246156226359771144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2089207) (lf 909820590197129258) (lf 2089207) (lf 2089207))) (node (node (lf 6644097059) (lf 900818887292551220) (lf 6644097059) (lf 6644097059)) (node (lf 869299194305118384) (lf 1103500665089097736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825498701911) (lf 828744804740546580) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 1071964470836527172) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 1144013269855027252) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 1103473178103300116) (lf 55530505150531) (lf 55530505150531)) (node (lf 1008928926708908190) (lf 7453277320681902964756) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1269899) (lf 864790093830291508) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9371900858127027437632) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 1103486374122078256) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 8781559988681230073878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 112159246434380) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 1008918473160179788) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 101166076461092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103364831690892) (lf 1117024658312331376) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953559221) (lf 8486529214475047567450) (lf 12953559221) (lf 12953559221)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310388959) (lf 104465953325118) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 1433767) (lf 9150666023434607001652) (lf 1433767) (lf 1433767)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101313184) (lf 7969903248337021779988) (lf 15101313184) (lf 15101313184))) (node (node (lf 7527046280383705464964) (lf 900822189115768890) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 918844280918343752) (lf 4228243499) (lf 4228243499)) (node (lf 972888033719779464) (lf 16443179112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906660523) (lf 101165405372442) (lf 15906660523) (lf 15906660523))) (node (node (lf 117110136283283) (lf 123154362794070) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819308695) (lf 1008922871206690900) (lf 12819308695) (lf 12819308695)) (node (lf 101553901350691461298487368) (lf 7453232278088559411208) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 12819112095) (lf 8486403088396713525292) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117051) (lf 9150666047623862812768) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904298930377) (lf 5903651734897633214476) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326211) (lf 111063023288394) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 101166882275492) (lf 9150503897146556252218) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412670172896167501956) (lf 1103478676466827296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 55531981545509) (lf 8191075027137100775446) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433735) (lf 954868683447631936) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 1008916274136924232) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698504387) (lf 16442523728) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 891813892027105312) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972877321) (lf 1035947767908483083) (lf 5972877321) (lf 5972877321)) (node (lf 1107989973884518550) (lf 8486529211176512684116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1744981) (lf 101164197412872) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 7453277332776530870314) (lf 2007221) (lf 2007221))) (node (node (lf 12953329809) (lf 9150593961442522431532) (lf 12953329809) (lf 12953329809)) (node (lf 4362584112) (lf 1103466580228128776) (lf 4362584112) (lf 4362584112)) (node (lf 122610245066955) (lf 101164465651724) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 8191264200311683235902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 131950724382727) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 9150611983537613340730) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035937878814244998) (lf 1103500666968145956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 65427989127207) (lf 101165136740374) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5436219409) (lf 109960223178824) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 9371954905720602493000) (lf 12953460881) (lf 12953460881)) (node (lf 112713499443340) (lf 7969660047360073564168) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194287) (lf 909815092638990368) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698143899) (lf 1035953265466703883) (lf 14698143899) (lf 14698143899)) (node (lf 34088820228122) (lf 1117015860944044118) (lf 34088820228122) (lf 34088820228122)) (node (lf 48934106488855) (lf 7969903241739952013320) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121139304) (lf 972878686393663536) (lf 8121139304) (lf 8121139304))) (node (node (lf 15235063971) (lf 8486403092794760036404) (lf 15235063971) (lf 15235063971)) (node (lf 869298094524989600) (lf 1103463281961631756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 52232909938767) (lf 675621314945531924) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 108858631127110) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 8855419039062914973748) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1103490770289606676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530023070) (lf 909828289731313684) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 9887652990688889487364) (lf 98965106901044) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 1116998268757917760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 134701986218032) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243913) (lf 8781650060673777647638) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 1117004867103031372) (lf 12013756563) (lf 12013756563)) (node (lf 3557064724) (lf 8412697194487219961932) (lf 3557064724) (lf 3557064724)) (node (lf 16040845519) (lf 828750301493461000) (lf 16040845519) (lf 16040845519)) (node (lf 62129386946608) (lf 909817290051633188) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 2214846491) (lf 1144050654123114616) (lf 2214846491) (lf 2214846491)) (node (lf 1548469) (lf 8855473103149164445786) (lf 1548469) (lf 1548469)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 909834889216999492) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 8043645209526441345082) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 134700241387542) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 81370840432660) (lf 6913040483) (lf 6913040483))) (node (node (lf 647199) (lf 1026922978950807610) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8486421118188385828936) (lf 7449600047) (lf 7449600047)) (node (lf 50033081294923) (lf 134702925938750) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040681643) (lf 7969903251635556663322) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283269) (lf 126450683002891) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577405079) (lf 1117009263874195540) (lf 16577405079) (lf 16577405079)) (node (lf 101553901350691461298454544) (lf 7305676339897124077576) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 7453367402570055188518) (lf 2007251) (lf 2007251))) (node (node (lf 14966579355) (lf 9150503889449974857772) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117039) (lf 9150621013826612281444) (lf 140200686117039) (lf 140200686117039)) (node (lf 136354006204616) (lf 7453205258689818394636) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 130854232637520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 101166882259080) (lf 1008908577555529786) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630151028807) (lf 1103492970118201376) (lf 56630151028807) (lf 56630151028807)) (node (lf 55531914428452) (lf 738672807629848598) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695919) (lf 1026926277485690944) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 1117002666804428872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 1103512765085892696) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 101165808025632) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959241) (lf 1117012562409111563) (lf 5972959241) (lf 5972959241)) (node (lf 1581241) (lf 9150621005030519259220) (lf 1581241) (lf 1581241)) (node (lf 46734747664404) (lf 7305793433487435923464) (lf 46734747664404) (lf 46734747664404)) (node (lf 8121147479) (lf 101166479114282) (lf 8121147479) (lf 8121147479))) (node (node (lf 1008911880453079184) (lf 9150666019036560490540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421873) (lf 1103475376321282056) (lf 106115691421873) (lf 106115691421873)) (node (lf 122060489244826) (lf 7453340366678639755276) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 7969885260326791331908) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 900814492802809900) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 1103486373450989606) (lf 44535120453701) (lf 44535120453701)) (node (lf 4353927054535982596134) (lf 7453340372176197894166) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 10805715081) (lf 1026930675263766600) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 9371972920119112007752) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 6051207670890045292552) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7453232293481722200100) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 1117018061242564708) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 1144039658134208598) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641372183) (lf 972852292208951304) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 7453340386469849055280) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8338730055520019054755) (lf 7822338320538517733428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1103473177566429196) (lf 5033746499) (lf 5033746499)) (node (lf 69825364418591) (lf 7305631310497920057364) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227941) (lf 999907975907491910) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150593965840568942644) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 134700107366420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 101165002719252) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9731940485) (lf 1035926879670681652) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 9371927879724791709760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 3837319128084159971396) (lf 1103512762401538096) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 66527500738633) (lf 828753601236353050) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3556941843) (lf 1035944469373550603) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759956) (lf 8486529206778466173004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 7969714090555602108424) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124990128) (lf 828759099599880230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2080595991) (lf 9150422824656682041388) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 9372026973210245202010) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901717) (lf 7453151215494289850380) (lf 8120901717) (lf 8120901717)) (node (lf 1148553160883421374) (lf 108863999836230) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 900822185827434554) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289221) (lf 1103469879971020826) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 6125012669280108625942) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 1116994971229945914) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8043735289215570313288) (lf 16040468655) (lf 16040468655)) (node (lf 12175256455500821782538) (lf 134703328591940) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 7453223284083444187168) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10256777031044682629126) (lf 131950724382806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454247) (lf 8855419056655101018196) (lf 16577454247) (lf 16577454247)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 909818389563260966) (lf 2023603) (lf 2023603))) (node (node (lf 8191210140627843104918) (lf 981879282807259180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 9372063007504822370404) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 828753600296828940) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 122058139566174) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 1144016568389910586) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 98531217821735768226848774) (lf 1103512761327796256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820260036) (lf 8191102048734865047574) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 2214731789) (lf 1080969472745799744) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333661712) (lf 8486484168583169130568) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 43985633099788) (lf 7305541231908302716936) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856897071) (lf 7453367399271520305184) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738740763) (lf 1035951066443415563) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184565) (lf 1026940568519524438) (lf 136902151184565) (lf 136902151184565)) (node (lf 117112149942421) (lf 882780300735184904) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 7453376411968333201450) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422855203) (lf 7379562419573154644020) (lf 3422855203) (lf 3422855203)) (node (lf 106115691323553) (lf 1103489669972656136) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 909804097522712588) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 107759119499332) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490069641) (lf 1035922479140667403) (lf 13490069641) (lf 13490069641)) (node (lf 24741830492172) (lf 8265042170506912530496) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933703852103) (lf 134701315129382) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 891795194960723990) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 1035937874786959432) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 9150666034429723279432) (lf 12148170915) (lf 12148170915)) (node (lf 7449747535) (lf 828744803935240200) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 828759099465662500) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684894363) (lf 1117019160485757030) (lf 12684894363) (lf 12684894363)) (node (lf 855787295844221082) (lf 1117024657037197398) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777753) (lf 972852293282758664) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 909823887121399856) (lf 2007229) (lf 2007229))) (node (node (lf 55528894275619) (lf 9150539922645040398388) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 1103489670241091596) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 720657311219318804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 8781623067663315697738) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p37882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c0ed84fb22b945d67a8917522f703bc7b051798dae13b28bac105010e01b484d8801109e1f443ee87e9017604fc27b818302ca38342de85ef02923d947b18629206d44ce3878f60a13701b412491331df51ff6154917503c60224036909b0ffa218c404825d04e645de74e82491d5145d60f1808905520da4130880910c61ff403682a9213545c68b88ea0a2e703bc79f51719cb604140d08f1d06d2022415481630fce2174405826103ba3bdc1248f28a2df1c3c79f5169810e45a22f9c81f217204fc2f987dd10420ea240fc5f10bde207a8b6c14b028e3b148b5c1831c1111ce03b8472a2d305a4878d0f104c1459e34b8f66a2cb18a40d88614a2271bac3ce50f1a1e21f9a410c84f10412076159806d0342444c84d87fd10c6207241ec82310791f8643287e0a2c702140708279008e025a8b0c243069d089e43188670fee1ff44088205044e1a3c16c515f806a11328aec6712139456e0d680d8a2b300dc22650dba1b609828abc5130d19455613c80e12131454e3288bb4a2a301b411347cf8f9e02ea3d4c06d0f51453e12583e8a29b15dc586514ba196026a8a4c2e101b1451e17180d8a28b1c342995143905a1eca8a0c425095944fe1fb84c0a27b0ab484d513b905e20ee433883aa273024415c80d88f9301a405d87c910ca1ecc03d8007213944de03a82bb01b144d62478530a25f0684043912ea267076c11251318a2e185a897c105217144b601e809aa25713e403483f709061172894c0e70a0e19c488d5127907e14ca859c4fd2165449615690b28fa71f4c05d51238f0e0ea2890c0bb0f9221943d9807a86cf0d9c398511f8c3a40aa88ec7b71085446e244883180d220c240fc0bb0f9e217440f83a8a2331f2405d4a9f8f0e0f342e08a9ea22f0da41d4509da13a089a88ac39b069d444e1b483a4a2231edc409510f879a0b72886c61d0a6d442e42e881ea153006405d90a90f494426427880ca20f0424882c0730376050a880c1a1010e4402881c863105120de4118836a2030e940b190ff9042213c3f450cba19602ea3e5c7cb017542ae1b480bb2156058a815c0bb0a6e40ac3e450fd857e1c6a87dc7b70f81096e1b4825aa1f315042f085c6a1ef17845d350f58112096a879c3a1079d43c642e880aa1df211c41187c6a1db203442787c48f5b1eb442350eb84ba12e44068019109e1eaa874c53f0b3e1552873c7d10175414e17c8312900b201482982d6a1cb0be41b850e384720d1a870c1d307d5437e3ad85e70f19437611d834ea1b702ec8548806a1b3219440250d790c61ff23dbc8630f6d42e603580bb217204fa86ac2f9062142ee40390bb05b1425e02990488f7f219c3df47cda12e0b623d4c0bb0f9a1ea43fe822aa183022403681e3218209743fd90d390ce201a868c1d307dd433e03690c0a19b065c05d809921971f2443287bca16f014402981908f6320dc3d6c0bb0f621f4a3d1c7f910021e8c3d687b3106a42da864c7cd017520c605d87c90f9a1e8c3d487b3106242de85b807aa18f02ec22e87cd218b218c41850c39002213c41a50c183c6089a85fc0d9005a050a85ec09705ae1efc85dc86710211f6643187d8a1731f6443187cc902f1eb440b50b7801211723ebc8650fad42d642e87e6a16702ec3e687a90ffa426a858c06d2143428405d50a5a14a1fe2857c8650ff11f8e43387e2905b219441650ad82ca02ec855c7e32153219c3e550a787be0f22850d0a10fa11f6e3ed885d0ffd429643287b28fab219c3ea50a38eb61e2a850c225213f1eb4400509d900202ec3d687d082f3023c0bc509b83c608920bcc11102f1426616b90978176203c43287c8a12b1d643c55093811e05e2848c5130c2d423e3a9876ea11b0bc4391508b8de21e62844c74d0862158a833c39320cd421e3af8776a10b028c27a50838ea61e3283cc74f20f1420616683cea0ff14f42aa507d8ec61dde3a483590eed41ee2bf8622a0f30bec18f50778e921dda83ac1c70c4541ce81f8038a0e3071c1e8506f8a82171a836c75f0f311dd63a48774a0d7074c3195069814607440c75067839e028c0c750658e6a408a831c2c304dd418620e8019104a21943d0505f8d921324276505d8e96158a82dc53d0aa5416600f8035088d0a1e0f5828704dd415e2899036a05b0ebc1bf502789f61c3c8164b258802409a58fcb1f164a1a3c34d8b26964b2ca43488b24963f2c8c5908695163d415682a8d770902359282ad04b1af612146b1505390ca203a828c38b0705413e06080c50c1d41361c88782a097125c23f8d6888d701dc235504980e203dc04050479066411642e87daa0870e2417e831ca083032c0688038a07f07b40f78746a07b01dc286846aa0771c6c39182bf2073145c06c4e39821e1532714ce391bda15bc71450378362183a816c0090002120422d902d0a6540d607b8071094e0202424c86510911dee2d7877aa0671d243bd503187c640be07d82f4a05b20b4815c865107d40a615f8704a04f024c28684d08c231d3c10d86668c1b184406a860c842308841088038a04b0e643c1502387261e0a810c1f104dd407e3a2873d036606d41a4501d8eae406e2c987709693406c5a4858516d9406e2c58597166940662a285470071405e3b890158e520c42809c2d50e2d40462f0900f8a821712806c2d504f5402e293852d1639) (ReplayFast.packedGroup 6 0x432487387d30f6e205c423807b22ce1f3416e8271079602bc0eb84d30c3214d47b0513f835a44cc89ac35703ad44ce31488071ec9115e27b866908ea115c2388f5ea25f14fc398866f1ecd430e0c18e0d007e039c153806d044a1fec84f87b921ce13dc03d87a508ea0fc4229909b88d63d7a400ce63028e060c70645eb84be0a9c1d2806d0112078c40085eb1aaa3ac476c80e70296065c0a8913d1cee38843fd909f21a6439c12e82731e26042402c8cb3011a055c7e691051f9e141c7e48f8d18870424039833706560c6c09c855d0e8e40fc20280388bd7078c04482a700da44f43fd87ff213e434c3f7910b04c20da46888e9b01ce05441e6814b033637c41d38e4121ce04240e485eb220a3ae2400c1e301120a9c03680f3100235547588cb301ce44f43fd909f21ae434c3dc825d04e209cc0c18f131c42016c081803f015e1e9403d814702aa061c73b8f8d1f9a06b462190c90346430c7e74c4388ea0fc427b845308d63f22400c801035a03cc0f18089054e01b489e87fb213e42bc86b90d30f72203c130825d06d209c41398d111886060c74e80e71be2016c01f80af00f605540c38ea91d6e426c86481a91d72430e0a186290066460c0eb509b81e6426c16e83cb03ae18a475a84fd1d71426e2908eb49003078c153913d0ff6434c13083691a2239040c181471be10e9612f8f3b074a097c4008ec91eb23d4407582a704923bec7b381db044a42bc407913320952006400915d1d613dde081910e9003078c153913d0ff6434c130825d06d220021d2c25f074a3cee7bb8ea71e9e20a6157880d86d2078c3fec2610fcf20241a6d0d704490d161a2873f06990e9602880f104be0a9c1d28f590ffa06b4040847522f61f9c1e58f5103ae426c30c8803215e3d9c423880f1ec21c3c16c853904e2134c05747f9a18611723f3cf51054e426c8578f67101e44cc16e43a584be0a9c0f1913d0ff6434c130825d04e60e941b49176874b02243fc425f9d423cd478e8f2106d20abc1d28dc104ea038412f880921a644243db88110f8a3ca43f38d2f007a218c79f82d90a4e01ea3f3cdc101c23c7413a8ea104923bdc0ee880c874b3a8479a81a11e3a0abc1b48f210fce34bc4148ec5079a0e9440d90d304c2004c8804829a2d600fc750810322da396c0d680e700d206841578369010e058c3f287e90fc61edc41087cb028601ec1d484f7006a045423a878508d6176c79d86170a0e120c7a347e7811a3a8479a81a11e3a0abc1b48f2101e245c441480511d8a060c0408e09020631f40ec87e706563ca22f9c1a90be520161528804901b0abc40650bd810a42f2896c08522a944a6042914aa13b01b484e50cd81be433288cc2a722511e8e03787a2a21f0abc63e425b8112096a886c0e92269430627e910ca0970aa48875027811644fa433c2b3225d2196077902690c702148964861855a430242fc49920951dee3a4877a80f701a403d4163810e058a112c06d0449026e042809a84bb022412e4165810e05920b4c08702d11176037845c812f021404b44bd811612f222dc06f08b51186037846088bf01bc22f4167810e059a114c06d045108ae036822a827f01ac09f44bb811612ea25fc08b097d02660428098813b021404e485d8a521372130c08904c1130604584c084bf022412f47a790c61e9a429c86310a51fde43187f690b3219488c47a190ca1e8242bc86510b120e643288389047208c43048559046215a428c82310a1211e41188469057208c415484f909e217a426c84f10a9209e42e884c8fdf21743f747a590ce1e923fac867104d1ebe43387f480331ebc00c47ab8f5600623d3c7a700311e963d280188f431e8400c518b86d2068415783a4a27b01b489e50638122418a82bc62920ad0a1e048828689a3024c26840af811a02ba330c74b0cc10c863a7832086471d3c191426f812209ba810c091204115963a6856488db01dc236408180e202020a1c0730285197e3a5865e8ccf1d2c33346638e96198a332c74b0cc915a63a685688ac71d342b145678e9a159a18fc74f063d0c963a78324863b1d3c18e47798e921de2237c07708dd11c603b8470a3131d843ba50438e9e410a81ec401207940d602b9034900b201412e480190023e328c3c6d30f051fe63fc80ef1f951fe63fc8f8ca30b191c01c51838f061b4c1ae822285270a4c3c1518184923bea403c4fd1ec1089e0368809044e201a8bfc2751b9945f607f8c7c9b7709246dd480d81120da4130880d109e1f1463e8005012d45d61549174a2bb3aa40f180890552092474e827322ba09728bac0eb079a0b5a8aec80710ce20448ae80ef01d63baa8aec2a905ae0b641e68eef0e1e3baa878c25d101a213c3e280969e6f09d41398dba98fb02240d0836921e2058a414c3cd01d60da41548f290112092477b81dd04e6201413047e788ea03dc0448c7d030e058c3f287e710c62174414880b04c2097c00b800703ba09c477b80af0492134c18f82230c9610cc20f8f36900309cc1248f128ff3078c15382491e263f44139825d100e219c7e588110e1e0b623e8cefb04923d4205dc0e100da076c13c8047044a20043fc884f10ca1f443e2880f0176026c16c851d1ec11ff6154807101e201448b8806d0ffa3a8c7318087034202048ba8ec901d605347a88f63049212947b38efb1ec2)) (q (ReplayFast.packedGroup 6 0x17ac768832f0bde392c06080c5033e0414775913d0ff6427c3f190e709fa20147768edf8c2e16f40b245ef8bd602ec12f83a5234e37e41978e4b033e17bc0de8eed03123bac62b80e703c601b4152808909fa439c86491090f6e09741398ebf0f061ff476f8043091e01ea2f7c32f1c9604140cf80e700da0a94044913d0ff61ffc84f87e3208a439c09f84f702ca16f42f78eed0c2e1e5477884ff1dd5469e0a38e4b065e3b428d2c66908e50a561b2816285270a54149515d9dd6201627f84fd1de21e5477645eb874a097c05d85eb030603cc0d780e703c601b415280891c2e051c0aa8e6d194e3eac8aa8f0700b6061c40281d70c3218a47d48fad0f06068c27e82950ffa2164057915d1f2d20160d7805b030e03cc04483cb100a1e0c13880af0da645c40a1503fa07e088a8aec83f09a64432712c07b1c47429489e45eb81e606bc073806d054a02241ee81d70306061c712832f1c46016c2f54e2381e600fc0a38155186a3a243148e871d161e0c0d184fd0ffa39e4864848f18331edc03d45eb81e630646f48e2d0f0617ac2698c190c32067c0a78e2f0c5238c43c184fd09d62164711883f221938960f182a522fe060c712814722ba09cc8cbc32f1ca9389607381e31c0638b4139804110c242ec03d86690e1a11d424784831c66388c712918d8a2a0fe4236517f8f663cde8578224874b097c05d83a51e6e03bc0708dd89e6f078c044839b1e6e3cec6704f379e6e3ea48bf81e321761c3c7d74f3784923cda1d2c25f074a46328b5c6710ff2433a1d2c25f074a03bc6b680ef232e45aa8bdcfaf0ce23e728b5c0ef22ba09cc78b43a581e602ec12f83a5030633ac8aa8d2500b645ac13880af1a8e134c07981af07ba075c6b6917b23470cbc681517b8c3201b41528089033e05246b786291ae213f442c883f22f614d28b5c1e3217645ec6b645eb852a02ba1d2c0bb04be17ac124916b04e2014407981830492020415291a100a2060c0c38249035e329c1d251a183c602247d4919f9c2e3ebc736819f02923eac2528f9d0ce2467627d909ca2d7078c8a5d14b217517ae12781e3054a45ac2f5519b8ce246661f9845ca32f09247d45195994e1e0a8c9c6c90e45415e36582989b6f36dc79dc2751e753cde0f18f3721760a9482b90c31bbe1c3c6ec519185960a6e28a80d8852f0a6c3c08296a31f10c4276518da31a346a85dc2a5217609728c6d18d22aa3afa8c6c2491da145560f182a504e645528c0c7950c2945ee3878d72a2ef1b243c143a586760c7c1d291738066050a8b8c03302260c7c111516f88661b4c832865ea2db0b2c06c516b80a203cc13880af09a609cc0d781e3054a0f741248f1903ae020430c84751e2e1c3c8b3c539069a210a8aec1e3054a45563f3825ca2973ebc3878fa8a0af3c643878f168fcf078c15287e684bf097c76280bb20ae34bc794832f0296396a7a2c49b1e8944fe1fc844aa0af097c82b50bd84ea0a9404490bd000e2012897c6cb0539430e02381dd2137025c876825ca0af3b140758f29054a092477b8f4504e6077412e90d3102245bc16c425f8176097c794839b1b82415c77b832f0492396c697819f007a01ac0708275054a022404b87c10f7a1f143db8859102e01ec16c85211e7d415e0708275038202240ee8f3b87a2201212fc0bb04be3ca2621c3ff07fa1d1a3fec05b052a13ac05747d5834621623e8c05b052a1b24057425f865e060c72d8e0904be051c69743a581e602bc8c3822286b31fdc404425f854a092477b8f4504e607748b7825d21a620448b982d88177097c05d8f3a86570da43fe40bb86b2097c05d83a51eb23d446e28ec9079a19bc77d80e119120a9c3e88d39007a052c0a890bd1cc638340ab8271066e0cac084805f06363d8c09c855d207e1d1c31d82228fa3371476483cd230219be153812981c2011c13c90bc8177097c1d28ea306b2371405d8f590cde34e401e80e10342021c153806d02521fec84f87bf0f72439c0f3c07b013214647b041e58a4e1372094c1ad03420a9c112822b0026079c0f281db0252383422bc109028504a601e80e1010e0a9c03684570f9643243df87d50fc61edc04c816302ca01ec0aa90d5025214fc208855288af00f407084570f661ed43f087d502c6059486a912f0251115e22b807a8cdf1f4407082a7008e076c2dfc279044a1fec3df809681773d641a28e63010e068405d8d39007a03841538147029e38347b185bf04561ea484f91330f7201ec23a85b30ac23d6c24a8f668b7f038415381a1010e041405d8d39007a11540a78f6303ca079c3348f670cda19c43378f691ebe145462187e502ca16f482b8f650b7e1cc2621c7b700f6200623a847088ab01b411287ff213e41143dc90e7027e13dc03d87ab08ea11541f8909a81770a9c12480bb1df50e9612f81e3054e0d641d28db304ea17ae12e880921ae44f21d2c1e3054e1f9c130825d06d209d46eb435984be3cec1d2825f0bd63a8c7ac8d39010e06841ac8ec902a238340a58e63021201640738c89054e023403681571ec63d448828f65100208940ed8efb18863d7c88c8f669003427c40390e686b30a9c0738801035a03cc7ac81a1010e01b40c18e0d020600fc86181db1df605547a88f63227e08ac3d4909f22661ee40eb807b06b211d42dc513f80b606b407980e7227e) (q (ReplayFast.packedGroup 6 0x45ec7ce919d1f5114be3ca87d0884b14bc113825f084a0e92297c0f1044e35d2212c0f10849089e05d852f044e3c847a787e71d9635647448d3e9ab3372c79082ad1d96037c64a82491e01325613b90c28fcf3d3c0f182ad1b9632543f38d3f01ba00f46ac8e0f065e39940a78f81030a201c13882771e02017c8a58f791f0a0ab424a8f869ab3051c6db4807807a037484d47e79e9e0ab46e582491e0209dc86180e31efd089e29780bb04be201c3f3832f1c82089c0a58d10844f03ac75181e3054e36cc13a825d04923a7402382271d751f9e3f38d59065e052c7314ddf85f20daa6acc2a703c6356401e8f169ab30cbc0a58dac8fcf03ac6ac8dc50fce34e26ddc4db013135660cb808701d60a9c03681e31bbe35646dd91a29ab3377c01d81e3032e021c07581c1054e01b40a2814d224e33846758d6f04ea430c024825d1a4a3564869831b0ac21f2c09c802d01fa3cea893c1e3032e021c07582a700da36ee6dd82750092097486987cb01d609d40f182a704ba44243e2809d2176147426e4dbba2aa36ea6efc1e301d60a9c78b8ce11b76078c153827304ba089c6ef4f1781d609d484d480784be0a9c29788071d4636cc0f1827501c2097440491090f6e1f1478b8d11007a01ec43190bb0a4e3ad278bc24921863a72403c25f054e01b429780bb074a371476480e1100e34e478b8f7b810e067c0a78f631b8a00f47b08f7b1f0721643d98c3500f53dee0d784f7226613fc27e8f6923023d9278bc32f1cc5201e07087e7854e092477d81db04f2011c04b87c10f8a1fdc86b8817040a454416c868f1ecd097e750825f1e3914be05d852f0fce34fc4038ecb1d13052c6dbc32f1cc9201e19781831cca051c70747e78a5e02ec3f38d39100e38341978e630306052c7644c3589363d9a403c32f028e398a3f3cdb701e614bc05d8f171f0636dc0798f17100e02ec61a87e69bbb0fe42354c35832e036c0f1806d1bba01641978157029630d47438e891ef6395489382710312452c73c80431d1a036c152849b1f0f3e1c03d514b8636158409c8033044619743c1512783c642ec3878e8c9f0f37843d94f17874a3a6a6dbc52f017636dc78b8f839a220cbc0a58e409e2f36dc40380bb0fce3c5c02c8ddc9ef70a9404482730082097485d880921a61edc3e5852100f53d7e004845a9e2f0cbc78b814b1d193c5e197819701d6078c03682a5011202340a58e8709361c3c85d8271015e134c87884f709f613fc27e8e7d1d1e3c5c7454ea78e921e0a6eec15102960cbc6f44db78a5e02ec1d28d111d36060c6f8832f028e3902403c25f1d4114be05d88071e423dfc046807101e2377475380871e9e0ab40f1806d00a2020423a8f850a5e3b2c0cb80ed1ebe09c405784d3213a21646db883f037a14c430e8f829bbb13f46ee81bd1f053d7e15681e300da097443090d31b6e1f2c0de84fd1f0514be07880511f0a020423a8f4f055a3a9c038808d035e0f740eb81830c320cbc7078e650206067c6db8861219e09c43ff8803015e411442384d31bba14bc3848f870596036428b85151f063dec7adc577027d377627b84ff01b20b2c7c34db78cda19c47c391911ef5201e05d8db71e3a3d840778ea3010e0a9c036805101e201c40468081049211d47b38efb0e1e377413880af09a63d6c764819721e2201c7af81bd1ec943c642c91269ebf13dc27f80d905963da27adc1db0e1e03bc15381af07ba075c30c91669bbb076c15382d910261fdc86b91510ce23d7c2518f5b009e19441024db79b6e3a8475a81e301de092475d8e9d0e1e37726dbc0790fcd10960f184248fa30b2c382442580a202040388db704e2093c057808d084a1f442764425884a10c42198edf02723bc601982229dbf04ac10580389b6f03ac8a54d7580a202041d280eb032e070412f81e300da0a940448d7521ce4274884825d04e202bc0c6878109da128c8bd4d7580a20204038808d074a02ec6db81531f523eac27d84a51f391f9e1d2825f01761f9c06080c501e235b4075819703c601b4152808921420cbc6818105032e13f427f8d711aea1e5489e87fb0fc63b7a3f3c0bb04be0e943f38ef101d6065c6b68be300b202340f1806d054a022478c90e710b2442441f825d04e209cc0578d250312134c3c187fd1ab235cc387848d0a653cee6b68f1989ee13f427d84ff1ae235846ba8f17837a01dc8b64ef180b20204124847503c63bc407582a50ff6200c85790d3108e203c12e827104e602bc78c8f1709a61c3c29c81c705b93bc60f182a50449377613990ba9b6f13dc71684fd09fe38c471981bd22d91f9e0f182a50fce09741398db719d605148d14db78492380c0a29196900b1b0431d8649044517be6ba866d1ae517ae1fc8472874b097c0f1808901760e6c1d280e70bd636dc2f583a504be02ec2f780c301ce078c15288051f52373413a803d04ba42ec40491090f6e1f1403d852710c5201607381e3054a02241cd83dd065e3cec0d781e300da02246ec8dad033e04147788365079244f484f90e709fa13fc4028ddc9de3098440590b502c537860f18f368bdf17ac1d2825f0176039c0f182a50bde37346edc1af03c601b404483dd065e075c6d6819f029e376c3148dd91bba13f485048058f2a37822f7c0e7054a022413a803d21e117ae1d280e704be01b415280890176) (ReplayFast.packedGroup 6 0x201c229832f1f0214643e890da99673bac27e8eec8fa33ddc22987d122fa4412403ce1702a23b423e8c7d11c59146671081511db1114e2298e4b02a237a2229c147029637e2202c5ef044e02ec20284531be20ab47548183048a36cc64a8e9c88a703ec0a3803f02aa3aa47208eb707ca06b40eb86291d6a3ae4229832f1d61114e27e82ad00da02240d490c90f6e01ec24d8eba880b02ec11385ef080a0ab40f18cb3057a0f7c0d78183030a3cec229851908ae39b23d5c71905e9146607d83df035e075c15e814f1b9a46547d588070c5209c43b382f50e321e5a229c40503060ab41978dad033e42c40d783df057a3cec20281af07be0af415680fb03ae060c1978dad03c60414198814f1a4a1e5c27b806d0112376c6f0913d007a201c3de87b3213e1eac138809900f60fc422982f508ea14647f486f108d9349631487951ff613fc7ff4cb39a4a0ab40c18829196536b66d68c95048a3952688ce8709fe3a3a202c0fb055a10146e082bd07be06bc0eb8f3b1a22373401e8de10f6601ec7d4849b1f5d344668882bd011a3cd48ce4d119a2239b26e0c4051a4b20a47c64d11828e385a202c0fb07ca10140d781d7055a0cbc6888e871bd200fc6f087b3232e01ea688c19f028e053c7168e2f0c5242c43e8c4fd1c61101615681e3080a1f44659c2451c051f461228dc0880b101401d805d10523f2c7e2848f1c4910161f280fb055a078c03687d1105232cc0c38783052210140574c7d9d0e13f474547d181f6022406982bf03ae061c30c87d11f9638846598fd302aa13fc7e686290f063f3c14881a3015e216426984eb107e44347e247d18342436c63e81031c5a13fc71945ef844e078c05d8e090fa2344468d8f451a22351c6b68f4f1aaa0ab42f780f51e3117be1568d25032e17bc78cd16719c117be1ed8be3055a078c0368089011a3c643e590e721a6427c12e8271015e06247bf85ef22a1349602c805f19c232546924f4f832e078c03690db09fa35c47a791071a053d3e0f18105221d3d1668d8ceb028a45b48d74f43855a078c8bd8f8d1e0f433c1b491bb0ff51f4605d824b1d5202ec113824b048e3c1c05d822701f23d0c125808d1e8a014c04082ad1da2065c3e84f459e86062407c80530102092c1238f811e9e03e40f1806d1f1a3ea46538f4521b6128c27f8f871f6209c47bf80ae9e9f06248a74f459f1a3ea47ce84fb21b53c1e1568f069e8703e481c824b1f2e062c15e808d00a2020415681e301123ea4768919f032e449c8ce4f3f857a0bd2789c7670f2d382605d8227055a3824789818319c2325469282451a8d3c4e05d824b048e089c15681831e0f373464a8f069baf0ab46eb8f131fa2011c13b835910c219443388fc509463f22704c0bb044e38246a380bb044e382475480bb044e382479f8f97057a0f7c0d78f3b03221e041cc90311e831bac38d4f3f8176089c70480fb055a02340288081234206b476282bd07be3cec8ce81d71e6b13dc3028fad21613b167cb82269c133824750c24b1a2138261f28d2f01f6078c036824b19d638240eb91af065e340c0cf81491ade18a46b88e5b89fa42c2704c195035e06c46aa91c11ae1380e6eb8c951e2537068878e03020632546cf4d2f9ada092c7d444058d9e0bd2113cea1044e34bc0348dc11d8a03940a8814b1e52382472d8109065e441479a8f431e8213f479f4403880a100c3a34f419d8a065c86d8013237d37061138d2f1e9e37047944ef781120abc86d87d3002e20dc22d4dc19e7e089c69780bb1e8238240c18dc11dee00f413b80970f821edc7a2807aa3870abc64a51c189fa436a7a0c0fb00d23a84081814702aa3ca472d8f4107ca06b40eb86291e7e3d0c0d184fd237e0cbc79a51bf81120abc85551bd872e0c7286dc089055e0da486d51bba1a609828dcd0a522a146de621844687c70f8c3c151b5830e1e0a8d9ced101da3ea284dc3410c0a44f43cb87fb0de6434c84d82f4a317442c8c551b1849646be6aa8f7719d546b63798796a3570bec18e51a9894a02028d3c24b1ea1468e27e8858a33b01cc0dc80d8a32f126c74643e187c21e0a701cf771c053dfe15f8f7ea3231b2436051818dfa1e5a8b6cd03065e351a8b3cc95048a34928adc63b0cbd4556362914b8dd61afa893c4f72161430e0cb819f1c953cee1e4838d1e7542c615681e3011242c27d6c1a31f59426e138825ca073092c754432b865635527cbcf8d03c6443c0818e169f0f0ab41258f071f5e3e5c328804f06b13e16039915a9f0306840cb8ed89eff0bd47bcc6cf0f053bde1228ef69ed70da40d081629e9f03a479f4f3b86060e0a113c2271e513c860de851c86b3077412e835904093c5e3828f018c821b02765c61f0a613a261f9845a9ccb1bb406c4227849602ee11380bb1ed5383e0a1803508d502ee11380bb1ea1372e8a8801708b914be28b852e9b6f0d0419d87469aeb144c2394d59854e19b438586e08a3b0b2c81c44258a2611c21d2c63b0d81097e32086888177089c754825f03c60a9c05d827504ba44243e280e1011201b411383a5032e439c04e8fa90a3a42ea05dc2271d52089c6e683a5044e02ec2128d4702a2052c70b8e6d1a7f06e422b47e787f2144c23547d18fa201c4044806d1cda06e489e909f21ce13dc06c82cb1f6213fc7d447d183c602240a68fab094a)))) (q (q (ReplayFast.packedGroup 6 0x21b40418087011637c448f8ce1129e35b4701879c9adb0e6c622895f0b9a021c04485d702ea35b2701c6f50de637826fcc7670f3537c6622895f0b9a18ac2bf85ab126e26046f4c7570ee137863178dd983a2073406c4dd78afe1dc26d6c135064535be16a827c8b9b021c04585df0c02253c49b85410b990dde622895f1bae253c30083770bb2175439b873d0f361e5c0da82cb188a257c436808b010a022437e8dad0d5a371461a862e86ef25f46ec891306ee247c622895f0c0237843cd879707361acc3558de913021d246b787829bd337a4315857f0eda1d5c49b4de98116021434d896f0cbe10342704de18ea21d7c49b89810b0a1dc26eccc4512be18046ec8ddb899217526ecc4c9188a257c300886d0106176439e879b036a1e5c16586fd01b207443174377988a257c4be854306ee1d443af89810ede1a8434d88fd12de16a421b856286ef31144af86010a86175c2ea874d010e02243cd879707361acc3a383771ad9375e043808b0b96150449b4dc187360f426aac7350d7534be13486bc988b355430c80871a5e253c6e088b9071a1e0c3a68749123e26042cb81750b6a31126e6c63b0cc137066e08783010e02241b882f9072e22726e0c08701121d3c872889c9b67338448f4d2f9aaa34bc043808b19c2172448f85df0e9a1e6c6d6c783073635ba6b8c26906f935be0438089071a35b61b788b89aab34e46a3c6c512f934e669c86c9122534e604580851a0534be49b875f1302162c68dc7510ee1344617283e69a0714a426f4ceb8f260dfa670c53f0b9532260368835218a427c864800f22a131f6045850510b130d604680f301b12036833839301b202340c7480b87f2128423548098f7e20ba400c3f709121f4622e8455a28601ea1d2c513035617440e8860e8657010c073849500f50a3e32086ba84c3038426c80490135089e384866b0dc1079e36383a4820f09cc0ee90ba817702ec0838f1d234e34e40f38ec902a2052c7a88e0d1cc60cbc7ac82b301ca3a8c0cb808700da089c6e2803d1ec204248828f6509fa3e0a113c32f1eb20acc7518197010e01b47b0805901ea04248828f6501ca13f430e87d310b2211c3d98c3500f614c402084d31df60a3c05741e79ea2469c69c826103ce03740c18dc483cf09848d38d391d46060c6e2803d0656398c1978f590566091477d81db044a089c3fd909f0f7e1ee40f3432ba34e34e475182610306371401e83e501f6021c0368c89033e041419584551eb20af47bd82b5030a3da43c1871905ea3d9c13880970f821edc03d849b1ec1115615984548657076c1228efa84c3469c69c8e0d028e05547318f631d4603ec1f281ad03ae18a47b281a31ec203a48998e0d007e021c036832f1eb20acc7c14227810e01b415981a12141041e113810704c2039407480dd06563baa202c1ad07be075a1d4c74d0f050cae6ec8fa906563a1c0a381831c590cae75a82ad065e20347e5426184c2041c05d91b30fa2092c0768d6c84c3041c1d48261030636cc0718eb484c302ec11383a90656340c0d7845704c10ea61958ea90656041c11380bb04c20ea406d8d11035a0f7c0eb82bd1e760ab40f1808d213646721d4cec50657089c15681e301763a84130832f04960caa130c107017609840768d2e84c302ec68d8261020e33ac05d4261880a02ec68d810701b6089c05d8d2f01c609841d482bd07be06bc79d81d70c521d9c1a587970e8a1d0c18283071a8e37340389035011a014406c80390bdf145420543a99a8e036c6888051010212947a142618162200463e81030bde06bc0d8824b055a078c6aa8d7106d209848b4880910161f64885813f0be20ea22f7cd2f01c60f9406d85ef03ae0af479d862906621e5c6b7824b19c135be1f2824b030e2f8c3c1871905220bd2202c107017610146758d1b8fa23b42675cceb030634467d480e31b99340e6a38247212e060c4148dd699d7092c6b680e303063382659c56d027d1016202880118fa05241258d6e98fb092c6814801849633aa3e8c24b1a3517be0f191b0880b3eac70b81491cd9041e11385ef080a041c74d8eb51d5205446f8814b1c820cbc758819b0212441472d8eb8820f10142f78227020e02ea2f9c1b902851466020807a88a7097c38241bf8c924612083c2ad03c601b40448107057a06fc0608195037206f4229814b1d0e39b463e8e8b07b6439c42c9109107e097413882f50e0e3a3424d90c088a702247758cb31da243243db82451d7e3bbc020849b00f506fe22981bf08ae430c28c814b18fa42c228cccb3216106fe2299107020e0ab40f190c321620af40df814b1cda34441ed87951e7506fe27b90c3057a392c8ae81051da20f6c1e4861706ca1462083c453055a01b40448f81020e06fc0dd88291f9642cc7e741bf88a6041c06a8f81055a078c03687d1037e0da486d85df04c220243db90d70be6052c74384fb1cfa433c4008669008611cc1fc8e7890030ab4867807b0cd22002692c035021a043c23988078cf219f43a345f383c60ab41b482611016442c40487d91dd6392c27d8105029e45a409f83a90eb615042bc410788ae3e0415681e300da02243e8836921b6041c63e8105029645a42f98eec820f078c15687d106d2098440590b51f02177c8878167020e17123e8ced9029639da28cc5bd22d1114e03681e3055a) (q (ReplayFast.packedGroup 6 0x34840a28cf09e931c1479ecff71e923cf43358f4a9fef40247fb866d1ff1402633886732011486e1ad837092270e64489521982ea063290bc07700ea1bc43455215872e1e0a909c3af070e0faa767c07500e60efc181834e9cd701dc03980711cd635140a58ecea42301d403982fb0695483e03b8075241b18e4344520b80ea01cc1da8344a4130a9c84e47a38f464542903c1b3028548160ed9203856a4542900c53123ff306442151fd80a203c404051fb8a2a11b28fcc6410d8547de06a80c503ad47d637c91f38c821a0a8f8c3fb09a13b263b387988ba3174484947e986d209d43f48163000a004c76447e98fd242d488487c304b6001c04b51ef871a1e0a8f6c5c102d1448e0d482b722453b261528ec8a3d7067c082813ea3d301ac0d390e6a3cf10243a351e58ba62c928f1c8230dc14786221805f0cc9477e1cc818f0326042c84951dd8eaa1d5c3a88b7923ba2d8c30091dea3bb1d543ab8b790e521c9c8ee839b077e296c8f085df0f2a19041b585c504b212d436151e18ea2477e37b8796a3bb1d5c3a8875516f2476e37b8798923f0e1c48f50bf80e642fa8ecc75f0ee9475e1c38782a3ab1bc48e9c7650f2d47463aa876ca39f151422451cd8ece0ed43cd51cb8d36472632a91c78e4a1dba870c78121c147160d78eb8a3831e048ddc18f031a016405751b9899213ca8d9c6390cbd0dde330865f00c60dda74ece9d062546c62f185c4a35f028c834878109e110a6214843b0071457e00f915e9e03024c0488f00a34f0b3438951a19a563c9423e8f26a33f46e403d51979eae374c13a8f70a1171d948454dc384f2370a8cac5270e214616049808f0bb145f61568858a2f71d7c83b516d8a5218828b4c6c909e13f2e3628fcaa2cf105c329515d8d9a1e0a8a7c20121a9452e36086c30d8a1c12899c5e31d59449e36c878aa21f165c3b850f58d9e4282861c5a90ac543061c8808d01220bb47e65039872602340479038a1771b9442790e6a16712dc25c90a8a143024c04684f0a137024c04786010bb140e60e9818ea06316647e24fff8126023c7e74ffb8a7a161c2aa4fe98a7e16647e9c1250aa93f46046808f031d3f3e2a185da9f9b1b4414e48018a0220027e5c0930122452a6a3c74f1a8d3f2617c836c90ff0e4443f4fc58a7e15527d8c6eb0e3d3eb63d8845a9f5301740574f9d8e4a1cac2bc4f9783e607d43a34f8d8ce6117a7c3c08b0a0621627c1c2b303524322771c0591f0117f630d85fc9dc33b8430d861f1dc53b867f0861d1dc13e0607a8285015d3dfe07d8f7b835e03627bbc4e50f053dd607d8f69836203627b3c51508e13d9615c82831ec707ac1374f6187ca0f747ba4f5980aa02027a8c69f0d362be27a7c6950d321a445794f458db62bfa7a1c53f0b8d3cd675c80d9011e0e0a78ec4d709aa366a78cc2d5079d3bee6d1814f1b113bbe0798da09ddb13ec241845508bd3bae38681069db3170425d4ec984ea3b22768c05f02713b2604b90ed21e93b1685a87c301313afe88e85329d7743ec04b4eb981220b0c06c4eb78d921af275ac101020a362a758c117212538c63d287b49b67018c01c4db18c8634e63b4874696370a940ee827304b92616284866b08b9260638682dc92fb1434718496f85f60e5c18f495f86f2418a4a7c29101ea02ba48fc3ab06060df2489c0ad032523f62948b1a91b714f42c08554917318dc398489d8c6e195243fc2e507dd1726109831c86e31d8c83b408386e2260404184e18ec61dd213ec7410cbd020e13e894f01062614043808b09c217244af44e186e2260413e894f010e022c2d58db284fb0dc44c084e10e921e0c13e86c712dd09f6365827c89bf150c2b1427d90fe22e44be84e109be0dc44c08087010a022413f827d03f2080416682d5113a236c1af91bd07de0f9c82182ff030605ec8318db091733ac4270c08701120e5c1c6889d21ca22e226fc37113021d2426f8ea912f9137e1b889810e921e0c26f8d3912bd137e1b889810116021436386c912de244c26f84e10a4e105c47e891f0b5e3a82758c37113021d24754c6c50f0538c6200846c889f1b343914445888a008c227493780ba139c1bbc3fb088d0dc61b88937123e38c42bf83770ac93a8e2f186229d43150c2b24937810626143a989370ee13a7639686529d370bf41c14e8f8a86159a746c17503213a2e178871c9cfb10dc2b44dd78ea6375a701c0fb0c5606c481d49378b0a24da6a3c38f0f05338617d832090db10f4332437186e2253c08e8087011633842e5891f0e5e380a1b8c3711d16351a1b8ce7d10da0dc44af4e7784d241421b8c083130a0dc445c8e7702ea420c2ef85d69d17020c4c287530d8e25bc743c69b0edd39f608e853b0a86247c49b85850aa939e631d86ba9cef0e6c1c6817506fe39b639c878286e3020c4c2808701120dc41b782f907360e8444e88db06a20e5c731c1d307d1396e1cd837e9cab16943b84e4b82ea175a436c86d1c61390617b83129c6718fc01c4e31810638bc4c245c98bc617221bbc087011614ec2a183769c5f1d4c3b84e2185e20fba70bc2c3079138362aa87270ee138260e386269c0704d4189889c9adb04cc2b34c458c7e18f401c486d8b1624da2e6c5430ba90dde2e5894e81070ddc622895f0b9a35b443680830e7a37c670187969adb0ddc622895f0b9a) (ReplayFast.packedGroup 6 0x76c15982249a3b150c2eb4d138c8a00e2674c3f509aa12ea20fc04f091a194420f4ce39e260f2266fc6c90c8e131c35d497b873249a2487c26905311f6615480ef0e1e40aa345c087020a067c854451f8b0e16342c98b4a869b1d543b7425f8ce6480a00ac07300e2005412f92291a09097e28f801500e6120c2448e90802b147c12f847d0906122400a8fde84bf005492441018a7e154a00ac01524aa147c34580710202051c926921b04be347423a926500ea01c4698867112fe1a844bd92371c6e18a449a85771af1097e03b80750ed2097a080c1450d1500563458145002a147c240848308ea49940388101069a338c27591b4869b11d428f848109064994038802b0036112467180bf003602bc36a91b482ff1fec11240158a3e120c92a868b1f3e011400a817f244e18a41a68481090601c46b98d8309ae15dc487434d812a45a20bfc47524ca00ac00d802902023b3469083e50f0605fc22484d30dae460c0718481090601d40388d351a820d34694417f81c61204241807500e2197469a8d731a8234a426b834c8203120c913401588ea040400a851f24ca1e0c2418d21244d0406015801b09ca1b1c22440158d16147c92a80e3008a021424084fb090611d4932810101a201d40388067005618649138d350c52360c0d38577002a361c0bf84d10b7a1adc2fc8d3b104e0ab43e7434d83b60a9c1a6809a82ff134c03886291eee05fc04c87c10fb247ac09f81a71a250a1e1b982868f5b1cf43a2834e8a3f1a2c3d6851e8b7f076c15385be869b0d343e0496185aa0f52435cce9091e12547f747ad80ee01cc3d6849b028e39fa3d6c07700e6051c74247ab892a32e228fc07700e21a2c6a287ab0a3e3464038807700e60514680452181be026228fc07700e201cc68081010f5a358c766807100ee01cc68083dd1aa6069403a8d2d07ca34f415380ef0a3e42e443380851a1e05f466f451f9a4201c403b8be10a3e148475489608f5b01c403b80731a0204043d68d6508ea18a46b18d67034e45f44358941249235ac69e8d690d3e1a643508933126a24ec1228639246e19826b5c07100ee01cc68081a709fa01d469682a701de42e23d6c07100ee01cc0a48d008f5701c403b8d630f56217c6b247ab80e201dc6b187ad0d1601cc68081011a8a2f8423a802b0036051409e8d190c52359c27e91250f061eac36b86d5089249223d5c4fd00ea01dc0388d2d019e02fc91d910b054e0acc15a8d3d1ec21eac6b5510ba49e01d403b80711a5a033c03380290f9e432485a910b21ae44f469b826f06ca1ac43568d611ad647b48918d0f06f2354a927c07700e202240458d370d62358291dc0cf017e01dc038801b01c603bc66f8d3d015e1b3c1f282f4a24b01d403b80711a5a033c0338029030e0e341cc8cdf04de021407191251a6d45f603880771ac618a46b384fd00ea34b45f08475019e019c015801b005216ac9249257088e1e0c2698187071a0e6466f826f010a011407180991a6e45f43de48f58e82159a13ec43d04fa159a3d6c07100ee11d447a923b1ac91a2e3d6868b249301dc03892491aae358c2468d68a49301c49248ced1abd492623d8477249949062468d629f6b177c3174ced8902493a3d6cced092a123c3d69240813709e404d4ced8f5a1a2c03b8ce9a4b23f523d6c489090611f47ef868ba4aa11d492487ad19d21a2c0388cec8f5b33a40388483090233ca29ac7ad0a6933a603b80711f6a33a2916c1db04493ed692a847524913e7e0388f9f245a3ed46a4522d9f3e120c9164f9f80e201dc6a2925b1f3d495603b807124aa217c938926d1ac549c624284871af5495692a927124d9495603b807124a949d60f1909ca4e7080418b52718912120c80150cf855a433a937c98b05aa238a936c0771c4d49ae3d78810a4d31b443c1526787220a82932c02b00361d343a5844aa493158492452638ac216da924d2490ac2495a930c02700361d3c3a68138a4bf05d492ec30306fd3b3e3b38ece9f6b12247da525b89363e9292cc49b1fb1495e015801b08961b4c2235245890612249225255a0aa35fa929cd651fae12547fa52518e520c4a713ce270932126c7fa4e279fd612747f74ce999d2389c24d8e2a802b19cc15a90c9218a118400a90b8a49f11ec6ad524d80e235ea925c6390cc14926013801b0272491e3a79214a19b021c8665245890e400a921c47d1fbd490603b8fee9c6f34843c1468b891238da343c68b0e761a1a766c0cd017e075a74cc1991d3139a6734814b1d9948fe26486baa47b1b5c05684f4a477486c2dc523983b6482291bc02b00361b3c3668448a42f1d9490b5235871a0f22919c3f7097548c61008658a45f033405f81d71e9548b603b80711a8a12046a747d1802e001c3e8522b86b641da914c07700e601c468584811a01489e03b80711a46120468c5219871a4862912c6cd0cbd488e20f87f50f69488631b86529e9701cc0388f4a9013202404c4d83890612046c1521f8daa1e0a888d11105b123d647a892f0b4623ba47ac58d0b2223d26bec07700e601c46be8d090ade359a90ec7590db61e22804cd4b029a33fa7a5cdf51e96339c03980711fef051467f4f4b80e637d40388d169beb37d40a581511bcd37d66fa81471c8d1f6e8a887db027d3b560a58ed49a43033405f839303ad33c603980711a12))) (q (ReplayFast.packedGroup 6 0x18e469c5301843a199a92ac597260127ae2cc93be8b4316844f98a1f0b2a27fa2d0c9eb24aa16844f249eb93d6166c4fe53c5802a23bc6f48908a787023c01293a8a7834e741be526da78249b42d2851f166d4f069e09301277d4f065978b4b0b1e2b029dfcaed0b062dba9dec14306894eee2878614a7734ee450d85e1141d4ee62f385e314054ede2d2859314094ed6038807709594ece80e8a0aa7630e349cb837f275f06bc0c653ad8d4227ba9d5c0af03254ea61bf838101224e729d3c58d13894e96047809107014e8e2c68b64a74302f406381d71fa14e7e2c985a7159d4e76184830b00714e6e047808d03214b9e973938ca4df0ebc1f44883a4de220a9ccc52d20254e5e0c6819101e6075a9cac39b0f354e4e1628798a723183c28b8798a71f1ad43a3538d875e1e6a9c5c5e70b1218827cfc5e71f3d4e261c693878e9645729c2c5a51c5d4e0e3b482330c721a129c0c57f0ad14b0629d872f25812a462f38a90a6ff05741bf537d8be23e7a98fd31f06214a0608e9280a6f71b6c34a8710a6f31a2434293778a2a11aa957c6d3255d4b069608566a6eb05742e553738da610f48d95371873641529b7c15d26db0c0c1df837ea6d7403412c936986060efc1be53678736437a9b2c74b0da647ba9b1c5e70c414d862c092dea6bf18e4331535d84f20c5a9adc20125a14c463ac86db26214d6620685690afe1dca9abc7570edd4d5621e93538da6197a9a8c5e30f194d3e36892a0a69b16e42b152d58bc64b52322c7690c8a1d1a9a5c5f10bc62dba9a4c6910ed94a3e3b88753251d4d1e3a9875716cd4d1608e9250a687150c2b18ea107f6018422453418c7e08343305251a4a21dc299fd03d0d0d4cf63b48233069d4bb697683cea677047472053398a86018c99bc05f0acd4cce0ae8e5a88131b342044b47a6662d1a99ac30307094cce2c58b32a5f70b3497d53318a822cda997c6cf0e354cb629f932b8a7a2d92994c84f10694c9e031844aa64b17c45b4505584664152991c5972643080480b531f85ee0df298ec1251c194c6e2f08b76a633105c2ab53178e661cd43415315909a20d2989c2f10e414c462f38788a61f15fc8ec530d85e61c8a719c6670cc21104719508187364202985c2f107cd4c262c589faa1fb43f4391530786064c163b4834aa60707e433053018b0a166c56752ff85e2464a97ec2f30e414bee0e083d4a28f0bcc8a352f98b0a281297bc75f0f2d4bd63af92f38b5e1dd2915c38d245541fe2bf907ea3cf101c8f352f1a24e1c6a977c38706060eac1bf50558ed24152976c2cd0531474634891d0a5d708cc34452e98bce420a973c73f20594b961df8df8a4b7496c2ab52bba5762e92971c53d25c3105c2a952df8bce188a93fc3fb24fd4b761de837ca5b70bb4391528b87224a2a96cc69b0d3e27c296bc75b0be21e3296ac5e716bd4b4e2dc8564a5a31a7432c52cf887e35b2966c35706893b6e2f383a11db54b2e1c88ea6a593005448448c5802a2312963c289050a0932962c11d20a54b0e0ae90e4a583047418952bf8b3e1dc295ec1c107a14aee2c08b74a5730ba415052b784661a1a95ac035004604e2955c40d24791a363b2868c8813102495552b38b2e166c57552b187361e2a957c43323654ab62f08622a5570fec32f52a98b2e4a9e34d8772a54b49443b752a38c6e1a3c329527785ca49da950c38b0f0546c62f185e7165934d629f91b090bf34d442f529f8be22daa94ec0ef21e14a6e288871ea5330e843c5529785d60a8294ac0d303ad4a4e2c58de894b70e8452d5291874229ba947c757141d4a361d090dea5170b9415052898b0a37a210fc21f0cc94a1e2db862aa50b1b6c84a528383560362940c1f9062d49fe10b866491230054448527d8eaa1dc293dc5950b2e2bd293cc2170cc149de10b82a091d7005447552718ebe1e6a936c5950b2e160456b526989421a1a932c55524b71cbc18952598552495e07787cca4ab16542cb89f2a40303a490047e985521fa276fc2191dbd46fe0d091bea1b7068486d5171821245c2927c6910699260607789809f0701b47c145fd89fa17f2776c0e91dd9445e1579116844f14241134d258a2a349285ec0e121791476046851c921f1b2c487440581f6101204dc047013533b62448ceca3db068c8f64cb3834e32ca7c6c5091f193d463488f509b77038c6dd4f7f857a3dfa12dc2af04b5412e075904aa49b14048134ce989f233a2290c0450a4149260d68142a40f044490352458d1e22726e6c6cd1b99218e06e8862a05b0e1c8164e798d8e39e22e8c1b70ba10a1e1618286a0430b04810523b80b6088a91bc6730f4548ae0ba92298bae1d141c15227810e022487252038a2e47ae16280d8a397144c40551838402472a8bec7570ed945a608e8316a24b16a4315512383a618ba885c1751a3909fe100827ea0ab0c0c1a3502b824a3fea7cfc75b0f113dde3b087769ec31d849154e91876a3b22742c7d1045139fe3a186889c6f18ec36386609c4f039c3d14d878e8a0d2a6c1c2fd07120dfa3d1c7d10f4535e63ae87570eb62f126b9c76908dd35ae34e86970d422eda6a0c48310d534ee3b486390d0534d669a905490bf34d46bd885f1afd34d69228e269a632d5c20b8b269a5b1a3c34e869b15f534a657a8f4f15e1174608c85d08a3b01c4078851c9a43) (q (ReplayFast.packedGroup 6 0x4de2a85c0f1015d542631e842f0cbd1fa607087e899fb05440a28cfc88131b342048722aa0f07e486a5505868a08e433095038e861cec1a45501845a07da6e6c5930b4e23c2204c2e305e637349c486cd0c76197c330842f08863ea40fc820d0812533426695011122005486a88aeaa033ffca5f8dfb01b21584a5281730362062aa7fc5a7157944063a99100a9fb0e4c0e98192a9f714fc2ab54f98b6e18ca995d32b0aa553de3b48688a7634e749d854f58a86151c84954f39c2e06bc0da818ea7634ec401c529581864a52a78c1ab212553be0c9818f02163b42a76c061027149fe01c8171275135e66bc927e844314949b1421184420842a74c3970326063c09594e8a9d70bec6d853a79e1e374c13b8f569fef4e9c4e74df59bea345c7fb8ce6a9ab11645c14deb8dd21af2204d4cd29aa10240f58deaa9d3023c01c54e78c761b3492586e9299a1af47a6d021267d3be604780910705370e7a68dc31df153967a98f6f04ea37426fdc0931bf5538e0de837ea94b05cca5254e18c2a1762a6cc2b9057e1af26e6c6cd0e961e0c1c694d91b99537e15c826ea9bb018c32f4dbb809236eaa6dc2fd063d5366366863b06ee5332a6bc1b5212537ee1fd80389bd7035c1374cef9a3e37ec677814b1bd5535631d86cd0d7a1b04376840988121342a69c2ed0541347e68f8d0702a2393268fc145028e347a203c40709a117ce1a585f3068d52369a58b650bce2e2aa41c7450e86520aa33c0c128cd44066bc948ca1ff0abc87f4211872e084287fc36922013dae0818f6b21fe445aa68d3b91441533e1d083d0a99b18ec3668e790d8207aca60532ba6624caaa65c16f0bad4ec60968171276152e62bb8ace84230844a5394b8a9931da4a4d87468ab315645ad54b982560c7a548ca91074252e29cfc5a5273d531e54683a114a553161a594c3822a1d1aa60c6c10dde09baa57c12b0071529e17f83010071526e182949aa92f01d406794a68b2b26cc4e78595137927aea4b89eaa9370c1c01c4a91952229fa9fdc7270aa546c6a579396967746c459d4f8f8bc22ce24f5c9eb27f62d2a4b6cfb70f0e3e3a4adc96d12b617844a34a8b9516526aa5fd019007204b42b254bd815a13c2a5dc745068d52e652085f1147d52de1d0836a96772cbc2f88b3aa96b1d8ca5854b3821a043c3a354b1860e0d1aa57c1b1031952b60eb818aa95718ec93cc6cb24f1436e0f190daa9530e8494254a780e603341e48344a3bf376406c80a123bd52962a585d6a4ff1d545be5229873218ec36582690d7a528c93f817524520e041658795037a3cea93fd27f0d9609a41cc80ad042e0a7aa51c74b294149fe134863b0d961b0435e851124fe1342a50c6cb2099526ea4d8a8c9517167c545549f80b602ba545c59315155256a4a859d0b0e2b5aa4ecb590b0e2dfaa4dc587152d526601694709373167c2c989b8a92f525c2cd85851351525e4dc858f134d2cb6596859b0b0a2b32596cb2d0b1e2afaa4acb370b222b22a49c9bd0b0e2712a48c6910d3628a2a47c1750bb552363ac8b7aa9170b1c126548993aa080451554878402268aa42c62b0c6618146ec548388164e72a40c3f908dd51fe517869d13e551f612a8f59049d51ee3498bc0a22b1d6c88a547986ba3882978c75325e151de3b48684a8eb512418e54738ea61d5c5c05463882e518aa38c01d02724e6aa37c9d7040228baa36c5df0c5551ae41d8840a8d31d849795467818a185aa32c38d078605b41bf5463882a2aeaa2ec41728b951861e086f50f31517e302879ca8bb105455853318a7e4cc29c9c3c127260df2880c1032201344e3a0854526f1190e3218d12a31f1b3c8c7545b8c8a00e288ac5410be215ec3c6813b222951660ba837ea8af10ac2b3544b823a512aa2ad42721f1514e1ab930aa8a3162c2cb8b2ca89b0804a26544f8bbe188aa26c3170622047439694150acd512e2068568a893082c10c8038a88f1da4119864308ca1a22a22c4670d11510e0ba92eea88343e45ba543fa1de14c2a1ec597202e04043288772a87720e43de543981de1c3415587cca86f0efc84554358de21c6aa19c6cf23dd50c62948e08a85f105c20a8ab89567105c20a8ab2a85b16b48ec542ba4e2504430740a98152064aa14c5df0f19509e0ae818c9de3017c77854258b024b8a1aac76306aa41daa11c1c70b1a50862948626a83f05742e3541d8b320494932541b87363c62a0cc125062d505e16a93caa82b103432b54138bc6179c5b14a918bc62a4272dc7451cb55046836851724e1503e231840aa81b143c307429b80ee0a6aa05c0370a99502610083109f9f05d47e7540782ea4ec2a02c36122f5500e2018472a80306340c793ff80b204e29ddd3bb0bb54ff60ba838d26d94fee2d18ac8a7f31b642ef92f6a7eb0b549fa53f78eca1e629fad3ef079e1b641cd906ca7e712d427653f1896a103427653ef85aa1c529f6c5e120e94fae9e493e980ba06422d9c5b323b14f9e2948714a7cb10a432f53e388061a229f0c2d50e254f7e0928312a7bb4c0c80653db818a18529ecc59f26394f5e9b6815d0b8e4f562ef92e4a7a7177c3cd53d18d9a492a9e7c11d27912c3e2c28b0ea79b1b343334b058b162c129e5c1c707a947562ef91d4a79306340c880f3015d4f1e0108037088d1bce379860ea77f015c1284d398e96) (ReplayFast.packedGroup 6 0x1694039807119de16d46e088ad80ea01cc1a794790e8a24d4a8d8566911b01d4038825291130e6c9e94869844609422bac0e700f5019e06680670bbe486c49787750aea02fc0eb886911124a4c4714889838e41ea434c07300e2163468f8ecf10d24a4c4524869a03a262a2bac77506ae482a033c775239a24bc3ba88bf115a02fc06681d700ce15d446288690b5a40ac4664869a03a238a2bac92f0aea41c2187c30f0e6115d63ba87632729019e2c685e900ee01cc0388869111a3b3c0e3888911a6019c7248cf50aea0f441ea839b223249c43b688a480cf071c43485e50bd2005403b807100ce009c00d85771a32051c6fb83d107aa04e42b0839d01ce3b7486480431831234e03b807500e6390c2bb8ec2915b24bc2c680cd017e22b467591cd111a075c0e38966915b4734497858d0bc2033405f807300e2009c00d81d719de04e44b381c7115a442c469496780ee01cc4b34ceb925e163406680bf00e601c48e681d71a3e414a4b3ce4d0aee3b924aac39d079d22fe90d877512aa256c8e68ecf1afa4b1445f4955925e163490d8de911491dd64aa877512b74a4c49747758eea25546eb894692ab549ca82895501a2033430a8763125e01cc90d89671afa256c67583571ce533ae038814706ae35324adccf100ea01cc4ad83dd19d60d3a678c07319e238a46fe814b1bd938a60a381511c9d35f649780cd017e01cc0eb88e319e2071c6fe81471c9d25563ba8027003604e408e857f01a2033430a876324362654452898b00ea442c181911512a933ae181898ba0a622fa4adc99500ea01cc9b383448eeb1d8c497807300e21dd44ad898b19d6163449b4ceb8ef225024c5c07300e2169449b495b92b6262c717951d131724bc4c5858d2a4d262e4ad877501a2033430a9527125e01dc03985e71afa3a4c0a38e2892b71dd44a3892f019a02fc03980710b1a33bc0eb83631bd226523bac76312b6251c4c58ceb0eea2652675cde9128d256e013801b027224bc90d895b270a25024adcceb12b6034406686151afa24bc05f80731d8e1634749814b226a3bca763c07700e639cc7dc856f1f4533ae06880cd0c2a3b1c6758d7d0a86175c039898b1d2605ec0a58ef299d7150c08e8ceb112d3b1e06880cd0c2a24bc08e85e7112e150c2f38ceba0a6548a3b1d21b0ec654743b189411317163449747638ece1d8a4bfc73f0e7a05d4725838d19d51d8e4bf898b1a361d8c06880cd0c2a549449780771d8e071c7734ec793163b324bfc98b1a361d8c06880cd0c2a549449780bf00ea25fc0eb81c71d8d25fe68d8763243625fc4ca5527a43625023b1cd1b125e1d8c3b38966aa4b486c47155239c9622c276ace731daa3532a90c38d06fd097e28481db04bd547e25a86baaa3b16944975511840249124c5c92f2a22262aa8dc01511de10dca8bd24f126554462d28d1aaa0b486c452497f8ea21e24339876912fd256e497895b0bce178c495498ba4360d5c49780d1019e0334a82898b0ece18544ca89670ed225fc38286db1f81541603a807105e209524b3c9950bce2502497c967125d539e3b483532421348e0a381451a45536e34a876ea99b1d0c39d834aa95b15fc6f44967a436259c2c9875724361dc44b34e319c6201eaa3cc07700ea01cc3b494f70e860d3a6b8c38b1ae134be3658d2ea4ef0e4493b49818556260288bc1a1222d37ae3628deaa6bb0e3ca3c486d8da621b228ec1bd0a39243e1c5890e8137038404d51b98d9246e295cc38929b542ce08492488b7f03742df4ef7811642ca3fcc1a11ded097e33987f904bd4a669ae83d4a52f085c92545c9872a1722381c7650e061e62937c2310d0949563669434a42b197c9a08428a1bb0184223503b8c0e18ba1dbc1d5076d0f4e16a83d29f430f9c7b5c2bf1ee90ede1dc83b701b138e61db8799057e438269ac6010c5d2b2e1c3926e926f386c6a581471ce119be050929688830174030818a88133dbc7858dd10cde3cb20b5c74b0d9a4854366840902d60e640568217257105ae20486cd0e9647bca89871b0db224dc220843d02d5110646292c9002a24344578753253105ae366840902d643d439182f30b6e18ac31981cd207505ae20484410d9a4d04a88951302d610f4a8486670cbe1d043a1873b0ace04b4475803900e6033406783c90ab123ae046809309e505ae2049513088216ec0b5802700e201cc05f80cd0272075c47592c924aa33ba548c08f0126176a0b5c16b126f1b348ad416b8c7605ac20486cd26821104a89842d295a152c0b9885f8992176a2acd0dd069105ae0b586cd0cc24d04204951129ce5334261951704de49b44be84090d9a4d042209513085a52b42dd874b0c1a156408a810902261d1c19b83411d563eec7a98f911f723ecc7d08e1b03423dac2408a908ab31b349a084092a2610b422094ad12fa24dc330802d2936156471c818b0e4609147bf95048ab312d4016840d0b76046c08e951b01823d6442f8d350ab238345654d359c5e2b8c5648d3515d905ae366934108121104a889513085a52b40b58661005a533426195172a374c3406c54ad807253b4047808d017a031ca5655198e7a1cfc08d44418d9a1104980551785c654563778720aa271b34846551188121d2ca1953c3871a023c04880c701923cec9e144098d9a1d2c8128408aa1f18e4a86c7690466))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8404980910d8a37ac35f89830db2452c049808d0122023c87a8723122e091c12082e9049602eca988db909ae3c228f9d299110d452e8a58d4711cd452e68788c325d6265a7b0cf612436230c3b380cb0192031c05e914b130608cca7b874323e642fc1a551f3811a0244125824906a60a5c454953121a93d86048808f077e4cd21c2c3851ace3d8490d914b92ee1a3c7e5898e870b359c7b091f3070a0074017866b22961a3c90d8997131e4ea417883572182095c111838f29fe4c2a9d4c9971186239c975c3a1212947ce06480c70122023c99a891f1e75452e90d89769ec3486c4c14e9b8196032404980912295359e3b4864125d53586048808f1a6d354e11986890e860d1a69ed0bf069d34de1c383809a1f024404783891d352a463b286412ab50e166b38f611a8a023c68780911a6e2f8406480bd1ac20e143b291f30f2a1bc46a993a9131e0da43c088c323ae4a8447382f5110e0b5469e43859ac20e1454880cb018e185a1c2c73d0e821d14344832d011e343c0488d371aa60e14ad94d61811e343c0498d60a753023c68780911a6e0094018801d1aa64ea4ad9c3691185359ead9921b12ee1a4c347890b131e552c7e58d66aa9700c400e90f50962552c2564d67932e032c063896b0c2a359c2f389449ac317646b08958ab67260c1ad8d449c671b4c71955b185d21b4439148f5887a23d443655af8122024c0f3421f8daa110c10f4a2597d6289466755ad898613b2ad1d5a313fd56ae3a4874d0e9e28bc0928b58ab5303dc7ac54918906123ca4855a783f2095aad2c7490e9a16daacbc77d0e455246acb8cc6944b120c6634a23a922288c34a8a24ab47105c4fc55a18ba640daacfc0e901ce325aaced1370d09566e0ed8228ab331cb418854ff87364252701ce03024a53fa8e3d1c70ca553fe3a4874f0b3e2832701c74d0e9e27ec70187490e9a169459b4e038e9a2cbc70187490e9a53fc59b4e039c061d2c39a87330efe1d243a6877d0292054c0aa8b371662557c4dc9599166632bc61d8c5d17d607440d6824b0486092414c94f70d0a119c16290beab331d343a48b371c060d32acbccbf00c6561aacac1db2b270a9c8a8559189ce1132404c0e31832135c404558f83d6389aac6c03108e5562e26b9200ab13015c89f55878e961d3489f55858e961d243a69580ab0704743bf939aab032d4c5ac868f16ad2d563a5874d16aa1a5434d8b4e96ab1d2c3a68b510d222d52701c7490e9a1d3c7018a0d024a2cda701c59f0afe1d2c3a68b311236246434d8b351c0655fe2d28b2e9c071df4701557d9ed61c6a701c7231c0618caabdc7490e9e55e60928a2aaaef1da41a754118d963e8632086bc95970ebca08927120da0e1c7d08acaaaeb1904ab9c6f70d7955c61df936d2adf481c1a7556d8e9a4092ab5c3c7028555a62e7860eaacf08ccab0c6f70c825582ab2c74d2ac70d1c1a581b9298a050aab0c7650d0934461c883b51a21557e10091c8aabb1b64388555b8dee1a0aaacc6390da6197c21692af2a19555e37b8e90a4cf085c36a9266aaab1b543305553887a158a7b5c5171ed5554637b92f6aa9f145c287828ea9c706dca71554d8e9646d427586d51f51552e22685a90891552601e8d1e99eb067c0cb8cf4aa8f18740e455458f02063aa85c0512a15550e0308562a52f1b5494b4deb8c8237aaaa0c6d30ccd46ae1a991aaaa7f1ba4147553d8efe0632a9dcb7b0b0e2d5aa9cc2b3045552ee39e94baaa6f0a9c905c67124153a9604480871d4948de2849236a447010c1fa84d9244654d606e807aaa67104c3294a5b952a296c5c0553192ee221c10088a8902b07243f78814a01340240ab952f829639c2a96c031089154ae0828164aa530e4c0c755279f2e09ba6b0cd670b823582a91c50f23e137be0a58deeaa3b3e5c831435f86be40ca67ec3f70a021172672c9f320a62922458c8b119fa3392a8dc65b2229541601a8448905336646c58d911052364aa75c1451b2d426604482a504e64262a49c0570102129c319547990561f1a9e9c0f7035a075a9cbd397035a06329cac05302714d9e07b81d6a68b14342008472a40b19b4902880310aa1a8a905cc8908ba4566008801721393b2e23f8eca915b1b1c45651458a161b9a890c7810e454446073911100f526d64db91211bd226d289ac06322b2088a890c9b52436164c4db511989f214ca88ac063044516ae2d584e0a21704d44b750a78a1e134283dc1351d4141e64de8599139d26ee2d2859f13753d6e4dc94929de71d3ca75484b8bf205943f1884a9dcf15fc9534ee584661da476ec6410d093b3680c85629d8f17d43e74ec384b2377a749c3b307d939261c78e489ce70e3c10d8e489c9f133c2ea4e4d86a241e2724c351235538a607784fd2131389e0318dfa9bfb19cc3368fa49bef0a9c7134ded8d9247ba6f2c0ef228935f60d790a69a3f01a48904d1981de0b642998847103133c626a841e99d7024416080d8983314041fb845a9317040c0cb816483eb09bc0fa86ba92cf0f643c148bf834e3d6a458c15102963792456c63b0d791d8e37586bc80cf019c90d8941112e1dd43b1807500e622c445f83b5069e0bdc1898125115a2462469c4311f5122fe4978067243625042d29345112d22c6033921b112e1dd43b18ecf11624b14468892f038e02fc06681d71282) (ReplayFast.packedGroup 6 0x2ec0fd8fd1071a0234047818b023a15fc2d2863320a622d2438c08d011e54a2437c5a90c6513be01289870d2225e2169c473095107ee05d81fb011a023c08e818a83f7494401240bb90e202ec012901d127d02ee490887103f60b4c05d80250126023434d86a10d2a21bc47c8879123a10c42774879a7b20092437cd3d11fe23cc31c9353081a10f449188ec85a70094450869b0d421a5444d8893255e227a0fdc871124200940fd88a10d3656bc44d41fb911621c405d81c1004a223c44c811d27360e341cc81fb0d361a84169896111ae23240928895119d0b4e08e887d10ee049444a887883f7024c046809110de23844a88915117a22041ea8123023e435416782d307a209cc13c81fb073e3bdc6e2489990e256bc18982f91b92264244ac5a91cf9223e0e9888b8382009444a888f0d3625744458910911f21c406380bd03ae223c44a802512c6169471783571a22239a44ac0c7017a075c447808d0daa49da447c871004a031c05e81d7124207044478895203a24c244ac393003a023c2d293cf24a1223e44c88a1112a222e2d2942090e3070401280912b5e265c43882cd07aa235c3488deb11b921ce3a68ea890e356bc490801d005e21c411183991f9921c64cb95af124207040468091052e36bc08e81852b6a222c438905310e5222e0128db5111e226c44583d10d220e841cd889f211622aa6dac31305f20c5c10088b69b5f43d4048808d052e007404791212791359e2d48564932f1b1484649238b3e0402490c74f072e248c8ae80bb072e4e6c09a8923023a009404889970d22359c6f589209acf0e5c9cd811d004a167c706492381760e5c9cd811d026a0094ad789970d3625448748922932f2534874891c9323009445b869b1179263e11c93bc91cf00944c8869b12f121f601288810d3621f218ac38f1c9902ee7ff8093005a024404785db0e8202eca3887810d8102ee06480c70176074c018801d21364f0c1e4808f0126176c3a2873d005a050c1a983488177023c04985db0e8a1cf4063802d02863ffc05e81d71ace0e4c4739470804b031c049802d011e02ec90d831512b23ffc01283931ace176ca3881430e7a1d14473c351076a0d22012cfff018e009405e808d006200b400e802f03ae239ca74813891cf0234047818a8c2700940468031003a00bca744315a43602ec4b580c7017a0234047898f062a239c0eb81c7031636bc08e8dbd115256cc8f9431587260c541728eda862b486c1c9898f0b7a02ec4b580cb018e023c7e883151ac20f741d789970c2644ca18ad21b017625ac6da88a90726230c17c939b023a0c5490d80bb12d636d4ad795309b6b0e4c6da4efd8bbe47324c7d21b017625ac4c783971b7a36d6726811d026a36d26dec397274136d68188926931f486c05d8dc9118625ac046808f1152263c0c58fd12b6604741c9888711ce071c83892991b69263e90d80c7017a02ec0eb83931b9216f44b580cb011a007401795af131e265c30985e31dfa3b6c7819531044636f277ec8c301920074048802f1afa0b94a9882231dfa0da478a4f03ab5e0e4c1e5801d012200bc76d953104463bf485e8f029db70234048912e9b930e34ada46218bc2188269ec093011a10cc277498fa43656bc7e58977131e1a3c4c186f71a79359e06580c70126023ca704355838e4d8205dc355019600c405d846b28d211ca1c2c3871df102ee05d80911bd60e1205dc0bb070a0d5406580c9018e02f46b3839b1a7a19fc85f92cc9acf02ec1c29557070a265c69e86d92146251205dc38501760d52434c6d7204902ee473898f0192031c05e8093011a02440478f011a7a1e0436586c90db219fc37b95b5110e0bd448b80bb132e0f2446182d50742372426b93ee870b0d54065958c86ab21a41aa838510d20d4c6b3898311ce39cc1c789770d1e263c985839b076a265c98986d921290e164348d671a1e0324063809301220f2c1aa8983070a0f24ad789770d1e45544c7438590d20d5476d95af1ace260c1c2807912ee1a3c349898f2a96242a76dc86907960d544b58d0f11860bec1a980cb018e02f401681d7038e25140a183490ece265c30a8eda9b6b0234048808f1b5e0da46da4d53807a450ca9a4d3d812602448fc4869870a01e406580c9243634f447383572182499c3b4823310d2354c34382f1076a114a933c3852436430469e88e706ae01e400e802f24ce0bc412b92ebab5e088a933d21b130656e44c750c1870a486c69e88e706ae01e404682e52182499c12a898f12ee08cc34789829a7b486c454808d012234f4975955b05d2541c46152eb9a7a0f2c90d88a900620074975876904661a1c90686f12a6243549e188c2a5d7486c4c1921b1a7a024c048808f1f961b144cb86bf0db24bac46194ff266934f61e58385243601e406480bd131e34f417a8869130656e634795af12ed21a600e802f0ed208cc90688689a7b486c4c795af12ee1a3c4c182330ed239fc06580c9018e02f4adc839b1a7956e690d955b118622a40468091079e435416681f9052d541ea8382969f9b02340488fcc9e2f3c5c35f486b891221aaadbc6d3214156d61818ef8870b56bc1c255b387323f42aadc091011e0c0c82853a984861a2273fc73f1cfd452e42a88029ec309cc6ca4f099b1e19446cd4385a43625dc1c2898f0d1e359c4c14385870a)) (q (ReplayFast.packedGroup 6 0x19c423d83f30a0e117441a90c5213e210c8678d93058a004c6c48f850a2236846cf8dc51b2a03bc114c70f113d004e6c88da70ce2186c6d190351b3611ec1f98edd1b4a141c22e8835213e20cc8228229002622fa30dcda11e2a345c6c88da7004a03dc038861b1b3a14543ee8d9310b603640d781ab1051216e68b8d911b4e0afc6ca80ef0e1e216c0f182ad1b36363c784804f04e6350c93582048f5f47ec33490cf0ff61ebc6cb820504963d8268bcd171e2b40d46d180571b4e03dc04084a31b42186c6ce4d179b4e36446d48d9b211a345c6d1849110b63c5268bcda9211a366c6d38d911a2e3c542468da09a2f369c07b8f59094a368468b8d9ca11b369c3858dc89e2b363c78492049d6b4c543524cb388ea125423683f91b351f7628a80f700e202448e282c51b3203647c282b3036206ac6c48da51d6a32cc3ee909f245a3c52659ccb31b461294824802326ed1f6e0d2806b0fb6432485c90d7002645423edc00d001e1f6a841c70d253941468288d88a0f3044ca615051867a3662818d0a500f53ffe6cf93451b393f3627e911e9eef06f43ca86b70bb6185a78ac85b1b1d3c0e03880f901b110d60cd82a910b102ce05980b709f613e427e84ff1b3a367c6d28da901264d147b584351b293bde852822a9b67310c6d94eed9b2e0ccc6c44edd80e203dc81a81b10c52366c9b38edd1b3a36841f984fb08ee369c0128d170a2e036415182c50592364c8b58d909dbb12942128f770b713b6e08881429cfb12046d34e6988ba39363388da69c5b03dc7778cdd1ab238360208db581d201ea351c6a308b9345e30d8da3206a366c1f98da903861c246ca82471a2d186e01280f71ab201c427d806f1c1a004400b83f71b3e38b46da85111c9a19c46c882c901b206540d881af1b4a366430d87d91b91393607b8d5900e213ec22f856f0ad636246d281ad240e42fc7b58f211b160b246ca8d990342364407792089c1b3834716cda903863722706c0f71ab213ec6da845d08b619c42b7856b1b2236246d282c9035a145c85f4db5804a03dc6ac807109f620d4862909f108638346e28d951b6a36f2706d0c51086356427d85171b4a186c6de8dc99b2a37161258d969b7b03bc38785369b6b186c6d281b101b20a8c16282c91b2636440f1867122a136be0e18da69ab3120c23f847719ba368c81a8d9a9a8709cc16c4d3d8666365a68bc66b1b363c2423d89850d474c543514c7b865a365a5a2c06d0fa6427441e8017098129360449274937703bc15a8483246d264633690cf1006208c6ac898789fe36824c0c70b0cda0a9c4c0800f22a2478c4014981854e01b4873884f0dc1216e1248d96909b0cbc6cb44659b4219a4153867f004a01e41668bef0f9213ec27f84fd1b3a36a46d28077086a363407e8f211b32052c6c481bb08ca40f233fc003001e467a21ac6690362144c03b867f1b22369c15380250df603646d080f719ba126c33c8d9f086a40f233cc08b09f21f2221acda701ee337433f8d910cd221346cc84351b3654e4852832a88cb119401286790cd201dca9c90af0f6601ec01d8143022a5322426c0f70a261e548b284350965203e27c84e5a07a367a21ac67f0cf219f45f7843523ca1adc355880f105110d603b8da7004a3dac6ca86790cfa2fbc26984e51b421c3c21a880f83620b2c3ca896707920c0c3a385cf212110d60498077239606c42878bef101e362c8f284350df63bec06c80f719b9203e6cc91cb07f6143c5f7815d101e10d437486b71b264cd41b48a4c901f3bec66e84a308d510d63f3867900ee0fec04984350862532408a85cf0a9917a61c68192844f1e1430a41c3901e26043358481055613ec0e1845d106a213c11341c38e1a0aac077866b090213ec03780110386117c41a90c5109a213c42190c90d4a1b9429b83a30bda420a0e1c0110e1a0aac077866b090213ec03781c31086216c86485370dca17a43ad83a30f19070e008870d055603bc335848109f601bc42986a5044e208c42b87d3107e14dc0e185e90b16188a407c2ab101e215c11349799b2a0aac0778483246e36444bc823b1b2d25e66ca8da70cd6120c38684fb01de363c020807b1dda1ee43dd884d108e1a94949853692c713ec6d04815a2ea0f340cd881486e70dcc1cc906292bb0e640508192927f1b3c8e049318ece248e1df89218dd61e6248ec91d1aba120c7ee491d88ee11f46bb49158b3e16945a24911a5222a8a47fced31a2e053c723488187162202479c9bb20f1239e7348d4291c3238471684d91b41238626d84d51b3d237607491ff113d235e1f98984919f34c45db48bd89f6187c23f8536917718148d648b799b6331c3398c82916b018c22648a180ba1d2c3a688a09157210441d84bc91430fecac8489f89aa446244dc6190b61226644c866d0ce2332244ccc850cd631ea44ad0ef0a65223e02e95868dc72894240849b17c10ac615886e291171ba476e4881a0a206d41be487d8a7e171243cc48308ee357a277c13509dd184e119825489df0e5c9cd4025ab5e00920fdc21b235502ee21b935e804b009405d8612804b13bc0fd802511421a6c44d44ef817656bc43c8d0f004a024c04891550d8a37ac35f84ef0db21d4c9ae878b004a21f434888b70742235a43ec8bb0742237243cd5af03f60094048889b0d2237ac44f41fb804a) (q (ReplayFast.packedGroup 6 0x3a1468b8d9d11c204446c5808705d6068469e8d9100da044c08a8e690fa620f41fb806d00262fbc26085bd1f0e1d1c35a8f609f0f1e3c30b4e85906223840888d8b010e0bac0d08d3d1b2201b401a8e690fa620f46d28f871b3e170426083f71d093e1e6c58f7780da1adc7b0d0db1b253a1668b8d9c9cd3345c690c9631b3933c627e8da0906320c4470c8ab1b4120c66d488310222362c04382eb034234f46c8806d11c2439c4278cf11b4a34846e2c66d1b4d34863c382eb228933c647080351aea367469e8d910ce604446c5808705d606843d448e18a1214147ff48318ed204540898bef0c821d1a340c5090fba337424188310cd6369a33dc67b0d021d1a09fc013117e04fc6d2856f0c2a368c3148f611b190bae1758f091b2a0aa484e44bf827e411c60c42eb9b220ab46c982b31b320bac1bc88e1056a36a400984bf1b4a1e547bb854b0c2d12fe6c882ad1b260ad46d486b71b3e0acc6cc82eb06f2362c1b282a71b2a004c01682a311c23c0c66e80271efe36346d080b901fe17048f687eb107a130425f83f71e3a367440581571b450bae6c882a71b2a004c01682a311c23c0c66e82b31b32009c7bf8d8d01b20ab46c982b51b5200cc5f7906305d6385c1838791022a450a470cd91055a364c1538d950566366415a8da90546004c5f788e119e235f41e483071b1a0f6c35a94c5068253ac6c44cf1856a36a42888d9f0a2a36741fb85171b4a36841568d930566366405c80ff06ca0de46c591ed0fca431473e8e6891c30ad437e8da88f231e449c74827834e068c6c48d8b02221f2600981428bdb06747e644e58cda0ad48a88803108e208c2f6445f8ce611720cac2a70f5e36340758515033201b425281950cd211b44be842507e20fe46cf8da51b363e1c78e8825083e369a0cac2a701d6076c8a887fb213e1fd40ca8da509fa47a404584e4832b145481e91cb08d6367c6cd83f119e2369a009c7c919ba004c23a845f032a36723e4c0131b42117c6ce80d50932123c74240139b42004c27e8da50f9244cc66e47c99b42004c27c8d9f08be36743e48da3094a40f23e4cda1002613f46d281bb1b1206c405ac14d1b19004e6d088ab104e004c6c687c919ba23846cc81b9016a36220cac0d50182348205ac0b51b4222ac22f8d9d21d236440ca80c1029a53ac6d184a51eb2092c6c792391b2923866d088ab104e1f244708cdc9a4311ac011808091c343a46c88da1115602d40ca82b30f511f6e0a68da2816b3684455845f1b3a43a46c880d50116021c05a8d9f1b1610040d981b5036e36246cc8da50fb615b423584a51b451f260098d8d0f92021c6c581b322851f266d088ab104e43a46c881951b8a1f22009cda11156209c8748d91032a004c0d581af19ba362c6cc808705661f22455c0e901da42f2413c66908be36746d0882719ba1ebc6c68d21094612946cd8da30c3e117c6ce93451b42367c47083f5115614c2690c45f1b3a035423848278cd2117c6ce819501aa3e34690846d12fa0fe46cf8d9b0116209a7c6d0e91b223716159911f1b313486334904908be36740ca84a11b36010c68f808b21dd209e0218d1e88bf43a46c88dc51b1206e46cc82b31b4206b46c680ed08be337424184fb0f4619cc6d48da11b8a36240d68d8d01da13ec0d98d8b010e06548748d9100da06e46cc82b310b220fc0dd8da50c3a117c66e84830a62134c7e687070f9e209c06a80d30cd21c143c285fb0b7a17046cf8d1f23e2010c6cd445fa1d236440368da11b8a36240d68d8d01da13ec0d98d8b010e06540dc8d990566432486b845f1a4117f623b8e8888bf368427d8dc51b1206cc6c58087032a43a46c8806d035a363407681b91b320acc3e78827219243140dd8da501aa034c23a8fcd0e0e466c6d1856b0bfa117c7c687850cd21c146d44dc59b4213ec8748d9100da06548ae8da322d636340768dc50aee36940de81b71b32362c15980872192431486b814b19ba34848cdc475094e369c8cd8d9a9a4343a46c880c11eb234826e2cda122d6363407684fb21d236440368195233e36640da8d8b010e47146e290c9218a39f422f4dc5a1d236441538d9522d636340a58dc4a38b43a47268d90a33f36848b58d8d09f603b48748d91056639343ed516b9b4213ec8748d91002606ac0d881af19ba362c6d28d9901d215dc433515d9b4213ec8748d910ade05346c68013035606bc66e8d8b1b3203a44334dc59b8a3372690cd211b1d447e0d781b9223d450e0a58d88a26706ec0d8911f9b1244660a58d8ca1df4d146cf50e9832a43a46c687af035606c40d78cdd1b1636946cc80871b2e08fc11d8da71b2a363c07382a900823684846c49b211943a678a814b1dd9430607580e7217b36343d78cdc9dbb0aac76e50a59016367284ecc7b1b31423627e8d1ea093368c77d8157035a36327b0c14b1e2b186c66e4f09847e365a76ec70b05b93a166d1880b1b35264603b802501b23ae416382bd1b2636444c88d948bdb0ad427b85130a1a1b946d28da11b3e126c07486790bda14da6a1c0e91a3d345e28a847290b712243388e84905303ec7c247dd848236bc6ca47af8026186e1218d968027369c07b8d911a2e186c6d190350026367425287dd20923d646c980230076363c78481e30f5d004e30d8da31dba369481a8d9b1a2e36446d3802501ee) (ReplayFast.packedGroup 6 0x3684470813f022e36440588d9d1062362417580111b1a06643ed40118162367408b8d911ab200b401381691b5200446d28f6b1b2a1ebc66e8e4d1bed05a66d080b11b3a045c6c8867311c204fc4188d8905d611840cc8d8d0f5e34f209fc8e1016236744188d890ade368c08b8d91002236940b48d8b004e00b409f8199034a36346cc87af0c52219c66e8da9057636844dd8d951eea0f7c8fb42bb8c52035c0b99036827f02c46ce81171b2204fc6d489911c9a0bac08b87a91b2104fe09f81171b2202c46ce82eb0ce61ea40588d9d022e364433986d9002236940b48d8b004e00b400980890116020c6c98d9f0a1e174c06c94670d721a3209fc1171b2200446d281691b1602c46ce801301ae04fc044808b1b26367c16285d31b52185c35c86730d1a020a09fc1171b2220c46c4806b05d6432486b813f1b520b14426413f8162367417586730455045e0088da5022e0b046c9808905d60aec6ca90c11062362403582c71b3206943e9883d0d02439c41080d7002604fc6c683cd034a185c3c283a68d0305a46c580b11b3a16f42e9924d1b3d04fe3d78cdd022e20c406b80111b4a05a46c580131df618a40b9860e822f00446d281691b1620c46c482eb01fe009c016801311c2045c09f8da91322145c06c90b9033206946c68d990f2a519c30a817703aa0f2209fcda10fba33740588d9d1e1225e208bcda10022369447081691b1602c46ce88311b120bac2b78da3027a045c6d487dd19ba052c6c686290fbe367c0458680822f20c46c4813d0022369447081691b16045c0588d9d00d60bac07f8027005a004c4c8851710b21f3c06c87b3208a04fc3ca87670ab20d246c7823f048638b407e47dd81621f746ce48678a2e1e548b247df8a1e5682008c8671b2200444188d89034e02c46ce857702d2362c08c811705d603fc5f788e1217202240458d931b3e1ae419f8746802323846cc80110162367407f88311b12069c2bb81691b16045c17590b9132236a41a487670f0e2522008c0b11b3a03fc4188d89117e1f7c41b88671b22069c2bb82eb047e2d146ca845b2182004485c4b458486369c2448cdc90cf238443349918112022c6c986b71b3d219e4188d89034e02c46ce857705d61f6e7268461991245642304169816236744b18087132236444188d89033e1f6c6ca90c102d219a417587a88fb734846d488311b12009c0168013057e23847c38d211b5220c46c4819f010e02c46ce806b05d613dc28885170fa6367c6d28da1106e0fdc2bb8e7d08b505a60588d9d12c636540b48d99218234846d488311b12067c04380b11b3a0bac07f90b90aee369429786e58d8a1c8a0b4c169218234846d489911b2220c46c4819f010e02c46ce806b05d6009c01680130fb61f2c87388670dca20ec41085770ade364c6d28da3168a036435b8d9f07ee13042de94670c1e1e1431483a7079a36320b4d0c11a4236a44c88d91106236240cf80b11b3a0bac07f801301ae0b2c1628d991b260da474286e502d2141c2de8da50dfe185a690c0b11b3a14244c88d910ce620c46c4819f010e0bac47087a8932323843ed88311b12067c04380b11b3a0bac4c88da91b2e090c6d38cdd0cd6446a4c8c087106236240cf82eb00d605743ed87cf208a439c41095190162367407f8013060e42e445f811b0ade36942a58da30a2e04fc30787850f2a18a46cc83491b1a0e9c11f83cd1b291f6e0588d208dcb20c46c48087033e03fc175806b2155186e30d8d90816320c46c4806b05d603fc01a80b109ee144c28685151b4a367c6d08da9034e022c45587d32172211c2b68da30dca11bc23a84a11b36369c384889e8dcb02c42898da51062362427b81a71b4222ac07f82eb0a1a367c04590b900d61f4c42390e7109e14546d480c5003e19a4233808119ba369c24d87090a6e179c37240b1806a02c423540b58f5e02d21d2c575044f001c11240b188ea20c46c4803500262fbc7e68d990fb602c405b81a70332067c6d28d8d1b16045c08c83a51b2211cc11388071dde208e4c88da8844f3c1c6ca82eb006a004c5f784730cd2201c1158da910061c3442388230a6e1b9430c8226874b0b1c1d247db9f9a366423a88311b120bac01a80270fb611cc66e8669029636346cb8da1115602cc7c6832d1b213f3623a88311b120bac01a8027034a11cc33487db19ba052c6c68da1016622ac7c682331b213e3633f87a88fb71ebc25287db1b193c1e4188d8900d60bac01a8f8d05760af415c8d911b32364c0d280891e0e23848644f8d90623624013802d00263e1e06c8f0301f6446466e467b8936369a1d2c02d004e004c06c88311b1200d45f781a70332067c6d28d8d1b160e9408b867a9eef3c246c84f6181f6446233dc67b08e53c1e86b91a5219d3a163f290d703c608924c8c9911b4d39a66cf8669268934f66ac923719b9213689e8d92906320c44268d98968b13dc28a85170a2236746d28e691b3d20c669e8d9100da04446c5808705d6068441888e1168a13dc28a85170a221f4c6ce8da51b3e20f4734c5c1204d2d1641888e10222362c0d08d3d1b22021c08a811305d6004c5f78e690cd2201c6ce8f071b263a1435b8da51b3e141c2e08b449e0f0bac0f18f069d0b1ad435b87470bb63e1a734c83111c204446c58d3d1b2200d47348e851eee367a742c0351062)))) (q (q (ReplayFast.packedGroup 6 0x6a442c413d85963dea08bc071094e52fa083c39307d502de02991a8816b13f407184d70b8205943f590b5107a1f0c25d8009013102ce2e0914c816303b48d140139a523d446968afe801f1c1428886c0801b130c003c6c9051d000e08b8d89016a337488c801301f6365400182a91b320a9c63d8d908007045c6c48013016a33747b080031b42004c05f80b5016603f2001c0071b2231ec0014007800e363c0ed917f000e363c05a8cdd0082045c6c48013018a3bec0a58d8d1dde05a414d90a51b35001e08b8d89002602fc05a8cdd0022052c6c68eef001a1ecc0b48d9b000e200c86b909f106e003c044808b1b26563c6cf400f816a337400981171b12052c6c68eef02d2366c77d80db00d243248f4813d1b4a472c6ce84831ebe0a6a003c013022e362405a8cdd02963634777800d0f6605a46cd8063044a02d466e81691b36004c05f80bd00220764003803905360fe46ce400d800602d466e81171b12004c06d806917de42bc0068859033e089489e8d8b03b2364c4af828705161e0a006c00f0449000e08b8d891b32004c05a8cdd0162364405b81071b3604fc0458d9f0026021c6c5800d0006045c6c480c5016a337478480fd1df6078c3d987d71016367445f8da50c521f7a0f1c0b519ba004c06d867b00f5041e08b8d89002602d466e81071ec23652083c0b70116367c0448d93022e362400980b519ba041c09fceef2231041e00980db018a02d466e8bef091e365c1948335020e1ee43dd8817108e369c3878dbd05ba14cc16c86190796134c1389021280e1ae42038746820f02d40b48cdc816f045c6c481a50026036c05a8cdd00d221643d98da1016e05a46cd40b7822e36240d280b519ba004c06d80bf017a00445f78d9706520cd405b8d8f008219ec68f40b783d236ca058c1171b1236640d2801301b6031405a8cdd1df6052c6c68eef01f636540588d9b1016367424181070006003c8bf85748163010c0b4848f1a3e1ecc0078f368027089c6ce80b10026144c4138da48027089c6ce80b1022e36240d28d990026067c6c5808f00ee069c6d28f21104502c66d080b7044e36740f180b11b220a9c05a8cdd218204fc6cd8043091e347c33f808b1cd104fe15d8d93012202dc1138d9d00ee078c0588d91054e02d466e90c100d2004c1fc813f2192022c6cf850d01b20b146d482310cd219fc23a903c846302c46c88dc5010504fe1138d9d046211ac11882271b3a14346cf808b08de19a409f42bb816e078c0588d91218242c2118c0b519ba078c0588d9108ea0ac20b4c043091e36d209fc0b703c602c46c882a721821ea205bc0b519ba045c77d80b719e2369205bc2271b3a472c6cd8da1016a337405b82271b3a078c0588d9109f2123c6cf8169268904f60088013027a04fa113cda103c602c46c882a7016a3374860848309f639343d1410780d2432468f90d7044d02c60f182cd016a337408382c91b52368405889791b3902c615d810703c636841608d93218202d466e8da70936070c1188d8f12fa02c215dc107059236a40f18da10e1a13fc1608d9301120b1c6cc82a3019201d486080b519ba11d40e18d8f03d236bc6ce8da70656369411b82ba865702d466e8069002206a48468859007620fc1d241c3808201ec3d990d9163502c60f481e3016a337408382c105920a8c06b80c900ea00446cf80b10656366c031803907fe1b0a083cda100ea078c16680b519ba004c6d38025093603640838d9d038636a428b85111b4a367c1d18eed0aee12fc60c8005106e1eec14d44618086123c46e41e383c6365214dc4831b69078e6d38f7703c60094009866d0ce236a46ce82bf0535078e0f180b519ba01dc6ce848900ea364447084611b1e09146cb4461ab360e9e020903083c70e9c6d48025016a3374009846108ca364434382b503c644e406c8d9311c20af404490cf1b32435c23681171b1206944c38f8c88db02d466e8495093a366c6d191cb130e3e0c6d24465846611867bb83a71b5202d466e8013056a078c89c8d9311c2433c85787b308ca3674284846088cb02d466e8cb3016a337403d8043022e366c77d83f9094211b20f1c2b5016a337427b88e108c23674289850d1b4236946cf8709093619e427281a30352078c6c58d991b260de47b281db1b1d118624487a2874f009405a8cdd00260afc6d080d9115613dc28a85111b3a367c8958835213e20040208d8f0472364405a885b19b90e9601c83f90802366c6cf848d113d02d66e48da10c36004400980b5027d065615384fb090219c46de8843218a435c6e540b5854e43046d387af1b1a066405a8d9d09f6120490540b58f5e36340cc8da7218202d46d184a5101e365c4c082491b5206546c742eb89f611dc8cc41079b2a1c3c86082eb03d207c46c781071b250bae2868d9f0a26369428a8da9218200441d18f1509360baa1d1c1a703524142175c06901160aac27b90831a3e3c7401d83f920810aee78485131b2a11cc1fc8d9b008610046cf82bb1b46126446e870f1b4d0aee8e5867b1b364d140218d9f1b4e3c246ca870f11b90ac615387b721ae0e920b4c2a7218219a433c8d9f08ca369a09fc1431b11045e00887c88163004c03a8ceb1b261ee440b87b310ae01a401280d9226e0b241638d951b523664860870b0a0a31f476e83a3056100460588d9d12c6) (q (ReplayFast.packedGroup 6 0x379627f8de48cdf0e4c33747e983421fa2280c5012465383624d8e0c8bfb13ec2fe47a38c321e8a688c3571a2107be0f7951a96ab2d54ac24e13807a54d26bec2bd1af91d8e36287629c171e148804d798ed635e26d5c6d11b553816363915a9c031b14a9f4179836605e23fcc06f0ff137de1c6927e9b970c1ca624dc98d8a53026e2c4ff28711d863b086848d1701ac3454daf8b4a4e8a6d6c01f22e135e63a98d789b570e44a694d219a425252322c3050c892b365668ae50bce2b6a6d4d03d09e1369e35d86c10a2a47aa33dc5d30cf5369602f90728a07140c26a861d19d251ac8864da3871a0e64a6f4da180ba0fec27384489b0f0f5c3c148d788f6235a6b1c73d1b0d24760d48787217511e66b1891d090e11fc23c8d5a9ac7494c6d084930916358a6d0cfd50932355a6cfc133025a190a6cec58520b5366e9f985c49b330b4436f87129b2f16b42704d958da255b26c9c58b22f936461ab8cb29b1f1b6c3884d8d87260bbc0e783ee9b171b5cab64d89823a509a6c2c233259935aea7782a09ab30e8496b4d51878a3b22176c39105d93526222844b00ba13c26a2c20111391fee3fd87bf22c534f637b828f0d861b2c8104d2d8ece0d1cab5834a9a5318ec0b5843324492ce62cf8b389a4f1b0435d82c50e09119636d84649a43169c2c9859f15793436abe872294bf158452f4cff81f6075a678c26d03ed33ae7608e59029634aa3bcc31d0e7e1de2673c63722cd33761da87de9967299c3cd4c89875e299c9c64c7d8a521c5a63dc6c70ccd1f261cd87c897df13ec2994bb580921074a3c8098973f566432a4b5d8c6a1c9489386bc8f6301bc3d84b458326062c1c694f4962b2d1458a8b5d07260d5c5a34b8d8d3a1a6c5814b09a85e2b1c2098b08968f0bbc1f74b45859606f43ca8b4516ba0e4c0c9907d0f2a06f428b861500ee01d41c987950596145c9308b47171a0fbc58684538ed2114a5c6c01b02161e545c6835110de04e25c6c015259224345c3ce2f16c3164c4774b5d859606f43ca8b450a2e0f240ba8616968f3aa42974b45831e54a491a4b158f2a06f416585171e423ae404795291e752c3638c878288531d0c18383050852489253ac5890c4129b63b286050e021e5a534c4332a81299e1f483e71ed61e6252fc061256a112a526c09504ea370a4ddc40308d526de0198037278e38cc225499186363b424c3d3fb0ee126063758e9092f3140c76c496d831e01640c6496380be016c0c8493f8d964b2a49bc2fb1de6516a496c6c50d960bd247fd48d1765004e0098d6b11fe1a7c34c8bb491ff35ac47f8bba9257180ca65491f8d9248fa47fc64b1ad651ea47ec03704de0b1466f48e1899245523d8c8d70a121ec246ec04901be3b140b248ab8da224fa433cc450cc5216e365826907160a7a42bc5290e2121362a2950c907b48549a08c4508524c0241bc6d125b51bbe3778e64872b0e54a538322906b198c33387430f020c8a418c43f0acd209e3d1875716b91f2612c836a8f471d5c9a387c90f46280c3a8875516c21e5c303823306a60bec1a5874f02861904a6247a3a68e1f243ab875516c24e0c5af82330ea21e643cb8607125a24ac30283c501b2209c566807f25fa1e8c34d955f239226fc0fc82e704a1209e34f85a70ee5208e1cc818c8f931d5c3a987c916cd20867ca8f5706d23aba407c395042646aa3efc38f05f639241a890e307cd1f5e30383c70f351f263ab87550dee2d823d1d1dd1711147e4eb89cf0a5226da0f8c51f03e2167cabf468d8b3e2d1a340c0930a1e3da225fc78107cd07c628f8b6f0a3e166459b40118f460044282868d068900463d184730cf6473483e85b50e9a16e42bf815d01260d1403a84e52a060e4c4b78567094e0fec2508431086e10e46fa868123e205f40f88511299205c498584bf0d620f9c11c87df0fae0044729880f19fd00463e4801101c6208c70047c9828e35146a78d511a9a19ac3e487da8faf1f7c3eb8821104e051c6a787091aa1209e00880e31047382c8e18e129043203c68587091a19203e0748e611b56470c73347df9cde38640a38d488faf3c3c78887091cae349c0a38e04897f37d40e083e30d7a095c12c81f90fae12fc40787df200a1c2c7c4480f8c4629a48728a1c8fbf1c243868f8a8faf1f7c3eb87db101e20845c29245170d20862f385291619203e47e8b8c8faf1f5c40788210bc214a458a482194424394536480f8be2178c52b90e514091f5e3eb8a7521ca28c2401c5e117011f7e3ef896d10064394a68480394da43e452f47df8fb61f7c50d90e514cd1f7ea46937b0fbb2d842f38b868fb72e24a098b9e8faf17c42f18b6c8f932ea42f18bc28f5f0e1c1f447a98db64df23d1c39302f60fa2346c39304820f9a0f8c47320fa0d1403a84e52126247c0f885b90b6a159c21c8dfa8d0306ac1c983e88cff159c2da467b836e503233cd5230c55186e1818eb08a0b24dc2828de702aa33fa282c14f0292339a272c73d0e8a0d2225fce971b0a051c71e44738726398a176c2ed07cd11b604282a504ea1f32232c68f0e210fae1568a4c874b402447f43a3886215a219ac3971b590cae363826d0852456a16ec58525c50b1e365941105321b648d342c18d9609a436042bb89924642145c38d075108c636b94bc844f52343c441e38e861cec1a3413f89fa) (ReplayFast.packedGroup 6 0x15fc93e4067819e019c46641ef86c221d2033c0cd08a6019c1b08067125e01d403b80cf0d0e1b640f780711282071c7cf83d5132a0b3490b82510426220a229c0cf01a215fc2d785a91282249429e94e7124a3f4c45240cf88a603442bf80cf242e38bc4a340cf819e1d9490789330afe4a9c49d4453a95a0346474801500ee01c446280cf0eca483c06884b1120623bc7c488f681a301dc46288e9019e476400a807111a9033e03a80770d0e0344067845291cf086c71b48c5918a005447348e9918a005403b807111d2485c25888fa921b37a449a48e9918a005403b807111d22464258890c923300544468b87259123a600a918911cf223447d48c5918a0d6e1ad80cc91bf19c467c48c5918a01c403b801511ab12c448448cda4364b22462c88d0eaa005480d88ee915f04d42b4489787320a62448c399015a1b5c150488d80ee01c425843a58436094a066c37100ee01cc038802700362244066854f027214146fa922f0c520e944528941024a379c70a85771c390e9603980710036009c2a781390a0a15fc98e8896819b0e94066901d123103361d280cd112222343ba807300e2141408e88af112f407444b48af80ea009c18982f71a590e96448888d06e224941d287758b52019a1d2c1ef00ea01cc038900911990336448888d06e207bc0398071019a24943ba900911a90336448888d00e601c445780cd074a1dd62d48774819b033405f8073111a075c2d480751ac6525c2b19307086e35e43b885932a2e24d2457c07300e2009c00d81391252375c282489186e222bc4a08371112222bc492896f023a3fea457c89124221d443b8859f0b262462448c88d019a02fc03980711122075c2d481350a092246446837103de0344066807500e601c41d28e6b0b5224bc0e38e47112225042bb8ed5068a48443c98614912301cc03883a50afe346c908488d86e2223420688c51122236403980710b6e0e92448c891118a0dc49648f4b023a00540398071074a15fc82988af1d9e38bc48648d9826a0e5c2b38745063d235603a8073119b37041a2488d86e22234462c07300ea0d141cd81c107a207ba446cf4b00e601c41d2926300e601c447348758b5e019a0f7c1ef11be21d446c88cd019e02fc03a8071111a09540fc82f5042e491446a4875919a01dc03a80731cfe4c120f7c87511b2539c462887511b2223403a8077119a01c412a82e9095a07bca7b488d919a2232468cf051dea19cc788487591a25494466807500e2256c348825304aa23540fc82cd05d223a443a495b919a234403b80751f1923a613d825911592346466807500e62344471c39b06892346466952500ea01c412a87190dd64bc447448cda1de256c474905111be485c46c857f11a223343ae9101125e399c3b688e2a20318641a98066919b414446f895b11d2231490b88d9119a24bc88085ad11c6019c34888d50d9a10dc30848cda0a2237c4ad88e9242e2364468857f118a01dc0388e67095a238c34888cd11a944064ad88e9118a440430c876b0b69445e21b8e04a0a3256c47488c520a24406471875f06c24bcc0335051a0a223644ad88e90eca44049ab88d0a20301dc03a869b241a2352466c40d086e416c466495b92b6399c471875311a2164c733877111c5256e90d88e312b62342733c8c500e216bc73350ef80e2399a874c5931c5d438e3a2909d21b709b41c150d980c24fa2736c6cb1cda39da1bdc74706f6549a644c387075e4e9464450cf95da1a745d7487990f235ec9218fee9a831aec36082c52a4d21e66a088791ad109f6369827ca18f10cc9a950c182324f2285ec035004e3d7c76f91aaa177135c4314fd594e61a745244a21811e4a0a508d3b9144228422cacfd50b2936e61398db888d70fe425180c508d542e62e7850f080d0f260638d0f079102ce26a80b2a16316a42b450ada032159a855c41709c542960378509218d206e0d0911706d2206c3f18166a13f1d1c84ec54b0a9200e2846c4ff0e1a14da841c0fb07be0bd2839c633036218aa828c75529b5412616085111a5d3a665a48e43975e2dfc2c08b589c7f38fc0cb819f1c8538fe74c8e3ea08f0e2c134912e8237152c08d422981de123411450318122480a3eac0870fa9409e04390ac944328842f88a04974f4c945d350058bc6178456c4fff870e0df27eac59b0b2e26b27e6c05708993e367e18dfd1e613e2e32384cf0d853dde2668f769f13164c9534f8789fe420a7c1cbc5178e1a3c5df4f7b93aa275c34789d29eef17fc2ec4f6981120a948644f61a73e16345764a678a0244ec60c4351a39a0ed41a88a669ebf0d4c4b74f518e8a15142a3944906693cee9cf8ad70b462dba79bc73f0e861a1278ec51123e13c5613386492a01001e26480069e1310349604f078e7a1e5a77dc3c50e053bceaa9874110d93bbe11682529ddb1bdc8e94ed988663812762c75514293a5e25a8e858dee0a3a444c01d2a591fce0e3888920e108163d087f30409222644486229cfb14442684e6f85d2113a14bc08d052d39a6413876e9ccf01dc25888c49ccb004c7dd4e638412085401c4e61a5b251fa728c2f927bd37fe6ff8d231ca1395e3a1830727c9394e15982af1e3539361d08fc89c7b1d0c39f868506721e62719c5410be215e2716d48d174134f63208d3c9c33071ca6748bd81da22f243cc48110f1))) (q (ReplayFast.packedGroup 6 0x5840f943518b3e2bd20b0c6c51e81057e0af816121510c7600a876523a629b43cd82cb1bc107ce0f9835108be12c418e8ab9155a2ad455b868f0c6e0e5453c83610caa24fc4d243618f02117c558853f06c10e5600a868f156205740478f430bbe491497b927103f21b641cd94d727c23f2400f8035021626941ca89e2863b0d443af85d1063a1ddc53d431d8ba22b0c0f9835108be2b14563868f157e12c40ae8933134e0c749f0872f0db212e476445d183e60d4422f85d1082e24642e8841712820d422e8c93506a112e61cd836c896307cc1a8845f121a28ea22fc75f0e92554432085d1036e3ac43a3435183e60d4437b86410eca1e5c3cc81bd0ba2535c75880350e8e429c3be86ba86cf177c776435180260d4455d8aad156e1d5422f435180262494009836706a2105c4944351882e4a8c56f8afb0a7e12c42a941f383e61d0425c88fb06a21bdc69e876086a307cc25c88fb0e8214ec1a88ab715722ab451d86e714f224fc8ec893b13491b9e55a8ab9156e1a3c1b087810d761b649f0839913490d4625c81f311f61cdc29d83510dce2afc5638ac3158a24cc4d3831d14f6256c3569022863b1a3c95193f509aa0c72373c4b912de1b9c4b784b9128e2b82373c417128e1b9a4b7c9350971256e83690630066502a486ca43121a28f225cc4b90ef32a44ab08b251a7912e600984b900261de449248fb8e7a101c85c91808ef307cc009853b11f6105c49492a30aa62bec258c58515a50d8655a8ab70c6e2ae492281f906c2278c17c87310eba2aba1b0c361064a1de408e84b0921b105c4868a46926b24d456e491995c21b9e9518ade83e7486c0f946559a8e278c1008654863b4f849fc85c483e707cc592831d15762ae45568ab50d36117c3aa8a91156d117e22f876c863b07cc5928a9103e62464009892500260c7457c8af31612488218ec53f096a23ec20b885d25462ba408085c50afe51b20f9c1f30f221b9c499835115622ae455689a5156e14fc18e8a7923b224ee2bf8ab5155a155408e924503f208041b189e3071e0c9218ecab50d1e4f8492286d903f2080436186bf063a278a1a8c791126624643c8893b128e2b1c4d3895b14f6005456288ed0ebe491410089e5071e0d424adc791158a1a3c16a93f52546136c14093e103f2080436c89e50d861afc18ec3610e861e0418e4947882e2506987810092772b0c49ac53f280a47644f6857f1fa524ce3a4892f8d964092486d2a314891b9e0f98791002612e43c884450dce24623c8c6410dee1b0a373c01311f6249420b8f5d0f223acc37383691f8e1e5436189098c6a194a373c4171492367451f44b995760d3455b436780262bd41a68af083e707cc1b387490ebe41b47cb86ff0d5a4094137436783e612dc1b38abb155a2ad455b87552692117e2c28aae86cf07cc1b384b71232117c25bc76523b5117e222801311f624948108785082e3f1c7ed87911e7212dc25c82b31252242448686ad1fce10947ec867308be4ca43734929a4422be2484d2a30cb226bc100839713dd23ee47d8ac286cf1b2c742801312122ac455d8a3b155a2ad455b853f07321d5431b8783188e0d9c65b491995ba2afc5708adf28ba4a8a484c6cb1d0a0e64009844512121b2c7428919124b2b241a68ac492331b2c20b890d997e1e0a484c01315e60e643c18733199632fc3cc84d52ab9240e20b92a291f7004c57a8af106e71d541b941f3858607cc3be86cb0ece549a3c8cfe51fb61704759437395a22bd42c2876c83e70b0c222837304de07d40f987950dee1e443a4890286e7099c47d874906e523ee22288fb0e6a1aec3ca86f71207004c6658c4719b232fc2e08add28ba2afa47dc26706e70dcc3c148f7871639b2477c44323c2159a474cac928c62bd246cc015213a393c01c48cd8d5a1e72462c38d1d19223699089ac91071d1c0dfc015037d1dd6300862a8cf718043cb45af802a51d2257c01504165124323909e87c319ec35d43db8dee2a4481e828e874b191c85342658142411a12dcf611e7502fe3628fb080ef28fc2c28a3c80eb1b2c3c14073802a48ac7258265213901c6a788192805710ac2b14029808e09dc0ee809721da096a013c015026252ba00dd0790285005690d84af003601dc0158015089a009c01488c50271005600a801b00ee009c014813906ba01d403883a4805300541c985af05ca02fc00d807327560f6c0398029095e00541c985af032613ac1f043db9e9601ce03b8883002a074c2da888c8053006c3a785af002a0b94014874b044601d4038807307b6094a039c01500ea01cc96644afa76a220a03bc88300ee01c4466877511b212ba3bac8cd1106005403b807106ba12be3ba84ae919b00541ab8883086e16bc00a82e500ea01c400d8029119a005409a831491074f1444192c8883b0fcc20e48d587e6097a466c22304a516be03a80710b5e0952462c0150d92351a452c39b020d220e2d38b6090eb1b3c1d445af86ae0052229c39321a10d6e09a83350e8a15920f7c14b028a2f2a068c1f91c6d033e1c6925e819b42bc3d9857480cf16f42684015819a005403380d10afe2432066c0d1019e005600a80d1019a114c066835b03de24940928353114907be00a80d1019a07bc49280d120fe2502258c57f0aa9114e1a98774802b019c00a88fb01a2486c00a8909019f) (q (ReplayFast.packedGroup 6 0xf14315857f156e2b142f7839907362b0c53680130c5e070418e83d2920f445412845ef80ee1d343c187670f2e1b6436585ef11930094464890727c221da2f7c0770e9a1e0c65981330ece1e5c1e2862b0ac2157466e8743135e2adc28885ee99bb1aa43a34cb380ee2b0c1e2839b158a4e6c315857f156e29b4009862f03820f4c03a831c87a71dcc57f431d87a60c7203ac74d00e906d60da93ae958f15942b3862903260634275805d2a0a424a1e9c77307a626ca562caf5203a2b42561c0770de704d47af436386c62b1a1a8c3af27224e3203bc07706a20ebc6b08387104d16ce6b0837385de2ab21a8c5b30afe47641a88ac306e62b249278ac50d8a50d22d9d21b00ee0dcc1a88ac315924744a1b8ac486a30d442d986f2802b00548714c89802a42b2622c0152061288600a8a20986b005484f4b87802a42725b0c01519112cb600a8da495d300547a84ae1802a398a56ec0151b4d2b2e00a8e56958f00545654ac1802a367a55fc01519652af600a8d0c957300548a3432b802a0caa433c01510cd10a600a84288d03005434049b7802a26da55bc0151bc1190e00a8642926f005449b46ef802a1bba55ac0151b652ace00a8e26827b005409e4ab1802a5322557c01518892ab600a9148950b00547664a7b802a4f021dbc015076d291e00a8f6a907b005441e4a45802a37da521c015290528f600a93b0947700546fd49ef802a53a2108c015042127b600a94be93c70054a5349af802a526a4d6c01523bd26ae00a9448934f00549ce49a5802a3dd24cac0151d71261e00a8f3492ff00547bf496f802a30d24adc0151bb1203600a880c928f005476f48e1802a3c8206cc01501b100e600a80389177005480c46f386a20dcc03b88bb1bda1ce4a3286f2917723841a8926d06e601dc4a388bb15ad251e29e92e111762aea476c6d128691bce3b383bf25ca033c379879891c316841a8d21b06a122ee94491d1286e2b4a32ac38d1d510d4603b83730caa0e34a4c88bb128e23841a888ed13e62b8c092853f12b522ee00a838d1ef21ce4399873528ca518445d89210ec603641bc906892b723a42ab4947802a18044bf8df091db167c9ec91d113dd23863b2946111c11956494837386e601dc1c688ed1d4d0dce32a921b06e525061c5826926d123b61df93690d5a41b22e8d2070691117e0df8d2e86e7117c936835106e623b456b43738a7a117c2e880770d920d44936928915fe2a1c1b9838d0aa6103491e893f936608049b545d18ba20d42476d2a715a907ce57f8abb11d207cc576445f80ee0e3422f8ded0e721ccc77c939311c316dc25cc0152909117e1a884b915ae2b54557869b082e238422f89e691c32b5c56a869b00ee0b749108ad289730d4469084b88e4f3c644d944b98a7a4b846f48aba85bb0bf43a7876514da26ec5484077a43601dc25c82dd124a1c9a3bac9a92642279a393c6cf0dd61324470891f03ea1cec161892089730b7403b84b90e4e2b04564929315791c9e4768601128d0d9e1b38af4897312e449f926d1282154c39387710ee924fe57a893f06cd12e625c8076928f00543b38df0928323a420b8ab325262aba494c74f072e3aa23b0c7670cf50b7690d82dc863b26844ef8201248a0c7454145959cf63f747f08fd71dc252e216ec07705ba16545648761239a180449449338dae41323b0cac90ec224a69368ad7111b416c206905e8ec3180454387670f360e6c95e8d348b2b16543b0875715a91d862ca8ac70ec2443c57547618ec247743b848278ece209a2cac59524da24a22cac077111a1652494d2a70b290b762ca807705ba2b1c564869b125249b43b94929958e223456442dd8b2a0b742e8c5d115fe2c2495989868ba317443bacabb15da509456b42dd8b2a1dd455c8aff05ba2b523bac0770b2a223403b8abb0eea15fc9718ad6911b3b9c3ba45a195ce2bd49498ad08b2b0d4456144b98c024a1a0f9c5291fb901de90d81f300ee1b3c25c8a3d158624a44d3914f248e279225cc929126607cc03b86cf248e12e456e8ae313d226ac9918ada897307cc03b86cf248e12e44948933111a16842ca914f127f49ec573488d927e1b3c923888d13e6453c4d9488d8a7e040420691d1128250f444649418d9e491c4f791d51b3524fe3678af524fa50d4578493b873202b48bc8191096a4dd249ac15d04b24392499c07703e6005487a86cf0dd61c7c49986070c0a451a499c6eb1e2524a60f98077124b1b3c1748fb08973290429f8a4100ee07cc37584b892331b24ab94077a43601da486c201173d22e63648e84904f00541da8d9087b71b241ed479f94861a6c52347618b0a2b52373c76719b901de03b8655958e2b0c564869b0ede1d5c55e44b18dae02b414f445fa38e4a942a892a686a32bd41a883679bd22b4203bc1f306ce01dc5708ae30d36117c954882688bf2cb43b643a5950a1a6c54340778a7e07cc1b380770d921d9c22f84b115f6190474286f70d7a12d412c85c50bbe1e7c1cd83a506d512c629f84b10971174693692a68973337c3b386c90f2e177c2e284b51a9213b2258c6f725122b4a22fc6c900ee14fc92783a511721d7456b43a585f20dce92389f280ef291c5248077254d0d9e56e837315e21b2474284b50a7e0d9c2e2437395ea3d3c1b94395858607d447d951c86c345541d2876283e7) (ReplayFast.packedGroup 6 0x486c03b43618dd61b141b0892087c31bac362892122261cfc39d83e106fd01de059898100ed1bd63a690228bdf435452445b38e9a19521cac6f51d9101de1ca8ac304b601dc05985b31b2a1d9c2f78a870fe62bb22f7d01d0ee916ce5408ae70ece1fca1cacac300ee02cc3a68655158a02cc03b874d12f61d9c2d987990dea0e522d9c3c5072b0e542bf84b91b9a242a1cac5b3072a1dd456b4395872a453c6f489f2872b37a44d94361872a0d822d9ca491bd228fa2aec40d023a4e021d2caff203a2b521b1c79d035e338a0fbc0e9100102ce05980770e9a37b403b81f701660d8c2ae921307261d343c183a50c6616cc099894f2a5205b43b383508b6715a40c9805d129d15763a6855d1bda0e922aec3af03a6073c0e5855d02f64b9c8168d370e7e31143cc455d8aca1cf41a8436383ee02cc1d78d6106c602cc03b874d1bda07dc05983af1ac20e4c03b874d0f061de441085ef2426064ca94812d026615842ae816d037e213439f8fff0b721ab4a2f85b2909b0ebc6b0938d0f321d1c37b86ab084a290a410c3af1ac20e4c3a687830bde484c07a894f23823ea4099816d0ace2ab439e86fd0f311de605981f70ef21e4e17292128ef307dc2f7c1d30b71165675085650a8e01c212fc3f704bd02ce0fb90870165157e2e08a6685bb0a9478d40b383ee0e4c03b874d0f061b24059407180e20642059c07703ee0b7441087930a9e16e412d85ef0e7a1d142a1854511f6157c0598779002611bc8018ff51fc63ff46f184d507e6038c5da40b380ee096c2dc8133025a1d340c08183015e030406281431376183c77685950026400c74a8ff51ffa3af405990068bdf0b7403b934d111217ba3c9c3930b72112675085650ad2151c2a284490f26017403848219a2207da2f7c1f709630e4c41342dd83ee01dc3b382dc863b424ca9442dd87261d343c181d305ba04b409984b1109a448c3039039037e0e4c3c181d30e8e3ac41da831c8963180433d86ab0b990c76a94894f21c10b7681c83930e9a1e0c71c831d0c0a180416e431d8f2e1bf455b42dd8c0e17ba0fbc1f705ba0c741c68303077e5194a2c942a874b4d0c7e7431d863a0b721b3c5e10c490cd62f0916c85bb01dc41082dd15e62bfc4d8887715d6169499086f313e10b760fb8821066a2a0454383a51342557c4ef924f15060b7453f85a50ee50cd60fb8821066a096c1b392a715da505c4d9435b8b7215a219ac0770e9a37b403b838d066a15fc258835b112624fc34d955f0b2626a2449c9f30b26279a1adc13506b615a42b28063239d12c657a859315a10cd61c6833506ce4a9c49f43d3826a4ae219ac367066a39841e9433580ee0d9c17e82dd066a07e495384b090ef477480d8ad4904307dc1c6807500ed16ae903933c83ef486c0fb431d8b5601da0fbc07703ee0c74012890b11f24e842778893073232ca3c9d0d90891168626488b8863b0c740fb80770f26004c15a861b0b420e94730825b0e9a191441092cf25a604b401c842b2699208643b869b104224144808aeb038e4c841e886270c460e7c1ce84fd24ad21de57f90cf28622aea410c69b27962baa3c9c1f704b60c743c981f700ee208408e877319c920867508773150e2b5c57693ed15c51e7e48992fb11211e4e0fb85b88963491457d4441873212c2203c253049e0ca607c8080863b01dc0fb813515d24b4a15ac79f149107de03b874d158a2b0c18e860503ee04743c982b5002639843b28ac104661a2472089ba856b1e4c15a8ec90dfe2b0c03b831d03ee1e4c15a86010c0e04b484981430c0a26b419483451f2a39d48108877104228d2194c0770f261d9c0968133080e0ca411688bb0881101e3038077023a1e4c3b3812d02860d3c17b8407097121de4ad8ed7079a3dc4781814b1a9d1e4e012890b26ae23c215ac31d0f2a1e4c0fb8077056a004c1198ac10d090ad618e8605078a256c03b81f7025a04cc15a884d8aba18ca15ac6070c0a0f1406c80db12b618044d687950f26424c03b81430e9a5474752844106720c9c79b89af1dae3cc473a8fc3084a0fc40cc82b51bfa42947d2444180ee1d3444144078afe0c4c1e9c77313e507de18e807715862b1420381f707a6009466e43d3880e3b241e986f700250f4e203831d15862b1403b81f708820f4a30dc7411099110676487670c0e01dc3a680c3045e0afc22087410e8a006c1a744418ece01dc2b28567119218a4a498305120d0f4e3b3807703ee181c30086050e9a17bc4ad80d90f020f4c3a087450a8e15145a2801b013e0d3c116803887a71d342b3952711921d0c18283070c361b042208a3a83ef181c3008605073255b41e9939b158e1cf43cc82c9058a07da203c31d0c0e1804302807715862b143c9879519be0f142f7878100ee1d34203801304661a1c71e89ba880f01dc1e283d3080e00bc048801d011a21dc11193a6880f0f144ad8ed7080e387c464833b1a1b051473a41f78e9a0e64ab68ac70e821d142a294f5031a06443148293014e07dc4f64cdf863a1e543c986070c02181403b8ac3158a1d3419683c5064e26ec343801307a617bc3c088c9080e337648588931967557c43b44078e82256c06c8b450146101c35d48c98e9a159c3a3840d121117be3a6878327362b1c4ad94f503190f4e1cc939b13590c766fc85ef07321d9c3cb86d91192)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec30d8d392676159a179c30d0df6050405980250d8e38dc7029509268207e421b82f30b4e1a6456a85930851169e57c85a7202d09f6369827d2a8204b450548358a8e26aa37dc0b30df638dc10d8835140243a44fd48358b3e02cc71b821b251e1bee059830d0df61a5471b81f9106a23e42144835816638dc10e81f90d8e4d0431d92791c0a1bec3a580250ed208cc9c1828f241a202c1fc8835135e54345588d251b9630d4957893f022a0d5c1228b252aee079c1cd8259151626e46778e2f03820f445474a8b824a167c71a870f1c2126e63b589b9201a2a2a37dd3d902821bea55ac2e508a50c861908781235528b64d58ab3156a0ff41818d40935708741068038906b00949259341043a00e23b8c3b106891bb60128663106a18f431f812e8c230d149de9207216603048e044298ee238bc51642358c721da4012935f088610bc11a42f38c72110c52d414181661b3421486110e460bcc38d8025107a38dc37686ef048a08e40a08345027a26aa505d5090e96009432f87410e76282a573cd210ee110a605986cd004a18449a0883d003e10a421b88bb025a159a214c4290ed607c45734aad8b2e2c3a214c61101661b34012876b085246cc9e8840d03f2086c69c853b03e2154c5564a2d8e521d541888a2c957b345c38d4aad9c5e405c500493f894608f4906461181661dac0b54321a68200941a982fb0436184433083210c7a04bc86e47d79a96386c0a88ed2846b4de411a8a5a8b172ccc9ec8a088167162c0b080b28b5f1d9c3eb458b8b5e162c059893f224a009455e493f927e2bac556876b15e21a645624af195e22dc42c78e2e95d7162c2d780b3127e00945759125157b21bc3628abc95d71a4434f8ae995fa43a456945af927e16bc6bc8771159f164c2cf8b3091f3167c2c98b328b5f1a4449f8d790b5e406c59945af9af24afa2c5c0b302c22b3c47c85af159e24fc5d18ae90b162dc2574cacf127e38bc5dc4acf927e1a445678bad0b4a2b9e6bc8770959f1a4449f9385159d2b4621389ec959f38bc2c98b6a958f0e1c1d5945295870bc48904ac1803e02ba556caf70d322ee2552cba717092a56859834482df072c1c9816f152725b405795289507134401b826e9503072c1f441f583ea1afa1a5c137069529fea7693950965299e06093da846f1da41a38349046e050485f4a5b8e9a22ec5584a59878a0362525c7810e3904de17d832f0286042418f412f826e04ba521c615036e176a51ac7411582159250ed5430ac9282e596856693bf018c9df49c38b4e2b624d8c593167126b64ad8632935706f4317493f8166222e3b48233111524162a1893e8ea7109c01c40b381661a4434d8753203a2de2400c347069606e4320801a8ea71d4c059869b0d3e0094482901d10022b52482c2330ed21d4c059869b0d3e009480e8ad5138615fc2cf8b35120a26ac36c869b13622e044ef92b11359277e34d8b8114b61e2a4e1c69b0ee226c68ee947293573bec25c475381661a4434d875316f24a4c5d4493da39a145c74849398e8a26bc483c4391ad91d4e3a980b30d3624f4717490584661da401292b70d0a1d0456085650942159a3a9c0b30d36009448284b10ea52416059869b127a24146f48a94920b241c059869b127a241449c493d8b4a164c5b64939943a4a4c505490581661a6c4828de916d92416059869b038e37a449e89392642188c31383d507a206a427e92588f5f2414129475397624a4c5c046fba03a2cd2097c12f00710e260ea835705de0fb215ac3ab0f5d02ce05983890d2a40745b840b387121a8415a8025120e1bec77d80b30ea612e42bf85a91bd22cc23a9d2bf0eae4f6450346fb8d420ad43b580250ea641ac2bf88011c5e1bea400c39303a60d5c1f483b3076226ac1f747538ea64074549475384661da44d88753138626b41cd8801079d270e4838e2f0b26281c52c83a105f20f440a98312936340745bb49ab85de26ac06c49ad860655bca9049ab88ce448c47092b6935317fc89142b5856a23e24a3c303071a55c208dc1730235241e3b4839705f6009485e8353046617ca480c6411561209e1cd80ce856b0ad41c4d01d16e50ad641383970d2a1a840128f5f217a46ac08e8947026a0ad45a78ffb16e10ad61a982fb0ed208cc1c49447068e0d2c15a83b30285209e48385a50726009441389009343129c2b3497b825a00e249fc74d267240fa483c9070b4a24fc4bd9293140d25ee4bd9293038e508458883d5059a0b5444889c292f707e494990d514b124067178900856b1dac15a86fb1c322a0249fc93f07561a5449d89a0927f0e3434a893f270a2ee41df936d019e25ea49fc93f04660c0c4d49070927f559c1198303127e26a61cd9521240e55da4d0c303019e54844bdcb8f02ba43e45b8493f954a4ba4549493b87560d5c82a45af8eaa39521c4d0430432203c1c4874f060600943b48233069636b42d7864327c5241e9498a92920b1c04a2382330ed201f403f89af068e0d2c1e2919c8e03119c38092b692034a4c5bb48fb9356392247cd01d16d123c616a90f2919307545a34893824a27ca444c4cf0d7521de56685e30be22b3a426c399015a063a410cae90ac9112622480ad0b292006385878a8ef3423c5254775823a24ea37dc07715ee2e34580450d8df21bec06c428f8df247d4286828e80ef) (ReplayFast.packedGroup 6 0x2a560ba8549099e176a0a0cb090281263e31b867491fb191c59941f7808207da47dc0c3018a1c12354c1bf0d6a1aa40648b388887191c22148af857e0bd2373c4cf08151046373841116a520865378bbb15462efca548bb6882b1b248c88aef0d751046208841516451b9e209841516151a568058b4486970d2c7c146918d9213d2308c7411d3622ea1aec2fd13c623f41ae45559bd638043748f4c88871b146e486ba804f1b9c01343ada65a15521c7c68f13a90d763a18b1113c50d2e34886950d362ee218cd0f717290c562218702842709bc0074027862a0e3c1ae8319119204bc3a78e490416084c095847308a6074c81c802707560ecc1d8824701b2118c31784ad228217fc8118fa929ae551218cc315132e39241ae812b06320eac1d6898f10410c6609a812b20fa392410c821304160d741a58a95004a02cc47d831920c618440f885b509271834457431986ba0d2c09583190426082c24980d3045e4ef2249c26f09252a561ae907d026a0f0a308cf8b0a5e236224bca9507d9124e249873b001e125c3088239097d2ce63238acd20821c12599c8fd1623131c8c84ab19af21db2249c49321660d2249bc4a704a923fe9dd85d6915f12647dc482196660fb23eec41716b10eb60b683ac89df353c76b814b1ce90eb61d68d82888713bc3ee868f25aa110a3eec7dd173617845be44ef89de1a3c55244ef8fba2eb224cd48d11fe38b42f08b82892f1b24007414182822d42249c34704720fb2216ce3b104235fa1fecdff02a237ba108c2111562127424884971ab50d7e470871e85ff47c4693421195620844249848b1af508466af84991fbd07ce01a844a825f07cc1ae812f071e2c4419241f386ba04bc1c78131212e2d1c040412fa0fa04bc1ae910b0b6d04be1af81f305fe0d74097842d2b6e0842097c38f03e60bfc1ae812f20d6096c72480631672112c018803507fa24dc732412f89de04d409742ff83e639cc17f844483e70e3c0fd81f310ef1b2492341f3a0d622bc6908b39156221dc0f94ab195622d3c246848f1afd2d3e6bb849520052d1657f8abb0a522bb259cc38f0e9e3aa259acd231a152cce0bd8d8296634bbc1d5920706892c8627c84bd89ae12f2580c25b1f75168e5808d2a84b7096c9cf85a29623091cad483ee8ff718343fd4b0f9e5a053c72c4b078d964a2a06ecd431a3e03746e74b05960a19b43388fa6960b3c9c3358f3296033c9c2418f2a801f003c35e47fb8ff63ee2577c2c504dd2b3635e86bf012606fa558cfe31fba126c6ae48799dea36fc13b8f1a90ef02cc1ae8fba8ff721dc566900515dd162e2c588788fbf2dd45c985f1177d04be215812e8b47168c2c88b6e8fb7076c3fd95928e071c0c3ed434b871e0bec3b487df076608cc1a548038a4a2ca23edcb6d176217c43ed4703a826200c3ed43dd94da18cc83983dd0e050ede3b28a6d157e0edc31949fba24a12a483990908c8736c43218ab090633a844188e8e8f5f08cc3d7459b881a138a2c7c0b3211d16162c2859b0b1e27ea57ccb05160d2bde55c871e825f04bc18f4af58bc2366a47ac1f9023a23d2579c43124792abe099812d155d2bc60a88e2a95d710f4aa0412f8e8a04ba039d18500e52ba6077908c95cf1d6c7194021805e008253dc47514f528b60768a2c945303b45144ad5857a420a2d3c63d0b4d2a3e2a29456951701a471845bf807a16fa236c0e108d924de3a78936822f015c08b4a4d85563e1a425c1a310950cae048832a936f0b345264021804226da21ac0eb086902c60ce80b0902b03ac40a40b5834602d253dc49b292123e647c953a946303ccaa64a2d89f63b2a514c19d2a8d1bee9d28a7a8423084437d4a0b98861136030844c9403256c0c64831886216e2410c1471d290f2606483c885ff13bc410412f85fe04bc41889e2930f15fc31981f0878707c42da8fba87830f0c1e0898693fb4ea425649f581661dca4f8c0b30edd085e10b82e504ad27960e994fd021654a24dcc747296643020b7c0c102dd1a465de869117851c0e0ea870301b124762c9859f166920ae415891d13f920ae2cb9308803300644158420923b165c97c48ab823a42c238cc43109e90ee696a8aa4820f03041dc81cb1156041c0db87190f391f763ee85e3253d1a3634686911229208609a882090d715a47d485948c07180c55c46ed8df6086410586ec8df70e5c8de83250262278a191c02706451bb61cb802713c60c7a350c50b12391a66233860e84fb10f413e458593ca16144f3458b90d633b49208d5688874c6c5ca421d8e96461a0a0c411164102ce01280b30e9605043b3821d0c761b1c7029509088626bc3a39341117508760a0876701661d2c012863b0d8e559c71b8e0524f24d0410d821d0d4200d41838747186a04542ac83bf20c622b40f386fd09a210cc2c586988d431b1c31d874b14591a663b58ae68b171d5c3aa858a8b4f10b49a9405b80b6017c0c943c59aea18aa1cac0d300350cb631c920d07f24de2190c257065a0942179c3c50729050605986fb222e0bcc37d814101660c8434c861b2a1e10bc82e857f0b4e1a8471789f48b4f38bc518432186a6086c67085a70642158477946998d321a549d6469993e21a6451445a784361bb2179c6fb0166445c17986a10d2a1bec05985a7085e543c57445a785e61a8434a8ae90166)) (q (ReplayFast.packedGroup 6 0x1da400f807d087217cc1298745266d238e183810911c52e0600f8a1d0e8a17ca5b9ca2f0d1e28aa401c4450b62200a57fc3031ae1248e50f859913fd247e595841716b5200e474926d1fba1a5634a8baf10062bfa15dc2091e2906de6ed891f0576217c53381b71889086610c8bc486c31d9c491836096db150c47f4aaf94d63f2450f45af934627344e789c513b24b5c1cd83a1133e43e4181838d26fd0e261da893d0b5e0e2455780d891c708cc982436f84b24084471836e968f3a8474785b908722be621384a71dde00e2556caad15f1017e02f822296034ce45804b39898607d218fc31f2609233e18188ce8c870c0c3214a0b8a1a3ada10ac21507220a8405391fd11762a1408b8567094a04b414b8038932b029c038466f84661da41f68d8529624922215c03d2221102e505842b098e0a24279429785ca0e6436581bf160e19bc14c840b0306132c749899507d90856048829680cb029c10a807d087204cc0324ad180660c1411685f2950b2b445424a2181f62882588c1cd03a21b240c384f10126130c59c4805844607ac40240a38d9213c435d919101463112580c1eb04452bde87d8e1291b3529446c4acf8d9256b2054c1330151279636483932126063c8338da1168d269e36490932b5a20320dac18d036a269ca7a843125a5269e0c694f50acd203e08494008df70b2c75b46bfa0a636247e4401582ea392c4b6801487832b3c522431d8a862792055c80f063a424a052c6c9071609a442d80ab014a282c04689a70df64b741e083d309861afa567c26d0df5137e2d484de959710e42b44a598b5e1d9c1e987971d92181452c455d8ee6471c2ae92a4921f35c4840890e95834edc3b9476384b252da221c4430ec52afe100827a955f1bfc7484a9386ae08cc6c294b12209164e059908f0b261dca262c765098904de0dc81369417191c588402b8a8a00aa0afc08702bd08de183823688930e6422447b1804e40fa350c2b70d4117b623d87b0846b03b42f640bb817608d24a3c767128d23668c288d893f70c1456548dd832e237208bc427022d279681c89a916d90b06160904909a1270e3a694a091031b2c1348d2f1102143400744df89be27ea4e0c38d26d124a643b8662923b44143164919860655bc1bf48e784a20ccc12b41e5a32a079436c951e919f08b467845938b26270a43bc741155e159a410c0d9101e448c2ff882080e3007c09980709043535c18ecac10639203e0e98393152520060d683448f2352c48828344863b074c4f2831c8e5706ec68e46f383963a4a378c3b50ece2afa376c26d14791a6637588ac8b933e5ca8e94df07d9169625a86d91cf1155e4568e7904de035c8f844c58c82246432084c50e8d0eb61d68ff687931bc41e444c59dda42e43c844af8dee22b2221c6470dd62e048aa43dd92c64f221e9c6ff0dfa03621e4c76523a61e6434181bd0d310d4e58e835316150ede1ee83b6875b16942c989c086a7160458943259696105c58e431f821217ca013c0270ed20bec1a982330e9e2002180c68f27c1086e5c384c50bb60604278402790ee009a10cd4d51605082e36786eb1f962bda098c6cf1e8104ae2dc8b00804f486c1a9813102560f4c821821b123a0bf42e492b9023a07e41cb8027159e24a45d3820b1eb6527447c82d504f609641be924507362efc5c992d716e9082e1d68b5716a649145ac41fb817a0202095c39706a6247401386f3043204c440781fb1ebe46ac08e812b03f2082c1e486ed0602486c22181f10b6a4d14267860d09320eb47f98b5716a62d2c59b8b5b113a19ac7cf430183f2047490d882082630e5c3a78ea911ce1bcc1cb8353123a0bec3b38f5f23560474098812b03f25014257830084331bcc1cb8353123a009c3a78ea9043207ec7af91ab023a07e41b8882084330e5c3a78ea90de60d4c48e8b730f061b2c3638219026204ac17d87671a5a46ac505822d047a2c248bd84ad17710c0618088cf17621cac44e43018aae2ec210cc397063e0c9410c830091d3104447448219042155c46792450fb90bfe10980d705fd24464888bbe988708b4117821291b72dd45a988db17491f763ee8b288e57233c58f868f0fb9155e32b872b0c6e155c5ab4bc38d821aec37f8f62977b161c5a94bb98b6e004c03b84451a4210447f14ba7974e2aa25d8cb5316ea161c5a98fc517252eb695d8b529753060c3194301a7360c025d3caa3154e2a244818a8c974710e474748b1916237cc68a81471c892476473891c8537010414d4ab99572464a5cdc0b307852e562538564923b24a448e4b8d8dde1af2373cb870dcd1db6690876c966706fc599803891132b3404881bf111200e25c0d0a709a21e7406a8ce28793031c1e48e9b0286540a48ec35322160bec1a9874f123a1da41198800959f343c54a86ec923b27d43b58acf123a23e43aa8e8696e31d5c3aa8b70895f46f41cb80270e9e2dcc9d084ae96f31b6c9f04b738c02426ca5286ed006e008c46c43618dd60d843cb4b6b8eca1bdc5b548cd919a0df25b6c92b01b12dae3208eb720421a125b4c91d29392d3e36483a8968f143435d42118b6e084259ac5650e7a344a1fec3fd166a33ca5a2cf670e352ce63778af68d5319240df86a901222b32584c4032082500a1aed185170e175a180c30100e20d749e480af0182424a577d03303e1) (q (ReplayFast.packedGroup 6 0x3b5c0368f6501ca3d5c044913d055a435c8648199032e39d49038eae85af0d5c43f83ab07620f2c19e902107d647f4120823d06da0b5c986835e85af004c6e98ed71eae0b5c7b88e751e1e0a94035819922590fae31985b706ae0cf4297801309dd0eee0e981f4860f00cc00f822285bf3c9c2838f2e85af13dc23887051f4a14247e1426183ea0d5c239424d868a094c6d6814283eb41f41ab85b904b60e4c3ff83b3075607d473286690ed208cc568824d04c247f41dd9305060e064c2f9939484c30d5c76982d71e5a352c13080e505ca537c1b98f5309ee0faa16bc199032e39c49038eaa84c30e4c1f7424d86ae3cb41d583b107960f7c7b782a70456435c409824d23fa56a4204424d9e5a3dbc1538d4b049a039c16b82711ec648eca7241f587660ec41c9835705e238846c680d904c2352c8fe95a91b5607d2130cf6f0e0e32ac1e580e703ea09c46ca86d110d20b7c22291b5253620447cc8dd11f561efc13041f5875607d23ffc3570cde4c2c732466f86ae08cc796876915a224ec33483cb1f2236143379539240e0b94a6f87ff1d56462c7a948898afe41ac0f846d5977e244496b421f974a2edc5df8b7526222eea107c20f043e430a332c3991ad518fe21b88770cbd083e36a863f041e199210fc741043e22ea42dc2b501550d7e1af862e907b114c2398d8d22de2a0441a82e1104120d63a586c723ad1dc62c085e1020115ee2f0857a8d33310c3b8821285ff1d2c7028e370c761b1c21d8433041a20f434c82ff0ed208cc6e5469982e24bba17fcc4305fe084c5c380d307622e041a243c78e961d9c37589210d321e5c73c83c7077e54742879568901b18ec00742218b120882080c53f02024fc42e246f187261bc22d3c6390b4e5432402c76904660cb4702480180563bcc41a95528ba30c0c2e8837e87d3088c88a933680e3088c91d8070877b0ef41f446e7947613c218fc769063d191e36286ef0e35184680f94f48c1f1d141828a1d150907d6540839307de0f9c0e783b103e90ef64008bb88777115c0c941bf86060ba436890471ae239dc13480a1077a06fc5c64265860635c44a08e77077606fc44082e704c906fe3238171037e2b84053885a8a5f1d345618ea8871f0e3c4eb446993421592205c57f06df188c5d98baf243a2eaa0fac6c501b21bbc94d81f486db1e041f74297927a183c8e641b587560ec41d9874d0d92259c14b83931d5212c437381b5086204b44d34297872602a4364874d0ed208cc3208dcb2aca424c3a283050a5e26bc406818d166627942058469052d00461c984b10e9a3aa40b7801107560ecc1b783b10736192c471849904360db4116833f0672184448388830e8e2a1409686350ace103425395a70cad184624c94f5117604cc21c896d0ad207042bf862317662dbc96b8b8a86db0db403282bb0c22201215dc3050575201654289370ace04b412a81bf007201fc26580d886db009c325836d1ac61ec43a8878d13b228cc5e3951117891ec6483874d0f62093a10dc3930e9a0b9417783df043653d4a6b810b120e4eaa1b7c76904661904ab2852f06dd185609990d90acd0dbe306849906dd14bea23893886df1a5412d85b92001086e17282ef07be47046c3401180220e4c5a74011950205bc10d874d07263aa4258864b11c6126430a84bf07da0704008806506de0d141168a850afe188c5d98baf1756382c297436f8286115c2a385670aca129c2bf82570c4607e45d792451755004610d874d07263aa425880270c960dbc9778171240e05ec27280110ace1594483880515f10dbe1b7836d2a06310a30ac39306e61854977920709ca540c354c90709960f0230ac37305ca12c424c821b0e9a0e4c754836f045a0db4272950307d2070426589390692241c4f687510afe188c5d98baf175614be36d82268997132c213940e86db05e40a184570a8e0db21b7c345297605e422b836da7d6159a10dc3930ed208cc49d8d85296205e40a180c103961bcca94896d05ca02ba0b7c74d07263aa4258854302de1b2496786a91202191410d8a8e82df05bc325836d07660ec4a21874d07263aa4258861b11c62db459a815d02e606fc1b785c90d96003c13388d90a5e22222e4cb3509620ecc5b68173037e0ec42e484cd1b1a03622e4c4b107662db40b9874d07263aa401385cd0a5e1b0c1f78b0102f62d1a1b7c3b30736150c3a682e507be0dcc26685cd0bbe14bc36185c906de1d443c68a7686db0ecc1cd944309621da411986412aca0bdc0138b6d1762057436c8aaf06da29dc7cf8a5c82df150c3a683931d5212c40b792cf15261aa20b7c6150de60b940b746158e9a0e4c75484b10c962a4c30d88e316da0d14a818b3502e618525dcd4b527792ec6119947717471d04a668b81a40e23fa549c2330ed2361454994bb240e175a051c6c908a62a0483283730986028c89149a988a62a044d483728d531b2435481b69387270c0e98393056a2d3c18e4a8187260ecc54046e7802616e412d843f15a2192439e81b70c1a12648034615845a00e446c84270dce144c30a4b3582662e8a471c0130b72096c34a9002863b114c2398d8d05c20ecc18e80aa8d53217c0b986a88e571d043a295628c37481c3958b6c887f00ac4f6843f026615a22f9c61b0ed22b441198b351702158c47185f300720fe473f4ba78466) (ReplayFast.packedGroup 6 0x4aa094c35701461d2c05581cf03aa04a483e816f0b6e41aa094d07d0b72096ca89907d06ae06d409441d58ece0ed43c891cc836b124c31d81b682df0d5c05189c302dd02ae05180ab047a38da055c0a320fa1d2c1ab80ab042e445c1c981b501660f0c0e989a91192461c540885a836b0d5c41e907d111212c42da9513036902ae051907d06ae02ac2db8d21096241ac0b594ab173606d61ab906b046641f424994430c761b1c62140ab814641f43a58357015602cc09594a3106a0e4c8c3831c8157028c05580a3036a1b3489083a8836b05bca51883520420e24119822f0d8e20320b7d07d06ae16e412d88012a2604a634a8fb2815708e471b40a386ae00440948b31156a26a45408d8d014602aa094c01106ae08bc55a81d308e62a046c682b50146208208dcbbd16e9012e2d4906a802341f41ab804b002207c42da811b272a043c084810b096205bc1a283b3025105be1ab82410de604a67dd80b311fe124a08dc3570de20d5c0ea907d002216d40f88e1b009601f4094811b05ca0bc41238f0b1f7602cc130821e82530d5c83e81f10b6a05bc6558769288e08cc3378ad1135e0ecc5d18c3482370d5c0ea907d002216d40f88e1b1956012c03f811b039e04a41d883b301b206d497f88370e42093c89a8515095106d683e81f106ae16d41d9816f00fe0ec406c8b811ce206d40598fba836b0d5c0f885b502de13342ea81450bbe0dba0b7c60d1f7228440928b3b16863e3c5a641299956073c1f6834503c6481c0d688ff0036346c249411b86ae075483e80110b6a07c4655804b00fa08b411e8fbb016604a419c833f067a124c08d8c35161200e41ff84a882530e4c0f883570b6a3c2c7b783cb1f220fb498582a9038204a46e8817d06de177c1ae849880230d5c37881d5009601f41ab8011288e08cc4d7831f03e900463a681d5009641f423a835703ea004417282f10482091c59881cf036a0d141d98373042a13342e685170a2605bc0598f311e1e3ebc7e1825f1f4908561eb8b4f043506d61238475240e42cc22b861b02124414a9480d52a1640a421890890afe12940da8499062a2ac20dacf2f1e1a3f047d188d51f3500463a683931d520d5c0ea804b00fe07d409682150e9a073c12784970766115ca6683b101b200442658ae0802308541ab81d5009641f43a681cf03ea125c3d887510b9227c41ab81b50022087a10ac35703aa012c0fa874d00fa08b445d821506720cfc0968882842b08f41168357097e0fb48599503072608540bd930b25de1a620fac74d00fa01c411681cf08d101c645d8b951911012e1ab86f103aa41f41ab804b0ed208cc3098ad105ca094c02f8223174e0ab2025d07d06ae01c4172804b03ea07c42da8d4b055a09341d983df08ae54bc76942ad83e216d46a58b310796386c15683df0fad0ab679683451f22481c755881d02a23d4c76994df035a45ca0fac35700962cc403881d50e9a073c0fa82ad07660dcc22b94cd05c23d9416b84cd0baa145c36142d787be41f41ab82d685c3012c1ab825282df0d5c0b7821e855b0d5c126c3451502115a0fac2ef05ca0d5c1c982ad07be072c126404b80e20bc4172907d06ae08e4025811d03ea07c42da8fbb1e1602cc46d8261871e08045b941f5809601c411681d506ae2a040998a850ac204b401c837308c612b2025c07105c20b9483e83570796012c0f885b51956386c3eb850507be072c903834302863e44755811521fe4bbca938f52809708b40ea835700964bbc1d583870ba21cf40b88567120e1d4a025c07106ae012c1ef8260809701c4172902104720bbc17881d520fa11d41ab8393055a072c1b981f509ee012a156c18d03261844469856680970e4c3a682cd0382012c1f141f596da05cc5a3404b8c1a07d40598f951a9e3efc7ab8f0f1c3e06a43818089055e012c6a1871683eb1264364840b10d501c61ab807104a9073e39e872a80e307d41d983b103aa41f41ab833d00e207c42da8f6f1a9639c428281cf02963b4a0e7c0e7195611d40bd8183039e3aac6e880d912ce021c0cf803d09ee347c15582a51f7a1ab47a9407183ea0cfc19c822d03aa1d340388133025a2a1458482ac85af0b5c05984ee85af183424c8ed4855b1584256407183ea0d5c0388261867a37d2038c1f507b20cfc1d586f50d9608b41ab8257120a01c20fac35704aa0d5c1f681d520fa11d411781f504c207c42da8f911ede352c73880e70552069428281cf02f63aac37980d90306021c27b95491ba10986130839106ae12fc1d4426186ae07d4272822d07d2095a0fac357240e0fb40d68143022a23fc306801f216608b41e5825704460e441768191051207d418a8f551f263ab487f8e1c83eb3e547ab8e1f21fe3aba0eac3570de20d5c13083b3055a08cc0ea81f505de020400f802302865334a8641f583ea0d5c22941d584c20d5c156876903ea075411983b305ae0dcc1af94cd0c5e145c8ab435f86ae0ab40ea887f046609841d982d707ae050c00f8dad080d0b5e1ab861283ab0ab4119826103ea0d5c0ea83df28f90ab613083b303ea41f41ab83bb055a0b5c17882ef0026020476b801f00a6050c6868e1e85af0ab416b835707de44848fe801328fa3cc412780c511f60a1c2388fc31eae465c6fe8860855b0b5c1d583b306ae09541788373002613dc79882531a9e)))) (q (q (ReplayFast.packedGroup 6 0x3a7a2fcc5af0be63caa005cf2b1e5e13f42d780db018a02140058e5900d6069c42c87d3107e214429884d309b6135c7928f29164a16f42fc856d10163cb2005cf2b1e5e13f42d780db018a030c05e800b1d8203dc4148d2b1e3e00f403d87bb108e17ce6de8f30897b34ac01e8f2b09fa16bcac5400b810a3cac79784fd0be620e4058800b0c0612f4794460380d234ac03f903c8be716bc79580db018a20fc29884db09ae3c94794880b207a3cb425181571a5516be79580c508ea16bc796848b08fe3c946ee8f268b9301ac72c45af9e5603142d78f31091a202c79245af9e563c9c2408f308b173a7c9038e588a5f1adc78d450d99d605448838e068a1334ac760850599d60544282450799d6141622b8e0689df148470344bf983e1e0a238c9350321118e0ba88f688a7130c2784073897e29c40398463154e114c5e089d505aa13bc5db838d004e28aca448abf079e09641cd931e80e701cc0138a2b0d92362c2388b5680e7114c5e0846300e62eac5538b2728462dea277c4531782118c0398bab097e29c4553922913aa0b5427788ad0db214149f38b268a0b12fc9b28a7089df09642318aa708a62f0425f8a712452275431d84cb8d8e4f72238c46300e62eac25f8a71154e14141cd80cf09962e62229c4bf14e201cc5d585b316ae009ca0e8a2a80e7114c25f8a7100e60e6c1c68507178a0c0c1bf815d09de2e6423885c70be22dea283c07309de2e6425f8a71071a2dec2a093d689df0e6c25f80cf14e101ce2318aa7097e29c41c684ef173205d42838bc11e3227541e881c1243225b408e807306261ca42ef86010f1a2f12283c4ef173212fc538838d08c62a9cad8938713aa2edc10083d1038245a490c44ef88c62a9c18684ef164e141c5db83d1038214245e095b129120c4439686571a62104c4378afa8a1313bc2838bb7061a1434284874d16ae34c4abc94fa8a1b118c5538f190d962752284c4bf23de29c2283c463154e12fc538838d270e2f0478c922913a913be2318aa709de2f0478c89d50a0b0f441e781c1059a244c940889089df0c3425f8a71071a56c49c3943310ea2edc5ab94892af60c5a239c47307a113961cd879b0f32177c36c8625079a1c521f5d0d503f20f3c6ef82cd04b20faa25fc4bf0736009c51590d503f23b0c28244d9a58a4af448944bf897e2f1476484bf178a1d9c4908bc109de13641cc84bf178a1bfc37e86d908c62a9c365802714560be44c190d521ca0c4c0fc815d023a1e7c5008b27175614a442b84e50e2a1ad4166955505422edc04a865109c5141626c83990d96118c9768aa689df096425f8bc50db21d9c4908bc109b21b2c0138a2b13060e6486a84e503f22eac14f80a114b1139626c8399004e28ac86a81f908820a6459382cd27cd13660138a2b09b22edca4490d489b3009c51584cd81a24352265c77116f512fe22990d508c62a9c1d08ddf099609cc25f89d48997118c8798aa6897f118c553849787420e64249d4cf08e7070435f44718a822dea234c5e10c460704a2a4463804e260c0554453804e28aa214cf010a19102e2e990a688130114081808700de142415587cf0f9642d43df8165013216f426984d087eb0fd426c8979287602621ffc56129d90fbe21b892887d71b4444b43e196e6289a1eec5df1bf10f660138ac087af22c467b827319f50f0e28e8b14877723840468b1487731c2429943b38b7a18321d8d5af07490eae013903901550ea67888f7304f237521c2c303070a0e9601380aa871f04cc45d4389872608721c3c76f0eae0cb21b7d0150edd0db690d83a486bf16643f943439e8a2bea196c343065a2b4c1adc75513e10cb6196807715b2163c1a1d21b15ad0cb6013832c867b0e2c9b4432d93ce1da431c874b04665434a7b832d08064d7c18181f921aa28fa18ec3bf0f3107ee00e81fa863316a43a68633074606148bb42ed8ede423c17642ff96062a1c1d08a4885db1d5457e42e1818a035432342d781261b34227871b21fa144435992250cc247c403182d70ba6288431742d78c06175c1068b86856b0a9c91642938326063c085939484c324fc8d941e3a6b2471a0b7d5b50c85017e0b783b916ed016e02f825f00aa018c011805b11161b1455e84ac80bf1d2c36691ef04c1016e02f8261071a4e1c12f805b03a2073404886c51d520a4c3778d5480bf09841c6938703d6009c91d805f118a097c02a8023243644541c681f900b6258c0e0895f07c2078c37491fb0b160d6c936842915c62c0c7518aec83c707ac4af802700be4454362921b03f209643908e8b059a08e412281e30d764cfc15a94bb0acd0ad613d85af13d610a2156c96304bd0a4e36286b70e3509860f5826f1eca545212fc1eb004e088a129c72d0ec62d72126c43718f5087e81e948109d9086e981827a842f16a41d14215842a51ac67440e181c23da210ac4f909aa44320f9c47717dd075607787cd21e209c4269950a836b0a4c1ee416f87720c62095c01f03e504a68f384d08157028c0558129025605bc1ab8ab482df0d5c41e412b86ae0754a89835729560bfa094c35701560754051907d025202cca898805025635e43b6412b86ae028ca5180ab03aa2cc44028e3702563d6406188fb1ec622b2095c3570156028c598812b2946095418e874b0da64d546c381e2825704a4059835720fa) (q (ReplayFast.packedGroup 6 0x3c6c85d86b71e5100262de80050b5e03cc6df80091d8203dc695800b01c23964086952b01fa3a7a086c61b0fc903f607b8d2b02f603c60a38e0681c3044c924400b81363cbc00281a703520432004c0f31b7e3cac04d8f2f09fa00142d780db0c3a002c791833b1cb202fc79281451c0e05340048f2c817f136ca1f8dba8017026c7978f2b038203cc6df80050182002c51483cd1e3e03e405ecceb0226050a005c09b1e5e0674795861d010a13f42d780db0fda1fc442488470bf614c43c384d71e663ca435b8e53001621640378f26813703847928005017a3b0408885af1e56036c04d8e9f017e03e40788f1f1b7e551402484db1b7642143e187c70fde211c6f28f3307863c8c1f683cd0552232c0e48a79219a187c27d8f2d094a3c9a04dc0bf01c23c9400280bd1d8204443a1873f0b5e3cac06d80c118ea03e40788f1f1b7e012426d8dbb01361f0c3e287c70fde205c4238de51e660f0c79183cd0552072416d85230036172489440e1800a02f476081110b5e3cac06d80e11a5603e40788f1f1b7e021407e8f2d2396129c793806f09f60024703818b008a026c04b87bd086a216479182ab162a3cca088c19b03320436791833b1cb103f605e8ec1000a1d0c39f80c118ea053400d8e5881c301e405fc509017b00143a1873f018a030463a80f71a5602f4792801b1cb22c3c0a391650c52381c2b0917b0b6902f606080c3018a25bc6df80f71a5602f44d28f1f000a1d0c39f874518ea006c72c8b0f028e18a4703904f021a02fc138827904ea3bd478d81ed165a2a5413740bf9e56136c088409b800a1d0c39f8745018631d4138827506f63c6a004c027021a0ffa002c0091a5600147968b0f02aa381c0608456801303c46df8f2b00123c9426d80051e5a03dc760861f01f23c7c2d780db1b761f1c42386430a710026004846b1e4d00260788dbf010a03dc76080f91e3e001479680e11e56036c04d8f250012134c26b8f2907f6548c20585bd1d3e065c05f816501fe04148828e58817f13ec037861f0fd642d43f088470f9e1fb445e82d10391002679584fb01ee3b040788dbf000a3cb42d780c1145a210c42090c50f7e148470380bf0012116c2b784571cb102fe07884611b7d026e07b8ec101e236fc79580db09b6012451688410f7e0262002cf2b01b603f479380f31b7e02fc07c8f1f000a3c9426d80491e621c3c0f988410f7e1182002c0bf01ee3b0407c8f1f01e636fc0428f2b01fa3c9c27d806f01c2036c0628057094e001426984d71e520feca91840b088e16f474f8561032e381c4c58409216a3ccc3e786b705b9001605f80f91e3e03cc6df8f2b01fa3c9c27d85af01b6001477a809b0f8e211c3218532800b02fc25380f91e3e03cc6df80fd1e4e03842d78f2b000a01dc32e8f310e1e1c8c1b6400581ee3b0479584fb0b5e036c53394670c3216f429888410fc620ec3df84610a0214840028f291c0e174c8838e9f1c7e059205fc0f31b7e3cac07e8f2709f6038406280c3017a34ac25d8ec1134a3c7c12e80f31a5636fc2d7861b01c203cc6df8f2b09b63c9405e80c5018612ec76089a51e3e16bc42184bd0a52459405f893706d912f679580fd1e4e13ec2d785f289770704212446181b60262079c0e101e203cc212443587360f3421a83ed118d1096760850d1a5503f607e83f78c2236fa07ecc75018a038479891cb1e4a16bc79580db09b603f478f80fb01f234ac21283b91e660fdc9a294031e521e3c44f870720510ee627f83b887ef3c9479584db012a03842d780db18ea201c33e83f71e5213e4298861914ce1e541a344259d8221043df861309dd0fde34890b881fb03848e58f251e56136c04a8c75018a3cc42d782cd0e1e0fdc2528d2b01fa0974314903708c213fc7948f33268a173c40343f7884a26ec1b6867d0e4109762d78f2b01b63cc4709870f1d7d03860708f2b1e5e187476080f701f60952088c5af15ee218a070cf2f0a0e3c9c3088dbf07ee3b0407b80e1097a3ca2070c0f71a5600f42c58f2b09fa16bc90080fb1e3e03dc695808500de3cac27e85af01b6030426d86b71e4a3c6c15280e121a644243e591e90346396476d8e9e81c309d4152806f04ba2c6c0ec8ef51566186c07081a3034e3a7c0888e5887ef02140378f2b0b5e0fdc11a866f1a5603e43218f1e87ef162c79584fd0b5e19bc69580f91e3e0aa41528f231e3617e44218841218a20ec35b8f2907ee135c60c8979097615dc74f85bd1cb20de40bc466f80f2070406085048b173ccc2c58f1f01f203ec28446478b7a47c2284c0c10a11162e042806f1e5613f42d780db05562ba441f88590faa069c2c546438e1e3cc2308c0f501e2095214dcd2b05363bd2283cf2f0c22141c79486431b7e03d432346439e5e18442838f290c8634ac07c86479e3e0aac152852f1e65190e79584fd0c863c7c07d8ec10c26054470346438b5e17e4421861b8f6e384a309c0790182190a283cf2b09fa0304309884310821edc3df861b1e3e03d407d80f91b7e3b0426b85210a0d190e22b8cea8c3716bc79582a91e46186c6df8dbb1e4a384c2358d2a8c3703c40798d2b1d8205446758d3f1c0d184e2d78f2b01b614c426b8dbf01ea17cc78f46119e563cbc27e85af001636fc07880f501e63c7c2f98d2b00d23cac27e80db107e1f546758603a40e) (ReplayFast.packedGroup 6 0x2da2022cdbf000a3b040048f2504aa0004a3e8f31004a42cc7038045035a128c79384fb1e3e1c3c02a806109a6050c019811722bd018607188950131017e01e8db50f6a1efc071809880ab000423a947c801300242468f30801336fc02a8d2b02d200243da40559b7e017c02a80531dea381c798865109b6012405e87f72206107c030842280bf00040408dbf09b601240718f3100be091c77a865101b63ccc38483b910864314881885311ae108c3538f270b3e129479640db9e620004040805f1b7e091c77a8651004e136c0248c75017a1fdc881841f0846005c1f9854f040e3c9c09284a51c0e349453f40bd8f8236ea05bc4ff09fa3ccc5238f2e80c3005c092820680bf3cc46df84db081a038c78f870f00c23a7c05b805f0a6502de27f84fb09f213f47998f271e523cbc200840b0d5613d2030c70f004a136c07180051d82000402f82291bca14cc7948f3309ee13f409e8f2f1e461a0416287e91e35017e42080098f7e36ea002c001000a34ac0048e59029a05147968e07016e002c0298f271e4a3cac1f9847709f6009c0768f3100c23a7c08280db1b7e136c05f8dbb00be237405e861d0f8e21f478f88470451036e0048e59028a381c0028d2b00a600040a68f2d00163c9479580b71e4e0fcc23b802701da018474f8105010e13ec0cc806b0032026c05ec0091cb2051470380051a56014c000814d1e5a002c7928f2b016e3c9c1f98477004e03b40308e9f020a021c798806b048e3bd4027841f104a20b43d085fd05d6077c0f0875d0ae61cc200ccf310002134c0578271017a091c7c080191dea3c6c20b841903ba081205ecf311e3e093c38781d505120b7200cc2471f023bd478d804f0ca2077400c409b810e3cc478f824f0e1e075429982a9054a21047918f1b0fc607ac144829520c5018608581390302153c6df805f89b62ed2004d207000a34ac0008e9f0012381c08181531e5a002c792805f005a007c0408475094a3cac7988f2701da0fcc0308f2700de13ec00081bb0166025c4708c451e4646fc78d40979e4e3ccc58289850e123ad2030c00100be007c04084a51e4e01bc79584fb01da3cc40138475022a00d4016803300163c9474f8e070206065c04381c118ea3cbc30e80bf1b7e018479181b9068236dc05580971e3e1c3c0ea82a505563c6c35a8f32812f3cbc0008f31005a002c7928247057a3c0c77a8651003e0204a528823048e542c79f8a690c5e46b45524061810e0e6c3ec91bf1e3e3c6c15c8285148a09ba02fc00100163c9474f8197010e070463a91051e5e018423a84a51e563cc479382df01da1874012806f017e36fc02881430372073c79187d91e3e091c77a8867299619446fc862f00bd01860e091fd0315002e2538057080e091ca3e40098212441463a80051a5600040298081004e04249ca80091e4e0704797800b094e3cac7988f2d0c6218742b58d9701662dba005c109000a34ac0139395023a04ec69f94bb0ac615fc0ac4009894a128c0e78562800b070403c815119d6381c08484251e5e002c0028143240e0c7c06a8e9f0bd64d147928f290b82140c7954005801601e40e081571e5a10940a88e0719d6018405e80270372548406a8e9f1e5e0424072807903820ffc79291a1008634b4a5d834729961d4400292b527fe36fcaa284f507ea134479440059e4e0fcc02181b91e4603540698e9f05be3cbc0ce80e500d207042a780051b7e063c04d83f5176a0e640048f2909a62a0a002c54f03723c8c0698f27033a03940348079012e002400283f3008606e479180d5010e0674072806901b6117406e87b500f503760f58ef5006e0fcc79181c10fea107421084d30c9e19442688ee30cee3ca478f83ed153d036e41790c50fea432420e82a909a63b8c78f40979e4e010c0728096817b01e40e08504812f1154744406180f207049038cea801701e40e081571e5a109479781511c0e33ac08480e518ea1d1439f8743001636fc01e833b06060c1417d8f2307fe3c9405e80db1e4e0b7c1ca8603007a3cbc0ce80e507ea3ca4049815d1e4600f4797806900c2025c004cf1b1ca6002204bc08504de1adc1388f33012e0adc86540db821231d40a19207018e3a7c1fa8f2908024d1459686851dea1adc0148f1a817b04241ff8f25091e3caa058c0270271018674f8f2f01363c9403085610272278c1f883fb08b63ca441785c11076130204dc3f31aa6116a005c0790382055c796842502a2381c67580e500d202f40d98e9f010e06e479180d300b20234797819d02120c0c18282fb135e04e41f8835d0ac2001478d8e5306d2002452a85c11e52100479382df23423eb2004c369010e207c1b4808702ce206c85a8ec6800b4b1c137400187ee026c79780051d823cac30e84fd0b5e036c04280090a62210441f88450f7e1fbc51480990002011c01e80b11dea34ac1238f1f059e0272004cf2b09b63c940048f2b018a134c26b91f11e5100160058e0701ee34ac002814701c23962005c09b1e5e05ec74f81a3000a002c0f680c1018603144b78dbf010a03dc695803d01f63c7c795809b1e5e13f42d78e1301ba1ed415482ab054a1efc7918f331e360dd413786b704e242ec794400b8182030c062896f1b7e021407b8d2b007a03ec78f8f2b01363cbc27e85af1dea384c06e82790f6a0aac15287bf1e66))) (q (ReplayFast.packedGroup 6 0x47408f8123073204f40c681dd258504f617c8313023a09c41cc86bf1046057487285cb055e43aa083c4310eea0c4a07ec5ad0b5216cc6ca8159020e04f407e4167a1aa29aa09ec5ad02b2071c09e8981152d04f609e8d950e9a404425a918f06c1041e0138a1f038e041c4f04159827a16b42d480270afe044c09e85ad0b5216cc6ca815901fb25ac53589cf01fa453c5d241598b5a15fc31185df0bc21d9c8e687f3152d04f66ca85ad004e16cc4ac8a19139a299407e813785f2045ea048b928227287c9568a0c820f1bd4083829682230fbc5d2410d862e047423440fd8d9a18fa079d1b90a863a3c0c0885e81e32d042ce8ae281db009c4f940e7a9ba1982070c7590eba2e0a06ec0dd0d9a3d0490d8d2881bb113c16b86cd0c7638dc360828300b5036e4cf89d90742268a063c77f0e720e0a05ec4c90d9e47bc39b948e816f47f414940b58d9e1c7a057c4e51e31026e3a0865b0acd025e1cc80ad08e21102037c0370046088a02fca2307c1015607381c280a3486c02840538a76172a028cb4b01661dbc3ab8b2e808f256c300867b05961e6a022ce231c2500b606182bf2b3900a6521860c80333c742ab400b9056248a004c51701b1001608480530161000679580291e4e13ec0378009000a3b040008c75030605f40c38e071d3e002c69585a3028e055401f8e591e5a06b400c81d7008a00b402381cf077a19fa023c187011a04dc0554045800a3b0400081ad03ae068c0d08f2f1e4644141da811517021832016c3cb1a5603a40438c75005a259c1f18f231e3e0aa46a1402d80ba00043fe84eb1dea3ea44a7828d1e3e426478d40198012001476081831c0e002c69581551e5a03a40be8e9f030e00a479384fb00de000463a86291e5e1e0c0d180191e4a01743fe84eb129e02bc14d8f1f051a1edc7b48f1a803300240028ec102fa3a7c0c18e07001634ac0aa8f2d0c523cbc0d18619028e39640d6803f0052168c08180871e4e0fcc07484fb00f6347c9008a8b0f760a8c26a87d1108e25bc79485370a221b7c799400b8012001476081831c0e05f474f8103030e00a479384fb000231d48fe805108ea00b400c8e5902923cb40058f251e62011430c86291e5e1e0c2bb85fd109643142e088431e5236f4274894f1e3d01160148f27000200240028ec10306381c01680191cb20524796800b1e4a05f474f8103030e46c479785770bfa20cc82288be805b00248fe847500a200147608187005231d401683e322ee253a016cf311d820f2c79384fb00de3c7c077870f005a3ccc5828edd1032215405986a4805b05f40c38183049e3c7c0778e071d3e040c63a83e7036a14742698f2f0346026a00cc0051d8200248fe847500a2060c703817d1d3e040c043818700523c9c27d806f000231d49e9802d001618a47928f311e5e1e0c1f980b30346025c00c80451e3e03bc04d404585222c34457402d800a3b040d68143006a002404680051d8247f40c181f5005231d425481870f0628c42758fcc8053002404680051d8231d401491fd00a2129479681831c0e052472c81ad005a4f4c0a181cf006a18ac4808d74805b00240028ec1005247f425281831e5a128c2b481d315dd00a600480051d8200a40c18e06805334ac0148f25091e03a40028ec1028e39649249207006a3a7c798802d1aea4d1468b8f2f1e523ccc2e084d519d251ac1dc402d800a3b0469581471cb206b40148f2501c2492401a802d001202340008467046e25fc12a402da40e3a7c63a81cf091e40f4707846f065a3ca42898d391e5e177403b85c115ca179c10a4029801200147608c7507f2060c703814702aa396479684a12396481c0e7903d1ae63cbc74f85dd1e52170479880b3093641dc571400980123c94016805501aa00a46958b0f101636fc0028ec100aa06ac74f81b11e5e3c9c01485a3005a39642bb80471e5206bc7918045018e02dc03580e3010a3cc402f8f231d3e1adc3fc8f1a805300147608055035e3c8c0d88f2f03563a7c0168e5900d601140048f251b7e038c0428001206a015c12380811e5a3cc477a8475094615b4793802900bd011e26b855e8053011c0718809005214bc7944055805a011400480551e49017e7998b050e121a8202ace59000a3b040008c75068a533415e83df004e33fc02a87671b96017c00583ff01e234aa02fc4b9004a3cc202ac3450002001476083df1afa0e3463a82bd125a1e0a016c0091e4a011406d8d2b017a02d42d180051d8236fc0d68143005a000479880b300be3ca402a8b050d0e0dc457d40db800a3b040d68143006631d40e79207216640d41238f2d09c215940c883991b4621e47ad40bd88ea02d40028ec11b7e01140d68143005a000479880b300be3ca402a8b050d0e01cc3bd84051771017e26b805e816b001476090b31c0e36fc9038e9f035a050c07f80091e4a02d425084a3017a3cb205ac7e7207a3cbc05a8f28817b05546954055857e14447c240459e3e000402a825528fa093c0228e59000a3b040048f25206a3cb40a48e0709463c9c2b784fb00de3cc43878025004e36fc0bd8e9f033e11b478d81eb022e4ad405e8fcd09a6219403040bd8cb649e402d80bd0ef62da205ecb492066390a022c0091e4a0954000947d1e3e3cc438780051d8240d47968045086e02f4819844f1d3102f621b877b089e) (q (ReplayFast.packedGroup 6 0x12c5d240c180e61a3c5ba90f917260304747401b81fa01cc3478b7500362e942c681448037009c02f80730d1e2a8c4ba897301fa004c012821b1ace42c42d48b1f0a761d042a28543087227b45c981d912c2274c160813d14dd0046009811d004e017c09280fd016601cc03e8025003604ec0a482290d1e0044551824d1ace42c42d4873d0e8a151421c824f13d90936039868f16ea2e940a2c24d10620512126c24d174908a608e802700be049403e80b30036052409d80fd16fe08a45d782531d1e4ab45ce4253975e01cc5bf875d177618dc013805f081a08de31186570ae20c3a114c0fd002600946b390b10b52074c39e87450a8a10e44f6824f155103062c682290025006e00980fd16aa00940608237174a359c85885a9039a074c39e87410e8a151421c89ed00362a8c127c22d1b820d3a11bcb750b1a08dc747824da55a2e4a11bc01316ea16345dd822988620516a108b1e818301cc34780270c6e03f45aa8013004a03046b390b10b521514206843913da0aeca378656818301cc347801316fe1d740128baf0b1a05142138439135e030496f8b9d0696150c3b38883289e52920a2cbaf16fe3a3c5ce80c18b1a1784808906f0b8615ea008c02703a6004203ec02700be049407e8b55023a054c0a28151016601cc00981c1046e030403885691a0e39c4121822880e3004c0398025049a01f425384a500e23a3c11680750c1a0c5474186711cbd09360098073004a09344118065049e3a3c0b984a1084e00e4680822d11bd09360098073049a3a3c127c0750c1a0c54684424d9bea0d5c01284a1084e10c421c8d011a0a19c428f8cf9045a08bc11d823f147a09bc1eb40c1802601cc0e08027049a481c0c58823049e094c2ad84311f52030407a814300660fa447342538ace3a3c39e87410e8a151c03a801b220a0c5406980d51a9a1c14a0183331e79093e012807d094e12940388e8f006608b403a910502860c5406980d51e9109360e083a3049a481c0c588232a1509360398d4b066634cc2b2866d0ce215146c08d171ac908de0128d67216210e42d48547117602cc1168073123a08a66838e5d094619c4740421b8026085c07e42158d3601ca107d5990cad081e092925a840b009c14941878d96061a0fac1f901660dba0f9c3cf21aa0b340fc8ec3053107b6363845283cb098492541e1886e083a0efc3991329077632488ce81c31d5407041cf833e54aa0e5c767063907269d98a2e801b1be400641c38f0226e20ddc781119906e648a8bac836b22b40d1c259201906861d0825281cf039c0cd40cd8082033415a4177950e0b544d940e7a436068407380dd03462c0c0da836d1c0a48a44d98177065906d636c9383068505de1c28a8705aa1d6c363863b0f160e6c10d878904b217c471b934103ce4cd457181771565039e0d0921b01ce1b1c14540e7870a0c0c0dc830d065a039c2d381b515da2c0c54383551591039e2dd926d0c761b1c3a58e371c0a039c1bb824920b246dc73c8139066e1b640dd80b3085906ee5768f9f160506e693685b10ff638dc0dc95af152a26aa0dcd5af0c7600cc00f926d0b621fec5c381b720b238120d0d21b034106d605982ec834702cc1c341a1834202cc2668778834306841d8836d150e0bfca5587268343486c0b5419d871a0df20cdd21b1589061ea9984130c6a07920b8c6cd0c7e05aa0acca05203a486c50f4111822202cc9ab8a568223486c5354047808e34d2071cbeb198e11f465f40bf81c602fa023c7610ece426c37e8046821b017c09280fc820f266c09289bc81fb02ccac040a9816601ca03ac5ad00ea16a45c580a9038e2a741c981c1004e286407e879314ca0b9445286be81fb16b40138a19139a03f486a819b14c903f62d68a1903f208040888b92815316b403a80fd173a16a45c5857f020e01d408685ad004e28644e68113086225642d490d506220c5c53282f7023a0e34364946513820e14547908503ae02a4376411383f208045348b92821b16b407e8075173a16a42bf8af31716041ea108b1880eb041c688810700ea03f42d6857f021a188c2f08b7f28422bcc589410d8b5a041c03a85a915420f444a08399073616b42d48b6f0a82009c50f8a6b20a604746fc85df283e46c2083c07501fa16b42d4857f020e04345d789cf12c22a82086c6230bc22dfc4e28961152d041e2bf85ad0b52009c03a8113020e16b42d480fd175e0f2c0ac91cd127a40dc0b84107879615fc2d685a9004e01d4089810d03960a5a03ac0fd0b5a009c2d4857f00ea287c5178a0d038e17844f08393020e2d3c4fc4107a2da287a03ac107073201d2083c107038e0704086c5ad0afe05c41c681870336043454b419b871a3f442d4874d0dea0ebc9098ded05de47040b6835106e61cf439d86a8830f16b40fc824d070a521c0b341718b5a009c0b881f921aa28e446180aa82e316b4013811102ce05c443880aa82e3268c8a78a3882cf009c4bb80ab1545044621b86670cc61e047e88876820f03f42d685a9175e25ac08389cf02b2059c0fc8201022105663b389cf071a0e144a389c1077e2a8412c85d105aa08ec55f8e371749041e2d685a90382041c0ac811d06260bdc1df8d7082b30e2c4b5818d032625740b8816d014e0f4c22f41078b5a16a45b7854112d225940e08a6b05f2059c0838b1d0626) (ReplayFast.packedGroup 6 0x5fa041c08303a90a460419060851b020c2f6413f810604fa11ac08304690a0e0418a4c84ff020c68f4261810638a2101c0831b8907fe041853483cf020c87841e381061e920f0c0830fa5076604187ce836b020c42c413b8106439a098c0830f9904563a5857f09661b1cad78e79087627ec61a8b24820727145bf811516ea25840e082d51c6e07e4081411596fe27144b081c105aa0804081d0d5062e0a0452e811d012a17a2060c52927de38dc36c81f9036902ae7d08072803755d43be84c48033097400c801b01562e741b692f50ebe1ddc5c4875f153650b41af8b3e8157058412e401b8156260400d40ab8036009c4a880aa8037006c060811502062e249498b62822b009c08a829713d1045601381150262284c92a835b142904c608a813114c2037409d835b14c504c6081811521aa07e471b8b85129a02cc3b787730eaa15fc2cb8b8f167a28d41e441158166009c08a89db2abe2674476924f14c50456059811505f21d9c17989210f92110a08ac27f004e07644cc876f11da3b12060c0c100ee04c40598115167e167c3b9411586322d8c6c98b88818304c41b692af06b62e5a00dc94100360db403b80dd15b64a4c196401b803638dc1df81151d91006e01380b3077e006c8458295077e422c0598027051a02ccaaf82608037285c4e5955f1721006600c94ab04ba006400d80c102071e8c4f840c181822e149498b5e81833444141869b0182040c4a092a5238e10340f092a914a1078608e869b146e47240fc88b30f3e072e0a2856682071a6c73440c18d3639a4141869b254e414c08e81e328a1006e00c825d2436040c00d838514c9006e90d828315c6006c829811d03960e444ac81e100ea15a45c983b7081a030200dc28302ca486c1418ae317162c6429482f9062604741b283910036072e0928b40803701d42b4801b0b29059617c90d5062607e4043410384ba486c00c82831282299417c8313073252ac5c981cb03f22504532811d05221b2c15080ad039607e43658a9d29562e4c4a08a65023a079c12c8291054207fc1018b1903e643941cf8103010602544a989590142059452c87e517161e9c294840f09c50a464ac82cd05ce29645c58097163231f434782a483cf52ac5c986cb12b255d4039868f0732415c14f82cd05ce079c52c8b8a83cf31f40568b18839743540e5826914c9072e86a833d14c9006612e921b05220a6c5718a9d0032072c4e682d5115a096471b81f904f5072e54e81cb0c76079c70290c71e39072e35a89cd04b2132a00cd21b153a00645c981cb139a1b6418086f700e50a6e12e829100320a0c15191830536072c36c82b7153202cc9f042b79c6e04563b38303077e15644e0874b0d6a1d1c08a832a853702cc53e807727c21b643b7875527062b7a130c76f0eae26fa00cd21b05060a6c1308019139a2e4c10082afa48a0a96ab3807284c30a0c14d80190546460c54c80b304c20d345b58b8e84c30b548c1827f04c10a8e80e89be8033006471b429b85060a5e14b8a4085230974141921b052201dc1c284cd14810a5e266807683eb07d471b420da1aa299200cc20d0d8e18ec00c8e0485230ec41484019978610cc00c429184ba0a444a684b0852b0d345c742918522009443d955f12b10a461ab876716c20a444e6914f14c90a4634d91c92abe07e43d7924f13910a0e013921b143202cc141428d869a2852141d21b004e2864141875714050a0e013921b0ede2862130cb8518fa2c5a12ec28317420984572825d1b2e2d0a141c0b3268e1dba13fc7a30edd098690d8ba113ea16445b3425d84ba009c50d425da0562d9a127c24f0a1613f47f8424f9fda13fc7fc424d849a09dc13c8c86849b318c13a8c64846f26443a68b2c8453370c4db82771dfd086e4c8831b1de1077e74c868d03721a3c039419d833a3dcc3878fb6833b1c243858f6c81172efc0238ba480b7016c635408985ee0672043c11d012d021636c8ee4810702144f887550106559c042858f13e21d5c4a44085a436021c442824d03be239404280891ade263406e897504fe086a043c08b08c6486c04389568117486c1144087a436021c0458236849b486c4b4824d2436093c46080cf0736077c472907112d1093e90d824e846f08dc2e54253875e4fda0efc3ab03bd093e913821a846f15044a141df83be08dc83e824d92ae022c8088942846f41f44b441dfa0fa009c453944303bd08a601381df114d086e01388a683bf489c46041458e82151c2a18545028a0b040ef803883b302ccaaf83d88197306c608870d1841032604880930192032c78b40e781ce27ca0a2c0370d9619240a2413d812204f20a2c267027b1af473e86c0827718e41e44123a1aa294a07ecc130f0500260d8800881834a8c039407180e202cc2ae407d804e0722038c0b3211e26c43b581f11a4215fc3b787570eaa167c48d88f91df61c044d6401b812a166a008c013004e017c09280fd002221bc059811d004e017c092811f024601f4008801b177601c40c68823071a51bc051d0d514e501c6009811d004e017c09280fd0166047c091807d0022006c5bf8baf0b1a0094039875d00962aa45dd8637131a11d40ae920721f22e747508e8f2432103453983d120ea189c11b839f073a17946a180708097009c051401b802603f4039868f00360e4c0c6815d0182))))) (q (q (q (ReplayFast.packedGroup 6 0x2f92074c74b0e9a00b43be8095008a039c0108da9088a016c3a4824b1946124424685b71999008602d874b0e9a1df4660848d093632e40108be081cf011404a802d00b61d2c3a4874d0efa333c6638da9088a32fc24580e58b6e3352022c02d00b61144022807909122892022c045017f2fac054c24b195d024602d874b0e9a1df46678beb08ee008465f4045812a00b402d874b0e9a1df423d848119762f94010c4450256008402b86e6805b01140168025195d01160168091004a023423a823f0496320c5f58c8b008a301a044d0d5022100b6044802d049611d43a4874d0efa1d3c0728bd10152481c5e6814d03de2f9c08581810b6a0ffc5e484f50c322f7c2568be50c5e02fc8f284f917c502a6016824b047e03945ea808917a203b439a87330e721dfc3a4874d0e9e54f40c792b501ce03d45e6814d17ce16d431780a90d0a23841a740a98e9235d40548be081cb0224016824b01da091411f84750efe1d343a780e51892312c07c80e7184a053c62d80fb187e50040c78033020a03a462c40a98ce202a2082c105033e010428c87b30fc2058c1b28e25189a0a14a6f40fb8e921d342da874f256a11d43be810b03020ffc5f984f518a619449118c57081618ba07cc77f181606340a3920718490396044877f02960544072818d240e3022072c089005a055c0a580e5048a08fc23a874f01ce30e461380410a321ecc3da87e10f7e03e4085818107fe2fc46188dbb186d03e661480e50e661ce43bf874d0e9e50040c78c23006603fc0cb816306ca0d3c71282bd18560a1413740e78efe1d343a780e681db1dfc3a6877d0e9e31745f5816b02a230ec25f80e7a40e203a016c089005a03b45ed8c510efe1d343be874f01ce05440d9880f01f903b63a48caf0e6a1ccc120800101da32943388689015103b63a4874d094a261c655402d8e9232bc044802d01f603e4120800102f201cc0d680ec82f302cc657402d811203ec01687350e660904a228f0281f731443bf877d17b6039c0a8845701f9022639a873301f60224657819b01da05e43348467194a1a2498b8239048214446338bdb195207dc653417981f602243a4819b195e02cc07684f708ea01cc0d68001047209046338bdb035e0bc40eb8ca90c323834074911d02f106be3a5877f0e921df40088b5501fa060c0bd90b317fa31046178e13029e1ecc3f08fc5039d06b6338866d194a145465840ed81b244dc076419b8e661ce40d781ad0691022607d87350e661ce43be823f07ca066c0e694d914b202244ad419b81f61ccc39c8cff252a07d40d7834e82f31d24039874b0e9e14dc383868f00be2d540bbd02b16e90226170828f05ea003c4408e170111039e0738c2e82d7052c1258bea805b1cd439980d7005903b63998739057a0d1a073cbdb0296314206acccf17d6016c512918d091e32fa063c49b1975029e5ea8be10ce62fb2044c2e90d961ce46b887350e661d343a7873701124ad407380c7014e08fc11980d512560d246938179109a1342063c7390e661dfc3a6874f069e0424063940081cf1ccc39c81cd014e115c1a740a78e661ce411f84570691022617486cb01921cd4a6c874b0efe1d243a6874f0112256c053800f050a0644063823f01fa043465740c78e661ce4ab740a78e660a3a044c2e90d961cd4a6c87390efe064c0c682850b56003a03bc3a103e5016e90d806501da016c0538a871216031c03b808907321b2c1328a4905fe07ca044c05b014e0db4063819b136605dc1008088818f1d2c0638399243d031e4d980a700b60db40bb80d10113016c1b680a7150e435478c827b14920e6c12c8089062102f604a8192814f029c1c28a48814f04bc4f980a70762031c4d940a7825e27cc17c805b07560e4c48582e50626435408e81f9012e2c1c82b8abb0d2a025405382671c6e138c2068c8911d1016e05e838d00b621cc564405b80b603740cd802713e6039c4d9820111260c5a02dc05b15c62bb401389f3017a0c0c1c680e7136624c4581816b0bc6066c10083110e5e1ca42e3933326a1039e05e890b037d02f605e95b1136502f60138a4904e202f44f980c7a29e066a05ec64b01cd016e07695b113660ae40cd8201057605d405e85b311d2111432a805b018d0aeead889b30572066c10085ee8573192c18695b101cf01c407342b78122024c8c842a592c6088a151c30921b50a7e36486fd16710a6e3a586c723dd0a5e55b862f0a2246d4278402f805e007497542958b064caa143caad06a508a6537820113b908766e182291b72371a0fad1f71f0907ae6ca807083cb07e457541e3a43607560328072827703bc27e813a82530e341e0411580ca486c546407181ba0f1a032c0b313e21dcc3a887570eaa0194013807103aa282450386f7022a078c9fb804714da1614957812883ab0194ab381d483c712dc5368641008e12bc094821d050e21b2094c6f70e9639e4ab083390251075603889f103ea2dc208ac0b30ee6019437b864113e21d443b586c7095e07549368d3b1c6e4abc0f281eb022907560598773222e4e7a038c07113e21d5c03280270eaa559c5044071816601c43b9406581661dcc84789b1004e164c059908f13e21d5c50781d5138e1d545be86411296511c15d806514b50756059908f13e21d5caaf81f516ed048e0fc802713fe4e24091417f83c6) (ReplayFast.packedGroup 6 0x1d3c0248be917b600843a587490efa09442da821b0c3218a4138866501422f4440a83bb17b901865ed80f91796039404c800f17aa0a9c5f280ef017e1d2c3a68d190a6609c4421821b21ae0ad45e9404989fa08d45e881831792136c024806081f3039403295aa81cb02640728be481db076c036874d0e9e03b44fb812102fd03b6092811f052102765f28099013a03963878bea813b0264051806301ca2f24076800f17aa0a9c5f280ef0e961d3416c88110f7e027410480f909a6135c8af8ab317c503e63bf80210efa039405f8be5013203bc0518bc900c603b40078bd5054e0b6440887bf1032211c04e829d1a32379427c8bed0d6e2f8a04ec74f0e961d3489a84d3013903b63a5827104ea097c5eb40e597d603945f288a117c613e40518099001e2f5415380ef017e1d2c3a6870f1a320b642698813116a43141fc8be10ce233f2072c0a30e961d3c138830717ca02643a6874f1da22f2c5f5870f016656aa06acc45053102fe007802104a211d43a5874d017e03545ef8be5264e0fe45f0848117d5035605f8be5091a2faa05fc0bf01aa32ec0768cce81ab02fc23a80fb0e961d34007802113be44fa05fca7b0147003c05f40598e9a1d2c222877d00b102660108c9717b2003c639959f01461ed43df87b300d200843bf8c8d013230440aa8151028e32646278c2d240e0cbc64782b3027e326c3148357272d0266010874b0e9a1d3c95a80d517f600f46dd80991922134c22640d58e9a1d3c01093ff03060424627814b1859028e010874b0e9a1d3c0b48c9101461464709807b18ca2fec01f8c11191a086c95a80ad0899028e010816919221d2c3a6877d08ea120c2228c9300b3223c6d44055801e00845f28c7f192e31b4acf83a72b29003e11980210e961d243a7800f192e333c02f80b300aa03e402c820117760b541ab8aa280b30084072959f04661d2c3a4800f199e004c23a805501f214643dc88170476325c3bf874d0efa1d3c08282a10642043465a8c1b22ea060c62c40559952003e01080e504661ce43bf800f01460154138805920420d5c190833306fe035464e8c7104f2301c0c0817d07f90356010874b0e921d343a780b3021a03546168c11029605ec62740d58e961d243a7870f17762aa4a378c69181a0f340bd8c4880b3038c05c80d50e961d243a6874f002230340c1805902723124084814b184d0356059874f0e961d2402f874d04022eec3878333021a04aa05cc021193a31c41398c8a80ab028c1ab80a3001e008407282330e961dfc3a4874d0efa1d3c02a83210666035402f8b550166041408682a102561c3c05c8aa9181a31a41e68183189104ae0108c11185a060c0a58c4e817338343dd88470082126c3879111017250746de40d58042567c0348c9d18e232dc61d8041055206941018cdb0d6e0354665847509f209fa02ac00f00420394acf82330efe1df414c8105193a31c4645805508ea03547758cda80ab0084119877f0efa003c14c8105193a322c072805518e104163a5874901663dea051c00f0042095a007c0e50466008411d8c8d047632bc0598a7b03d21c3c0828271001e028c1448ca117fa0aa421541058e921d2c5dd874d0efa1d3c88a923b194613d43ee40a38e921d2c3a7805f03f21dfc86a8a7306f209a4152400f847632bc387874901661d3c3a5805f045e07e439a877d001e1d243bf936901450396072823b17b503961198beb01661d243a5802117b22f943878bbb13121d3c02f80ef0efe1df412b8bd301ca51bc10082a111422f8c190833309f22f745e682a9034a04c207ccc6d047632a207ac68f042903a60598bba81cf194462440e597a619445ef40e3804209345fd8bf504e62fe2063c7490e9a16d205fc02104a102a644c88b6814f19c40394045982e19c4607402d82a23172011c2a71dee15d2010c02d0e921d34071802300b602a401080450a2a377407c8bde80470114016802126ee008c1944021814e02a4071802d0e961cd439987490d12004c17480bf17c2330412380e7004102fe01680a901c6016c24080c717c9029e07180a68153038c05f404581c60114053c241047e2f6a022c0e9005a1d2c3a4877d014e092c0228b45002632ba022c0e9008a00b402d874b0e9202a4009889905d201cc34f89d0815302a4053c0a701c602cc5f540a781d2038c01687490efa01cc072821f014d03a6074931681cb038c016874b0e921d3407240e98efa1cd4016903d0d75039622288e917bd038e071802d0efa40f407280e91b5103963a5874d005a111407a40e3805a016c3a4874d01c6331c24380e481c71d34016805b0e92127424485b719850116016805b0e961cd4399874d0e9e09c4022806f048e4c9c11c937908de038a07cc4910b6e2f9a07ac02d00b61d243a68d210b6e32f424a8cd481c7038c07a87ab17c103d623d848917bd011607c8045018f092c654404581f20114063802d00b603d45f280fb9982122466740f9808a031c138802d00b6039c37180f5805a016c3a4874d111e0842073c02d0efa542c073903d01d3223c27640e784963294125802d00b6120465740c7805a016c3a5874d0efa300c0638bff088a36a42788c0107f6120c22580571791031e016805b091a301a022c095005a016c3a5874d0efa011407380211b52111407480ed018e2f7a076c495091a)) (q (ReplayFast.packedGroup 6 0x40d42698c5d0332226c0ff4009801e1d243a684a50b6d000e00180090076569201fc05900b60004010877d0e3e1d2c3a4874d002625f466d8c9d199e32fc276870d028100ee0008021001e11d425384a51972331c6498cc918663314660824f0e160aac03581a701de079c26d808318010026001800100421df438f87330f2e1cdc66b8c99187218ac6698ccd19860aac285806b034e04ec386884f0e0617549a286690dc1000e0008451262e000c66b8cd50cd6078a001c00f2b4a129c001845100024c5c00782430152078a001c001004232c46178cad195232bc6518c8d0556069c077828c8003003c00082490006003c00480210efa1c8c25384a5000200ec032874b0e6a1ccc3a4874d0e9e27f40088c9d18e200fc08380b90d6e09e4276950b180d00fe001800f001200843be872300761d2c3a480010e6a129c39984a513fa004464e824319060a9c6638cbf07e601346678c7108ea1dfc14c923d0d6e03b426a8cca801300ec0018065001e00843a5877f0e921d343be874f007e010c00484a318e232fc2a889ff16a608040f889bd00fe18ac83980d4801300ec0218e03007e000c032800f00421d2c3bf87490e9a1df43a781f102a6161c4ff8b5300fe31c40048c5d0402073406a81068087335401fc03b007e0004010874b0e6a1ccc3a4877d0e46010c34480108087090c007403f8076000c032800f094600fc02280210efa1c8c3a4874d0aa2010c5ac8c650e1e31b2022c0210efa1c8c0328c9119761c3cad540438e961d243a685510ca22d4a01fc0210efa1c8c3a5874919320114637403b80060194000800f00421d2c3a4877d0086090c01d8c9918de335401f84a30e4601166668cbd0e1e19445dd403f9902335439a87330e92330c34480a68077010c00080450e9e003c3a693950216000c002824300421294253803b197e32746388ccf190630ec6238cc7009e03bc15381db07e613ec345403b8e9a1d242da80010086003c00180450e9a001401f803b0c5d011600780010486000c03287350e661dfc3a4877d097e307425284a713fa011403940438afe000c00780210efe1d243a6877d0e9e010c150829300fe07c47ad81cd01c6311431540438e9201943a5874d0086012402a8057181a194408d4057801e15fc3a4874d0306001401d862d03e10156007877f0e9a1df425f8183000a31740a68c3a80871dfc3a4874d0efa010c25f8183130d0126007874d182a060c0028c53029a30c2021c00f0002090c2bf800300ca00843a587350e661d243a6877d09461c8c34481df00e618cc0c180448007000c007877f0e9a1d3c05b400380b60194000800f00f200843a587350efe1d243a6877d0e9e03dc1249097010207ec8fe80570542000c08380e3216e1adc0d58add09e61bbc21484110026024465c40038efa00843bf82a10e961d2425f8c0d18223054001865104f2274a01fc00f206a003c0e0807900421d2c39a87330e921df4252872313fa00f6008815a8077000400787330e720f0c8b0400999b23354663856b1c0500063a4874d000216d465587490e9a07c2000c00f0e961d34654800100b632bc2468481194656246524001995e00846468ca900461864007874b0e921c3c00484a5094e32946518195000208f4633865101d10026012800f0e661ce4319862b01ee238400482c9068d00b60328b36801f003c011c0212b2d005e3868cce801f00ec0248099001e005c011870f0059008e0a88c58802f003c01d804901321d343a780a3002e316460d8ed10212052c61b40178efe1d343be874f0e1e317425f8ed10212052c61d400f80c2012405f8099001e005c63f8023183600f40c18c6d0b7e300a011c023002e1d2c3a48011199d008e007801718fe018402480bf013219a402a803d0046306a01ec0212b3e1d2c3a6821b030609c40378c02804700fc0114017813200ec386870f00c20084024959f017e003c3bf877d1906336c00b87b31c2601ec603803f030612fa00bc2a700d2005c66c84fd027e06d465b81a7065e30ea00bc839215e0a9c0d88517227a08946458017058a1adc4b78ccb1642301a01dc021001e095404c800f017e0124036803d007501060328aa8807b033403287490e9e0724ad5831680770084acf8c4b007601ec3dc8817209631dc197814b185100ee3a5874d0e9e00ec01f8043007a01046078c7917ee318409c8181043621348af406d8042003c1288061001e1d2c3a6806d19060274138821b016656ac607409d801e01b464180210092567c05f80b32b56303c0c18bf700df00f475d8e1280db0084024959f017e0264153806d05b20ac4409406d81320a9c03087490e9e072402480bf0e961ccc3a6873704e201bc183806d004a02cc5ac82372b56306ca0e8195182e0274352914b04550276334866d1a2e3082036c74b0e9e09c4183806f0e9207240fc87330efe1d343be873700da557c5a88971046e049425f406d8e921d3c0e4874b177601b4011803f24e501b63a58749113a2eea030c021001e0952024c0f91796039404e8bdf0132003c5ea82a700da2f9407780bf0e9a1d3c95a804917d202845f684ff00c2134c26a84db17c62f24853840b27fe060c2de8bcf01fe042467a9026814303943a6874901422da45f340a1817e2f940078bd500da0264153809d17be039407c8bcb0e9a) (q (ReplayFast.packedGroup 6 0x1c640c49176805700ac21882d2807f10c43649085086200fc3a082b7159e0e3c06c822d04d61bec3d6403f88ae050c2a38566804743cc13994b680331a5c02d400f87420faa002d21b000900261198769123100160328009000a56c45ce4005804600fc00c800f1726009c50c81f900120e644ac870700862a74022804906260474002922100e60b1c1328259296e2992002c009001e2e4c0028b1912b2103420b81cb16810126011802700862a740fc800914320bdc0244045804600fc0078b93004e010c54e8a1900b607e400489590ca203d4a238207168224e4022804985f2243c5324045804600fc00c8027001e2e4c3288a1900b603d41038b4116ca1d6c119864d06261cc4022811d0a764b0436c92690ac9011601f80190f0a016c0138a190626081c3988789023a2d0429d8d670931010e00486cb007500fe01f800f17262e7434e80051632061c004403fab620022011c02714324354532800912b209940138a1921aa29940048959037d00260138a19001e2e4c4e6820100462e2c01f8009153a43545328931093236bc83a403f804e28640078b93139a08040028b19173a00fc00c841325a100fe0118b9d004e28640078b93139a0804922807306221ca477286d9044d008e4e6802314ca009c50c800f026d008e0118b41139a003c5c980051632105c0138a19007b0804107402380020e340118ea91739008e0138a19001e2e4c4e68201000a2c64011805b062e0c4408e872d282a42c2011c41326b50046206841309be016a007c02714320a6c2668a64800b008c3c28005173a003c6948b92801f00040028b9d0d9e408c0108a6500462a741d0800f139a136401e400f8042003c5324005800a2e4c76c80051726004431d9352802300145c9843d1682103402d829516c90016002869d004e016c50c8011139a044c010820c807700048114011800a009c50c80f5073202b436b8011053a110416682e5048a07e454e90d5079e4dc45324011800a03d477286b704610016008923d000900460108a65002200ec0108a65004608c435c826700861b6c0398045004e00fc50c40458462131c056839912b2018c55980010ed22404a5981190321010e01d802304c6099c11884c7098602b40108a6512b21c4c166889103f2018c86a8a1916ca27bc3ad895b044d00ee01d81f90042299401390d5143100ee206802308822734364803b00864f8438984e7153a0b341ab821c808724248c8403d804e286201dc6d90db602aa011c0210076008c5ce403b84ba009c50c8a6500762e4c01e89cd007e07e4157403f810e414a01ec01900762e4c34e8027121a286201dc03d171600ec00c94ab04fa0e244e69399153900f601d825d12b200f421e86d3210a296201ec00114ca097401e8b9d004e21a44e68a19172654445b58072807b00040138869139a286406e81368077009c50c8b41024a006423a80f124c9008e000825d004e2864a19892514ca273417c8071022d00860008dec802f149c02d400980122e745638009173a29940089513172500464e6800f804e453c50c4009939a009c50c800907622e4a004c201248a4354039893b14c900160138a19121a2732001c0ef038a189a000c0050012000c2bf877f0e921d343a79499095200042338045130e256c0f840018012000c2bf80050e9a0004254874f256a1d241e281f08003003c002800100421d243a6877d0e3e000c5b480cb2b0615fc0f8862b20e601fc004874b0952144c06c80450022336c00b8c9c8013003c002800109464c5c010877d0e3a000c3a4874d16d223e40548243033a32ba002c0050002003c39a8733001200fc121868480130004010877d0e3e016c001874b0e924c5c0098cc708fe333a002c05b000600146528485195d001602d800300b2328c2488cae80070004010877d0e3a000c000800f0e961cd439987490e9a00240118cd5000a32ac60e82430d0a0042011c00f00760924011403b8002003c25293170e961dfc3a4874d0efa32bc008800501f9008e00784a5094e11d4000803b0046336a01dc001001e129498b84a700421d2c3a4874d0022090c00280a9019630348a98c148047003c6638cbf18e2090c46a8c8280131d243a685b70002003c3a587350e661d2401d40038002003c3a587350e661d240048003004600ee66a80130d0a090c6554003800200843be871d0012000466b874919aa00ec00180090086316c0d8800f01ee1d2466a802500f21d2c28980d9007a011600087350e6649ba021c0010012335c0108c9919aa1c2c23a8c3900d60aac00781990086128c65e8ccd09fe0a0c26d80831809010e66a800119ae1d2401dccc3262e013a004c0030002003c0049317007611d425380c70c3218a4026804900aa1c2c021804518a5015601087491926013e059866b00e5010e024800f008630bc6198c370486065461440438e9202cc02180730cd632e2026c0010042336c61d8c9d199e331c62e806b03320aac57480ef09f6211c0f040498002003c0108c9f19a230f46588c5f199203bc27d8199048654dc6424045801e316462a8c5109f60fcc335824901ce1a8a021c06b0e160aac007877f0e9a03ac0cc828d198213fc04182048077000498b80210efa1c74007874b0e921d3402d801319b630ec64e8ccf198e0aac27f806b0e1a03bc23b8cbf088a) (ReplayFast.packedGroup 6 0x1a7402d41b58b7a185a0d9c5bd0a9900162eb80048363176400241af8bb600120d6c4c9000906ae2678004835317fc002417582ea00120cdc5490009048e2a5800481bf0e5c191407982c201e2053c0df192901be90d812280c3486c053401f803e01ba027c19b039201840cd81c9106e0434063810b0742013c36c86d1008a0f3c1668a4a8337066c042804f80aa042c36580c7009e06a20cdc0c729560054138814503aa03d43ac86370db6363c33b921d212a066c38941a9821a0e843c5875b026d066e15981a9033609820d3c58d26c506960ac810b018e05ec086419da5ae04da080c1590202179c09b41018392056490e81d50c821e1408080050a8606da080c02b034903ce08081c9033a0014079813700162234084419d839205640ce81a5834a016a0cec1d5033a3b6402f419d833a3b6400a419d80561b24910840d021214fc0ac8af5026d04061388b6a800f1b2400380050bc616640804007800e07549888136800f067400341a58a5a29d409b40f38b4203cc0ea840d087a4a8c00a41a38a52047a008c1610021067636c819c833f1bdc129419d9f3e04da0cdc39b07422bfc08541998056016c13e869d002901563658054832f03d463e8158832b08049f086d903463e820c8c027018d063e08f8d4513690626209805a830f005407b80cb229e051a0c2c105205602fa0c1c11f040226d20c0c52500b505fe18880c68243048408f941d022505f69c5805a82e705cc002417ba51a04da032c201062e512c107401580ca005201fc065007d048e032812282f30194114410380ca040a083c065020d036e03280da82ef019410c417180ca2dca0b7c065123d05ae032946e82d30194401416780ca568a0b1c0650649056e032869482af01943ee415580ca3f520a9c0650a3d054603294c6829f0194998414d80ca4d2a0a5c065122d051e03288a8828b0194451414380ca25120a0c065124d04fe0328992827b01945bf413b80ca297209cc06516dd04de0328a0c826b019451c412b80ca2a82090c0651615047e03289f882370194589411980ca2a2208bc0651651044e0328b1c821b01944f0410b80ca2772084c06513fd041603289bc81ff01944eb40fd80ca273a07dc065134503e603289d881ef019444340f180ca2eba077c065155503b60328bc681d7019459540e980ca29da073c065170503960328bb281c701945ad40d580ca293a069c065133d033e0328a72819b019452940cb80ca230a063c065146502fe03289c4817301944cd40b78d26016a059d4a5000902ae2a1800480870c0c0214075871a01d2054c641056e030c06982631415029e0f5817080e3150c2a287410d9604f40a24049809201c2051ce8f000902862ea8004813b3474002408b85a2255203cc6c5008a137c2d4886f224a41cc0c28ea10aca19e43a091310d7501d6022936900e70efc3568ec8802b059c03a8015177e2dd43ef875b0f1a01d400a8b7500f20e340028bbf073601a45dd80090f5201ca03cc075002a00141e580be80eb01d404e8a6e80eb01fc4e9808b01662a8c4bb80b916ea01e45dd82d52ace01cc050876700e90286013802b0d92087c02d80130b2211647be8ff51f4a092c6b48a5903a242147748a5f15e101d60598aa313a60b5403a83ce80f3022c1b280a1002a01e2050c6eb00d202d458882e320760a7c105408b804e289c00a8005174a3fa45a98b75014e0282023c22100b5005602380c7002a37e45df40478146011cad88bba808f02dc59185df002a02ac5378bbf008e022c05481b922d902de0518015015629bc0138165144d028e00a808b13a602dc55180a3282e2eea051c015015629bc04580a3177e182c30489771571031e1cd8027144e00540558a6f016e2a8c17c83cf21aa0f440e0836b0d7e09cc1cc89d281574ff45df401596ea1d6c05580c714de209c1c6817512ee1e342ef922b1c961d141bf82c31eee256c00a40c78eb602dc55183a10f1a17dc2fa80b715460e843ad8027144e25cc1e883cf0f1603ac15581d9216a3f240138a270b7a262c82940ab96ea02dc5518ba50156437a05fc6d516e902e60138a2702ee2d4a051c0b71546071c05194cf177d028e0518aa3038e1d9c1e8839b00ea24845dd40b792ee0e92059c977096102ae5d2878507960e6c4888303019e5484002815d288102a62a180a90afe45b42ef85cd096a21742068567014f047409a80a68153150c2b2907b023a029e8298a2680eb0e6c591878513a62a8c4b081c10f321b649f785290a4e2e94045805b00ea18ca051cb53004e507451340a18bc2163483a846907262a8a04ec09d27fa001204ec3bf16ea0e34022809d0bbe4dbc837409d8f361cfc0dd40998d8a015a048c06516b1021e23c84ab00b5020e90d8065152d020602380048003000414b407f800224ba03dc00102dd01e6000836080e30004480406f8002070a036c001126501ae0008d4080d300047544063800221a2030c001269d0166000864480af00048f7405580024a82027c001209901360008402809300046d8404580021e0a021c0010e8d00fe51982f914ed00ae03284310d9223acad680430b52085c38c90c3087e183c0c1803f045a18c40159107037a55da021c4310d92365c02184ed0e3212d4000843101e6001403a849922ee06242b3853b0b89010e00086c90746)))) (q (q (ReplayFast.packedGroup 6 0x62408e90b10209027e00f809e818b381400a40b1802a2434aab80f4813f027c06584b0813f01fc0b0809f019e034c08894170269027e013810b01aa01fc0698161019e0eac09a8f190736258409d81c1013e21bc81580cc813f0b5400b93ef0e2e1b6400c93f703a902660fc820103dd021e2c6833480f7105c481885d1d2e0752039d56703a901ae013804e80bf080407e405d835a13b202bc1b70029014e0c49220809b058410080f2808718dc32b92a302d500e607f8039002a080486a8005019d01068a780148073007c26680ce8013001c08f864b039202e40a282d52ace075402f80b119ce4a8c92293e10e2e36640ac8109081a0624207841b09aa07f436e852b0102430c0af8052800f02e41b2800701e60eac0868365000e02e40798081026e150401c4007839202e4063800711e20432003c0c703920eac0ac8009000e042201cc0b906ca03cc04080390bbe171c2e2815d096a010436c91af0c0a181c0a38d5101b101060e493e1117205c201cc1c9038a4f847768170800302e41b280f3028e1b4c01c85df0ece1e5c3cd82cb000100e601c81d526e602e41b280f3007207543698081029e3a5c020403981720d9407980390102053c3b386d306ca23f431d8041096a10540358033036501062e28080807302e41b280f3010200ac09b85410eba06ec0de8578806f02ac02c87690c821b1c477806b0356296a01ac10902b216649708553002a1034702401f8536001200ec07302b1006e041813d1e3202fa002c057004e0e3400f800502ea4db2002c01f00fe0e1400286c5003601d40438035026600740e08037255a15fc56581b8803b04cc00e838d12da064c0ae816d00ba027c837856707a6177c783403580ea01fc1c2800500421b14043801f00360e3401a81c112da05740834035806a00de095896101e100d6956803706cd007e03f8385000a1b1403a838d003e053401a8087073615040f385c6803f01fc1c280050d8a006c0108075002a0e340ba81e112da070400f8201008200e40b1820e808305bc1074039810e179c96f8625006f3a642948286803f031c0ac813700164b7a00dc38d06063be403f801f02520e6c00d8385004e015c362804100ea00d40ba83830d5a3b9201ac08725ae03b478c80ee803f0e341818ef9008200dc01a801f117601ea00fc041000a015c3628021288e05a200dc38d06063be403f805700821904010801b0eca09b400f8039009a2a42020c027008207e400a81d5000a008403f838d005e088c151815d02ea010c92286c501e243e409e404181320102021c033006e19240214041870a00141c680c527420c2402040c5871a3be40ee804180fe0e1401381d5000a008403a8015018a22ec02081e301be4914058818281bf51340e440c5804e01fc00a81d50c6e0084062816b02ae195a062c38503aa0014010801500ea03d46a2810d023e0b540cb40b185aa03d463e40738346072201dc093035d0026015812f0202031a002c02700ae1b240398005071a01a400a807f07560c0c01d815d01620e6c00481d5008203142a08102818b01042e385f1020501ce013805700e6031c1c680c500d203b2062c01500ea080402b86c9173e083c18b81b7081a22ac0b7406783324f840ca86db03a9010e01c826d159a1b04288806680770e34021803b000a01a40624043871a0014034804322460316013838d06fe0e6c03f80b1a5ae021e0818082809308040ce4043871a0e0c1bf82c31df200143c2807f29c60314314895b0a26010c86c90b7010d010e1c68ef906fe0e0c161807f0f0a001415194e3018a256c28981d300d240bc31482ad27922ea4021810f071e02c2021c6af0d5a0e3477c801500ea01fc024804303aa0cc419f802711a20ea436d816a818b46ec06281b4800b01fc1c6817500ae066c15180051df20dfc1c181e905861ac415681db035e037c0d4812312b65002002c38d02ea0a8c0cd805700d201fc3a282fd061600140d782a50352024c3588039070225b485b895b15aa077a0c6c027021901d603f807501f20e3403480ff03d602fc96b937d07361b6c00481d480eb01d40ae807f03d602fc083d3d520dd01d603f8075004226d203ac07f00ea03ec1c681eb09a6041c08281f3023a06349f581c10ace396c1e841f380fe0e3401380b903d60c4c17b936d06fe03e41cd92d7017d041e01380b90a9e14fc0838317263207e40f7ce37002907ae03f8027017203dc02b86c9136a1b1c0f48015020a105c083925a80eb0eac03a41e9871a05d4055861503d101d61c2807483d30e340ba819b054625ec9e440758042015c03f89b500ea03ec36286c702a607a2039c073138107a603f80f901fa0f2c1c6830303d2078405f875b26a24ccc87c41e980fe03e400a80ff020a105c23281d50ed21904021853b11e6154a0f3c15d24b9030606080148337066c0d581ae808303ec02095110219078e07880fd2a220562081c103026d07861c693a102ea02ac0d782a30c2a06ac51e41df864e522a0edc1750361076685083a483af072400b811e83a31a0c0ea41cf823a07360558564816f075405b8014829b053407285e101cd059e08f890d1369004608f80dd002a00440b341cb815602820e2c6d928361e720e1d4ab0029016e24f805a837f11ec02d41bd8b22016a0ddc45900b506e62c4805a836f) (q (ReplayFast.packedGroup 6 0x9c037c1c900a305ac86a404d80120e24022c009076200240488117075603c400a9425027900b61d88008801b009c0b54009809a002401a800d01de038c01680f905aa007c07489610382011486a8281018e02541cb8193023a3fec0734045801200d400680e3005a03e404c8190805b015407480271ca2031a006c027008a003403a8009006a0134037805101a6041405c80db05f20f3c1e8831321aa11cc16881270f0206846ef802d014e459c38790aa80a301bc0068075001200d40268051019a01cc0ea8903038501ce0278207082e4a5c00a4051801200d4027839900a20112037c045001a01d4004811f01aa125c4da40518742124a022c00d00ea045409a80271ca20432006c01f001a063400cc135001f026486a400d803e0134006800905aa0f3c1d0815101aa01ec103400d809a007c478802280130134004800d004e003c00c810d018e23c405c4019803218ec00686c926064352016c0fb01160d64a5b4019801e005400c82010309006686a800c801f0024013800d02ca013a006c0270012003c026800d0042034c0748135005a075436d8301002a18ec5bc90c7003100b60168095004204d406982d52ab205e4140402d8042034c0108135005a1b240748ee50db204ec278937d035900b636480e903aa1b6c18080150c7607b469381ad26fa04ea006c021001203a402694ab002a00340ea80f50db649140fc91a711210036010810b019a032c016941d022202a4006895b22d2244a016c0ad073200840858009026a07e422094f311220b343cf83d5023a07044268e410b5500260108027001200b40854009801e002436b802d00010026007802d00020e640224001804e00240008014809b003c03e800f0122007c72880ce8047009c085400f82c2009c03b806f001e031c0ac804d02f6042a007c07700de01cc007805105f2058486a808101c6008c0824081a1aa0be40b0808120b61604479802301c902060738023017d01ce028804d040e0332007c051040e0154007807680df01dc013806f021201cc0828055001f003c066407380de009c08480dd002a014401e406f80ee009c037807301ba001203bc027021a0454037c20700a3009c028810d022a40ac0414051881a009c0268051019a0424007806f0209003e0b0800f01c501be06680410d9a01bc333405180a2009c026807382c2031c08583a1079e0b3437240578742533c70c878d03823ed40ac405182c2013402886d107324aac02b84171cde005202bc0eb00ee0352028d41d009a01440398056809b0e34026407380e603740444073802a0494939405780ea43540694051881a05840fc93cd002a001420b8201136a03e406d932f0db2428c05f404da70e0012016c04d005a00d40108e510275013601a816100ae01348158051012252ac1c48105282e0452026c0152056015c01a8027003e033482990d5023a07e402680970209015e01a805700c6008476c8015205604148a780cc80af53e40b0902b0122070401a83ab022a018c4b08104806b009c040803500ae047a01ac073013e00d4728814109610206040803480e700d40398081828612c2039c073029612c401a4073810200d41c9858d0c32027c0b0802700ae414c86a811d01b211a420681cf0b7210dc00a80731a2205aa039c5292842138c0e080bc80af02042c6803502c2009c0e48efd22d900d6039808100ae00d406b809f0182414c08e80870a52020c70481c70afe25842b28071017d01ce0408057006a035c04f8027015601cc25a80a10bbe45b42bf81cd023a1634829813680e700d4040805701ae009c04f80ab0a52217420680a30ac604742bf8e0920a6043202bc035010218640b0807302b60464013811f013e046c0dc862101564d3406b805705aa26d41cc862703820f3435f4057815e020401a811b00e606e430c816102b6035c02b81d5290206ec2dc8fea80af07e438b80bb00ad01ce04f8027023e0be418880c5002a009c0c1809f010200d408f8073081a046c1cc858d258a036623480a2818b00d40a58437015e07e449440af813e009c86a811e80e7005406b92a300e500d601a80810c32009c090407b881a105c062403581b2020406b8529013e00d417c8313023a037c03d802d21f20d9c0ae81c1015d01ee06f809f010200d406b85290ece133400a807b0f02139423940df822a027c040803521aa035c266801500f6080436580fa81b3027c01a808101be045486a81f9010650942c080d881bf020406b861901be177c0f8916c815f02043b380d7104602bc08240df8102035c294809f006a0be43b38313023a037c0ae81b1096a340c04a818b038213941e840df813e020401a876701ae13947e44035804e020430c811f021200d429e81368183027c0408027021a047c06b807f0172002406040d9a0b600542068c7a81af058401381c900fe00e2040c08102c2009c03f81c9013e43540fc816b03dd00260b0802700120432058c15b00321c42040c07f0102035c1d580fd016202041d581390102035c1d586c70dea40ac02840d7804e0eac0ac4081804e035c0ac809f06ca009c0b0810d0012020400a40d781b203f406f80152a2201ca040c6c70c76020471b8e051786191c06b86050dfa0d8c31740d981b2037e266809e81b3027c01380152ace075407a9511031e4a8c8298903081a) (ReplayFast.packedGroup 6 0x47402180711acd000e0268013000a03a40048015000e03ac073813f00220e7c1ce802107aa1634704800328424ab428d80ab032251340984021838e0132008d0710099003602680070026005400681b70042004407580ed0312009c0638005009603a2008c031002200140148111004e43540ac4029800a003405b8015036e0044009802d004e00a40c08555005d00a6003802901a900b6016800d016e00540db80071116045a018c00d002a06dc0038031022e009cad881828063005400681b7002200c407880272b62017c0ac4031800a00540068651004206040168027008e138c09d80bf026e09dc6ef402d804e06040028021002a00340db8011009a004c0278047005e0fac09d4021800a00b40098015003a036c01c8021004e080401f817e805b003400a81b70026015401095b101d900860108013009a009400883a1008e0442010c04d000e004c07583a101a90036009802100aa01340188025002a0044013800d005a013c004814d0056194c74e8f9d023a15fc2244031805a004c008800d029a00ac00a86530e4a1e3407380e503723e72016c021002601540068007009a00540c4811b01d6356406a4021804e001c0088013001a05341d9801502ce0624029865903aa222c119815b02d63d1c27187db0e2d0036002800c802f00840ac400d804e005c00480ab002a0034085944d01a5003600b8009015600449a6840d001900a60038015023e060c86a400d800e004402680152442194c32c81d50e4a010c44583a10f1a056c00690130015005ead88011000e004c00a800902b600b40c4805309ba075425a86cb0051004600b95b1000a007400980110072005c00a80db040215540224011802e222c00b8027007a001c00880150062075201ec041002e004c0268007002a00f407581890097083c1f58042807b010400b8007002a012c08d8189009a005401e83eb017d012e0048041009a012c0ae8e4c8083005c0048005004e004c00a80e90276042cad892d701a602aca264017800a009c02b805100c6005c0204051809a001c00a80b903ae07240db9012802f015c026800700c6005c4da88f1022d005e00a8051002a0624026802b036e005c80980bf037a016a031c007002a034c06a8155031248c202bc007005600540318067027603540aa80cf037a062402b40678026013c24b804c80c7001c0158013002a039c07580ed037a06240db8057802e016a026c07f002a007407d8005026a009c8a7810c804b039c1d0813a80430024a2680fc800f004c00a8005004200e4012804d004e031c09b810b0eb6001c0348b11285218ba026c021002601aa012c0050042009c009801d034900860318021004a010602190d4804b01340108063008202fc87982cd0eb60e84012912701690096026802100c6010405f875b0742009407f402180c6001400980e90276034c3ad8057265e1b64010405780260014074804d0012005406786c900cd01360318005003a04d417c8015281203ea022c057002900ae03f801500260014015804504020134074806d173e06fc107406d801204ec100845100ca0444a268f9f173e1cf43a086d90cd60742032c0090b52019202bc1d5016e2272026c045008200aa025c75b0f1a177c2f8809c808b0074002802b0026002406d80d3017e03e43ad878d0bbe17c404e815d1f9100ae0138013018e04dc3ad80050216007402b810c80430024015888b004100963c592850049010e00980f9002a08040c84039803a009c063810d0742042a012c08503a9004e01a8063002a00e40b08009006a00ac00980250002010c48680d2808700540138161004a00e40ea8001008a1d7417c86370012010c7848730808b04f4a8880be8073002401a802b07b5000601a8161004e0074000810a804b002401a802b07b6009c01a80090056058400a81d5002618dc0128137027a491448681f9014a02fa012c009006a00ac0dd875d077e3b2436c8674803b009401a806d003a067c5b5402587560092014c0ab005100be076813d02fa03c2012c0390d9600e400e8357004e3b9435683a5011a009401793a701ed00e600e8009007202ac02280298396553c014403986ae05341d983a5004a3efa016c0eb023605f40894021802a075405b8020803b0eac004802d222e00540158035004e00e441b801d018e03e410090d5158e03a200ec039003a00b474586d9001200ac01a81d501c21e242ef814d0396011604983a480730024016802b222e007401a80c900950076004802d222e00540158035004e1b14365801d018e0d2c48680f8803b0024016802b222e005401386c50d96075400e81710d1e00e200ec027003a03fc6a281c8803b009c6c7801d1a8a054a016c02d03aa11bc02286c70d921b1400a80b7075600d40ad8fef037601340bb404583b20112026c46502790116016846f132e00d40ea83ab0b72096c0ad8feb02ee06ec026813c806302dc910402d80620e92010c1bb131d002e07e85e7017d002600f8045004e042409b853d00421c1c03a8009021600b400a8007023e4b841d5800a80eb0114035800900da00d2026c6db0161011603f804501a20132039c1110a520352026c01f009901160028045009b506486a80cc808b001400a820101a6394408240218012265c0228021019e0114026816500f901360268015019e))) (q (ReplayFast.packedGroup 4 0x45940c5949f018600dc109400f8012000c00080ab001a26aa005c009000202ac005800d811e00ea005c009025a26ac00140078006002400086d3087a0172002c6c70005000600f8005000203e406980b9001600d2000c005000e000400780c6800300d40008005000e002e17c800300120c4c47a90d4800f03a409d8161006a033c78c839b000e12d41ee900e800f0b540018009087a1b4c279809503ca0a02002c003000a04ec3ad85410be21e242d285c4800b00740018009074235640a180610035000e0018007001a17c42a0875b004e007403f8005009a00ac009801525ae356406d810b15ce002c2be400d804e01fc0028007009a000c0098015004a02fc09d813700924352005c14924e5001e00895b100220024001800d009a001c03c8017075a03f40059074802f0024055800d000a013400a944d004207040e3886f004e005a010c04d0006533c011401180fe000c0268011004200a407e928d017d00a603f8011004200a400188f1009900a602680031c3203c2010c07f001202ac0068011000a241c00a85a92186009c213818713da01bc00480ab000601341d0928500b20752008c005001a005406980cf0022009c032810a802304ec0018007022201cc0d34003800a004c004800d000e000c0728027007e031c074831321aa) (q (ReplayFast.packedGroup 1 0x62000c0031c6e00240018001085e18f4002865e800300240018001015600340308007006a002c0e680a301361974145800f006605cc05981af0a1e) (ReplayFast.packedGroup 0 0x486c00094ab000500060138001003a03ec086801d003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37882 : (runProg 6 (evenMask 217) (s37882,get4 s37882 0) p37882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7843 u104 104),(R u1 Z3 1)⟩,⟨Z882,Z5381,Z882,Z882⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2430,(R Z7085 u28 28),Z2430,Z2430⟩⟩,⟨⟨(R Z189 u76 76),Z4244,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5592,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1824,Z6434,Z1824,Z1824⟩,⟨Z2659,Z7274,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z4501,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,Z7516,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z683 78),Z4703,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1497 u125 125),(R Z5815 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2243,Z6880,Z2243,Z2243⟩,⟨(R u126 Z3208 126),Z7719,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5402,Z910,Z910⟩,⟨Z1736,Z6166,Z1736,Z1736⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7139,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u78 Z287 78),Z4304,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1128,Z5636,Z1128,Z1128⟩,⟨Z1846,(R Z6534 u28 28),Z1846,Z1846⟩,⟨Z2683,Z7326,Z2683,Z2683⟩⟩,⟨⟨(R u12 Z444 12),Z4572,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1338,Z5740,Z1338,Z1338⟩,⟨Z2036,Z6790,Z2036,Z2036⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7582,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z5235,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,Z5837,Z1557,Z1557⟩,⟨Z2259,(R Z6896 u104 104),Z2259,Z2259⟩,⟨Z3317,(R Z7750 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5524,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1757,(R Z6254 u28 28),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4415,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5665,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1897 u53 53),(R Z6634 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7413 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4614 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),Z5766,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2095 57),(R Z6837 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7619,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,(R Z5278 u107 107),Z758,Z758⟩,⟨Z1594,Z5866,Z1594,Z1594⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,⟨Z3375,(R Z7767 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1049 u53 53),Z5560,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨(R Z2608 u116 116),(R Z7228 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4460,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5684,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6725,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2848 u53 53),Z7464,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z5791 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2177,Z6863,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z7673 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z821 1),Z5350,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1643,Z6002,Z1643,Z1643⟩,⟨Z2402,Z7026,Z2402,Z2402⟩,⟨Z3441,Z7812,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R Z7852 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z891 84),(R Z5385 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),Z6102,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2441,Z7101,Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4258,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5606,Z1108,Z1108⟩,⟨Z1828,Z6470,Z1828,Z1828⟩,⟨(R Z2663 u116 116),Z7279,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5714,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,(R (R Z7526 u28 28) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z695 78),Z4721,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1533 126),Z5820,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7724 u104 104),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5409,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1741,Z6182,Z1741,Z1741⟩,⟨Z2487,Z7155,Z2487,Z2487⟩⟩,⟨⟨(R u78 Z291 78),Z4308,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1137 7),Z5650,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6550 u28 28) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u117 Z2746 117),(R Z7356 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4586,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u91 Z1369 91),Z5750,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2044,(R Z6804 u116 116),Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R Z7591 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5249 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u27 27),Z5844,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2279,Z6900,Z2279,Z2279⟩,⟨Z3322,(R (R Z7754 u28 28) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z5530,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1761,Z6294,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7195,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4424,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5670,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1905 117),Z6650,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7428,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4619 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1390 91),Z5771,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2126 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z782 u14 14),Z5287,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1603,Z5954,Z1603,Z1603⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6983,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3382,Z7776,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),Z5569,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,Z6366,Z1803,Z1803⟩,⟨Z2613,(R Z7249 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4466,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5688,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1960,Z6741,Z1960,Z1960⟩,⟨(R u117 Z2852 117),(R Z7472 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z625,Z4667,Z625,Z625⟩,⟨Z1461,(R Z5796 u107 107),Z1461,Z1461⟩,⟨(R Z2188 u110 110),(R Z6867 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7677,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z5355,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1655 u128 128),Z6018,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2408,Z7047,Z2408,Z2408⟩,⟨Z3447,(R Z7818 u104 104),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5390,Z899,Z899⟩,⟨Z1723,Z6126,Z1723,Z1723⟩,⟨(R Z2450 u107 107),Z7124,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4266,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5617 u107 107),Z1118,Z1118⟩,⟨Z1832,Z6502,Z1832,Z1832⟩,⟨Z2668,(R (R Z7285 u104 104) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),Z4532,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5719 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7530 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4728,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 Z1541 126),Z5825,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u12 Z2251 12),Z6888,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3255,(R Z7737 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z5416,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,⟨(R (R Z2505 u104 104) u128 128),Z7160,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4386 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5655,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6566 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u117 Z2755 117),Z7364,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4596 u107 107),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u91 Z1374 91),(R Z5755 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2052,(R Z6813 u104 104),Z2052,Z2052⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7595 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z740 71),Z5255,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1584 91),Z5851,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2289 u107 107),Z6920,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3328,(R Z7758 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5543,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1765,(R Z6310 u28 28),Z1765,Z1765⟩,⟨Z2576,(R Z7200 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z329 71),(R Z4434 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,(R Z5674 u107 107),Z1191,Z1191⟩,⟨Z1919,(R Z6686 u104 104),Z1919,Z1919⟩,⟨(R u126 Z2813 126),(R Z7447 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4640,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1421 91),Z5776,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2151,(R Z6847 u28 28),Z2151,Z2151⟩,⟨Z3018,(R Z7646 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z799 78),Z5298,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5970,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2334,(R Z6997 u28 28),Z2334,Z2334⟩,⟨Z3388,(R Z7785 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4192,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5579,Z1076,Z1076⟩,⟨(R Z1816 u107 107),(R Z6394 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2623,(R Z7253 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),(R Z4480 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5693,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6745,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2856,Z7478,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z631 78),Z4684,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5802 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2202,Z6871,Z2202,Z2202⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7695 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z849 65),Z5360,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨Z2413,Z7062,Z2413,Z2413⟩,⟨Z3475,(R Z7826 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5395,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1730,Z6146,Z1730,Z1730⟩,⟨Z2454,(R (R Z7132 u28 28) u104 104),Z2454,Z2454⟩⟩,⟨⟨(R Z269 u14 14),Z4288,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1124,Z5626,Z1124,Z1124⟩,⟨Z1836,Z6518,Z1836,Z1836⟩,⟨Z2674,Z7294,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),(R Z4554 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5730,Z1322,Z1322⟩,⟨Z2031,Z6786,Z2031,Z2031⟩,⟨Z2908,(R Z7555 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5830,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u12 Z2255 12),Z6892,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7744 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),Z5519,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1753,Z6218,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z7167,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4403,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5660,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1876,Z6602,Z1876,Z1876⟩,⟨(R u117 Z2764 117),Z7385,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4609 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1378 91),(R Z5760 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2056,Z6823,Z2056,Z2056⟩,⟨(R u121 Z2953 121),(R Z7610 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5268 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1589,Z5856,Z1589,Z1589⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6949 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3357,(R Z7763 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5553 u107 107),Z1023,Z1023⟩,⟨Z1773,(R Z6330 u104 104),Z1773,Z1773⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7217 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),Z4450,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1205 u20 20),(R Z5679 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1931,(R Z6702 u116 116),Z1931,Z1931⟩,⟨Z2825,Z7455,Z2825,Z2825⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z4644,(R (R (R u12 Z570 12) u28 28) u140 140),(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨(R u91 Z1427 91),Z5786,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6857,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3029 57),Z7654,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z811,Z5312,Z811,Z811⟩,⟨Z1635,Z5986,Z1635,Z1635⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7022 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,(R Z7801 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨Z1088,Z5587,Z1088,Z1088⟩,⟨Z1820,Z6418,Z1820,Z1820⟩,⟨Z2651,Z7266,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z4492,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5699,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),Z6751,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2863 117),(R Z7502 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z651,Z4692,Z651,Z651⟩,⟨Z1487,(R Z5808 u107 107),Z1487,Z1487⟩,⟨(R Z2210 u171 171),(R Z6875 u104 104),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R Z3120 u128 128),Z7706,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z864,Z5371,Z864,Z864⟩,⟨(R u65 Z1689 65),Z6054,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z7076,Z2423,Z2423⟩,⟨Z3498,Z7831,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R (R Z7844 u104 104) u116 116),(R u1 Z4 1)⟩,⟨Z884,(R Z5382 u107 107),Z884,Z884⟩,⟨(R u65 Z1700 65),(R Z6082 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2431,Z7089,Z2431,Z2431⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1103,Z5593,Z1103,Z1103⟩,⟨Z1825,(R Z6442 u116 116),Z1825,Z1825⟩,⟨(R Z2660 u116 116),Z7275,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5707,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u7 Z1992 7),Z6758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,Z7519,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z689 78),Z4704,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u125 125),(R Z5816 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2244,(R Z6881 u116 116),Z2244,Z2244⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),Z7720,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,Z5403,Z915,Z915⟩,⟨Z1738,Z6170,Z1738,Z1738⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7146,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u78 Z288 78),Z4305,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1129,Z5641,Z1129,Z1129⟩,⟨Z1848,(R Z6538 u28 28),Z1848,Z1848⟩,⟨(R Z2689 u20 20),Z7337,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u12 Z454 12),Z4580,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1339,Z5741,Z1339,Z1339⟩,⟨Z2038,(R Z6791 u116 116),Z2038,Z2038⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7588 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z5245,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1563,Z5838,Z1563,Z1563⟩,⟨(R u12 Z2260 12),Z6897,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3318,(R Z7751 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),Z5526,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1758,Z6270,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z7189,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1900 117),Z6638,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7416,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4615 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1387 91),Z5767,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2115 121),(R Z6840 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7620,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z768,(R Z5279 u107 107),Z768,Z768⟩,⟨Z1595,Z5867,Z1595,Z1595⟩,⟨Z2313,(R Z6972 u28 28),Z2313,Z2313⟩,⟨Z3376,(R (R Z7768 u28 28) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1053 117),Z5561,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1792,Z6354,Z1792,Z1792⟩,⟨(R Z2610 u116 116),Z7232,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4462,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z5685,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6729 u116 116),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2849 u53 53),Z7465,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R Z620 u14 14),Z4664,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1438 84),(R Z5793 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2183 u110 110),(R Z6864 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7674,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z5352,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1646,Z6006,Z1646,Z1646⟩,⟨Z2404,(R Z7032 u116 116),Z2404,Z2404⟩,⟨Z3443,(R Z7813 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),(R Z5387 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z6110,Z1706,Z1706⟩,⟨Z2443,(R Z7108 u28 28),Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4260,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5608 u107 107),Z1109,Z1109⟩,⟨Z1829,(R Z6486 u116 116),Z1829,Z1829⟩,⟨(R Z2664 u116 116),Z7280,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4508,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5715,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1997 7),(R Z6762 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2885,(R Z7527 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4722,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 Z1535 126),Z5821,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2248,Z6885,Z2248,Z2248⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7730 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5410,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1743,Z6186,Z1743,Z1743⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7156 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z292,Z4312,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5652,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1866 u104 104),(R Z6554 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u117 Z2748 117),(R Z7358 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4590 u107 107),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),Z5752,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2046,(R Z6808 u28 28),Z2046,Z2046⟩,⟨(R u57 Z2945 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z733 71),Z5250,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1580 91),Z5845,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2280,(R Z6907 u28 28),Z2280,Z2280⟩,⟨Z3325,(R Z7755 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1013 84),Z5531,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1762,Z6298,Z1762,Z1762⟩,⟨Z2560,Z7196,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z4425,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5671,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 Z1909 117),(R Z6666 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7438,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4620 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1391 91),Z5772,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2128 121),(R Z6844 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7631,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z787 78),Z5289,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6986,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3384,(R Z7782 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1062 117),Z5570,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1813 u107 107),Z6370,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2619,(R Z7250 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5690,Z1222,Z1222⟩,⟨Z1969,Z6742,Z1969,Z1969⟩,⟨(R u117 Z2853 117),(R Z7474 u104 104),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u78 Z626 78),Z4668,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5797 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2194,Z6868,Z2194,Z2194⟩,⟨Z3071,(R Z7691 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1656 u128 128),(R Z6022 u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2409,Z7049,Z2409,Z2409⟩,⟨Z3449,(R Z7823 u104 104),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5391,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z6130 u28 28),Z1724,Z1724⟩,⟨Z2451,(R Z7128 u28 28),Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4268,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5619 u107 107),Z1119,Z1119⟩,⟨Z1833,Z6506,Z1833,Z1833⟩,⟨Z2669,Z7287,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),Z4535,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2021 71),Z6776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7533,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4729,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5826,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u12 Z2252 12),Z6889,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3256,(R Z7738 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5417,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1750,Z6206,Z1750,Z1750⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7162,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4392,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5656,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6578,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u117 Z2757 117),(R Z7375 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4598 u107 107),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u91 Z1375 91),(R Z5756 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2053,Z6814,Z2053,Z2053⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z742 71),Z5256,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1585 91),Z5852,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6926,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3351,(R (R Z7759 u28 28) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5549,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1766,Z6318,Z1766,Z1766⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7205 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),Z4438,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,(R Z5675 u107 107),Z1196,Z1196⟩,⟨Z1924,Z6690,Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z7449 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u12 Z559 12),Z4641,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5777,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6849,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3019 57),(R Z7648 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z800 78),Z5301,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5974,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2336,(R (R Z6999 u28 28) u116 116),Z2336,Z2336⟩,⟨Z3390,Z7786,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5584,Z1077,Z1077⟩,⟨(R Z1817 u107 107),Z6406,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2632,(R Z7254 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),Z4484,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z5695,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1975 u110 110),(R Z6746 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2859,Z7483,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z632 78),Z4685,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1475,(R Z5804 u107 107),Z1475,Z1475⟩,⟨Z2204,(R Z6872 u116 116),Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7696 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z854 65),Z5361,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z7071,Z2415,Z2415⟩,⟨Z3488,Z7827,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5396,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1731,(R Z6150 u104 104),Z1731,Z1731⟩,⟨Z2459,(R Z7133 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z270,Z4292,Z270,Z270⟩,⟨Z1125,Z5629,Z1125,Z1125⟩,⟨Z1837,Z6522,Z1837,Z1837⟩,⟨Z2677,Z7301,Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z4556 u107 107),Z436,Z436⟩,⟨Z1328,Z5731,Z1328,Z1328⟩,⟨Z2032,Z6787,Z2032,Z2032⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7568 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z5206,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z5831,Z1553,Z1553⟩,⟨Z2256,Z6893,Z2256,Z2256⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7745 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u84 Z998 84),Z5521,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1754,(R Z6226 u116 116),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7168 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4404,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5661,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1893,(R Z6610 u104 104),Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7386 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z493,(R Z4610 u107 107),Z493,Z493⟩,⟨(R u91 Z1379 91),Z5761,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2083,(R Z6827 u116 116),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z7612,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z749 71),Z5270,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1590 91),Z5860,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2294 u76 76),Z6953,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3359,(R (R Z7764 u28 28) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R Z5556 u107 107),Z1044,Z1044⟩,⟨Z1787,Z6334,Z1787,Z1787⟩,⟨Z2596,Z7221,Z2596,Z2596⟩⟩,⟨⟨Z334,Z4451,Z334,Z334⟩,⟨Z1206,Z5680,Z1206,Z1206⟩,⟨Z1937,(R Z6710 u116 116),Z1937,Z1937⟩,⟨Z2830,Z7458,Z2830,Z2830⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),Z4646,(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5788,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2164,(R Z6858 u104 104),Z2164,Z2164⟩,⟨(R u57 Z3030 57),Z7661,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z814 1),Z5332,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R Z5990 u28 28),Z1637,Z1637⟩,⟨(R (R Z2346 u110 110) u125 125),Z7023,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,(R Z7806 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4224,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5588,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1821,Z6422,Z1821,Z1821⟩,⟨Z2655,Z7268,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z4494,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5700,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u7 Z1984 7),Z6752,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2864 117),Z7506,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4698,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1490,(R Z5809 u107 107),Z1490,Z1490⟩,⟨(R Z2212 u171 171),(R (R Z6876 u104 104) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7712,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z869,(R Z5373 u107 107),Z869,Z869⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2425,Z7078,Z2425,Z2425⟩,⟨Z3500,(R Z7833 u104 104),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7846 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5383 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6086,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2435,(R Z7090 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4247,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5595,Z1105,Z1105⟩,⟨Z1826,Z6446,Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z7276 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4503,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5708 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u7 Z1993 7),(R Z6759 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,(R Z7524 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z690 78),Z4707,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1499 u125 125),Z5817,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2245,Z6882,Z2245,Z2245⟩,⟨Z3211,(R Z7721 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5405,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1739,Z6174,Z1739,Z1739⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7152,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R u7 Z1132 7),Z5642,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1853,(R Z6542 u28 28),Z1853,Z1853⟩,⟨(R Z2691 u20 20),(R Z7341 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u12 Z456 12),Z4582,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1340,Z5744,Z1340,Z1340⟩,⟨Z2041,Z6800,Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z7589 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z722 7),Z5247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u27 27),Z5841,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u12 Z2261 12),Z6898,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3319,(R (R Z7752 u28 28) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5527,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1759,Z6278,Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z7191,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4422,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1902,Z6642,Z1902,Z1902⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7417,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4616 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1388 91),Z5768,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2117 121),(R Z6841 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7621 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z776 12),(R Z5283 u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u91 Z1597 91),Z5868,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1054,Z5564,Z1054,Z1054⟩,⟨Z1794,Z6358,Z1794,Z1794⟩,⟨Z2611,Z7242,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z339 7),Z4463,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z5686,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1956,Z6737,Z1956,Z1956⟩,⟨Z2850,Z7470,Z2850,Z2850⟩⟩,⟨⟨(R Z621 u14 14),Z4665,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1447,(R Z5794 u107 107),Z1447,Z1447⟩,⟨(R Z2185 u110 110),Z6865,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3055 121),Z7675,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z825 1),Z5353,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1649,(R Z6010 u104 104),Z1649,Z1649⟩,⟨Z2406,Z7042,Z2406,Z2406⟩,⟨Z3445,(R Z7815 u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z894 84),(R Z5388 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R Z2448 u107 107),Z7112,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4262,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z5615,Z1112,Z1112⟩,⟨Z1830,(R Z6494 u28 28),Z1830,Z1830⟩,⟨Z2665,(R Z7281 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z4510,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5717 u107 107),Z1288,Z1288⟩,⟨(R u71 Z2016 71),Z6763,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7528 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4723,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5822,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u12 Z2249 12),Z6886,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7735 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5411,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7158 u104 104),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z293 78),Z4370,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1141 7),Z5653,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6558 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u117 Z2749 117),(R Z7359 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4592 u107 107),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1372 91),(R Z5753 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2047,Z6811,Z2047,Z2047⟩,⟨(R u57 Z2946 57),(R Z7593 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z736 71),Z5251,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1582,Z5846,Z1582,Z1582⟩,⟨Z2282,Z6911,Z2282,Z2282⟩,⟨Z3326,(R Z7756 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),Z5539,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,Z6302,Z1763,Z1763⟩,⟨Z2564,Z7198,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5672 u107 107),Z1182,Z1182⟩,⟨(R u117 Z1911 117),(R Z6674 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2809 126),(R Z7445 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4628,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1392 91),Z5773,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2131 u107 107),(R Z6845 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z788 78),Z5290,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1614,Z5962,Z1614,Z1614⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6995 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3385,Z7783,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),Z5571,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1814,(R Z6382 u104 104),Z1814,Z1814⟩,⟨Z2620,(R Z7251 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z4476,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5691,Z1223,Z1223⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6743 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2854 117),Z7476,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4670,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5799 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2196,(R Z6869 u104 104),Z2196,Z2196⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7692 u28 28) u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z845 65),Z5357,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1657 u128 128),Z6026,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2411,Z7050,Z2411,Z2411⟩,⟨Z3469,(R Z7824 u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5392,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨(R Z2452 u107 107),(R Z7130 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z247,Z4272,Z247,Z247⟩,⟨Z1121,(R Z5622 u107 107),Z1121,Z1121⟩,⟨Z1834,Z6510,Z1834,Z1834⟩,⟨Z2671,(R Z7288 u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),Z4544,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5724 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u71 Z2022 71),Z6782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7536,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z705,Z4730,Z705,Z705⟩,⟨(R u126 Z1544 126),Z5827,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,⟨Z3257,(R (R Z7739 u28 28) u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),Z5509,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1751,Z6210,Z1751,Z1751⟩,⟨Z2507,(R Z7163 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z4396,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5657,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1871,(R Z6582 u104 104),Z1871,Z1871⟩,⟨(R u117 Z2758 117),(R Z7383 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4602 u107 107),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1376 91),(R Z5758 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2054,(R Z6816 u116 116),Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z7599,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5259 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u91 Z1586 91),Z5854,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6934,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3352,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5551 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1770,Z6322,Z1770,Z1770⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7209,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4446,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5677 u107 107),Z1197,Z1197⟩,⟨Z1925,(R Z6694 u116 116),Z1925,Z1925⟩,⟨(R u126 Z2816 126),(R Z7450 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4642,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u91 Z1424 91),Z5780,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6850,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3020 57),(R Z7649 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z804,Z5305,Z804,Z804⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5978,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7000 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3413,(R Z7798 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4202,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5585,Z1079,Z1079⟩,⟨Z1818,(R Z6410 u28 28),Z1818,Z1818⟩,⟨(R Z2634 u179 179),(R (R Z7255 u28 28) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z363 71),Z4486,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5696,Z1232,Z1232⟩,⟨(R (R Z1976 u104 104) u110 110),Z6749,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2860,(R Z7491 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u78 Z635 78),Z4687,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1484,(R Z5805 u107 107),Z1484,Z1484⟩,⟨Z2206,Z6873,Z2206,Z2206⟩,⟨(R (R Z3118 u116 116) u128 128),Z7698,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z856 65),Z5362,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,(R Z7072 u28 28),Z2418,Z2418⟩,⟨Z3489,(R Z7828 u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3609,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5400,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z6154,Z1734,Z1734⟩,⟨Z2463,(R Z7134 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R Z271 u14 14),Z4295,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1126,Z5630,Z1126,Z1126⟩,⟨Z1838,(R Z6526 u116 116),Z1838,Z1838⟩,⟨Z2678,Z7314,Z2678,Z2678⟩⟩,⟨⟨Z440,Z4568,Z440,Z440⟩,⟨Z1336,Z5736,Z1336,Z1336⟩,⟨Z2033,(R Z6788 u104 104),Z2033,Z2033⟩,⟨(R (R Z2926 u116 116) u128 128),Z7572,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z5227,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1555,Z5835,Z1555,Z1555⟩,⟨(R u12 Z2257 12),Z6894,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5522,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1755,Z6230,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z7171,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4412,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5663 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1894 u53 53),Z6614,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7393 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4611 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u91 Z1384 91),Z5762,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7615,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z751 71),Z5275,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1591 91),Z5861,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2295,Z6956,Z2295,Z2295⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),(R Z5557 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1788,(R Z6342 u116 116),Z1788,Z1788⟩,⟨Z2605,Z7223,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z335 7),Z4452,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5681,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6713,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2831,Z7461,Z2831,Z2831⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z5789 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2166,Z6859,Z2166,Z2166⟩,⟨(R u57 Z3032 57),(R Z7665 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z817 1),Z5338,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z5994,Z1638,Z1638⟩,⟨(R Z2347 u125 125),Z7024,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,(R Z7808 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4232,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5590,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨Z2656,Z7272,Z2656,Z2656⟩⟩,⟨⟨(R Z386 u104 104),Z4495,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1268 121),Z5701,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1986 7),Z6753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2865 117),Z7509,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4699,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u125 125),(R Z5810 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2215 u171 171),Z6878,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨(R u126 Z3204 126),(R Z7716 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z871,Z5375,Z871,Z871⟩,⟨(R u65 Z1694 65),(R Z6062 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2426,Z7079,Z2426,Z2426⟩,⟨Z3501,(R Z7838 u116 116),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R Z7849 u116 116),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),(R Z5384 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R Z6094 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,(R Z7097 u28 28),Z2437,Z2437⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5596,Z1107,Z1107⟩,⟨Z1827,Z6450,Z1827,Z1827⟩,⟨(R Z2662 u116 116),(R Z7278 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4504,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5710,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u7 Z1995 7),Z6760,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,(R Z7525 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z692 78),Z4708,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1530 126),Z5818,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u12 Z2246 12),(R Z6883 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3231,Z7722,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z6178,Z1740,Z1740⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7153 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u78 Z290 78),Z4307,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1135 7),Z5645,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1859,(R Z6546 u28 28),Z1859,Z1859⟩,⟨(R Z2692 u20 20),Z7347,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z460,Z4584,Z460,Z460⟩,⟨(R u91 Z1368 91),Z5745,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2042,(R Z6801 u104 104),Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R Z7590 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u27 27),Z5842,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u12 Z2262 12),(R Z6899 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5529,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1760,(R Z6286 u116 116),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7192 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4423,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5669,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u117 Z1903 117),(R Z6646 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7420,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4618 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1389 91),Z5769,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2119 121),(R Z6842 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7624 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z777 12),(R Z5284 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u91 Z1598 91),Z5872,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6982 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3380,(R Z7774 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u117 Z1056 117),Z5565,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z6362 u28 28),Z1797,Z1797⟩,⟨(R Z2612 u116 116),(R Z7248 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z5687,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1957,(R Z6738 u28 28),Z1957,Z1957⟩,⟨(R Z2851 u53 53),Z7471,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z623 u14 14),Z4666,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1459,(R Z5795 u107 107),Z1459,Z1459⟩,⟨(R Z2187 u110 110),Z6866,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7676 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u1 Z827 1),(R Z5354 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1654 u128 128),Z6014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2407,(R Z7043 u28 28),Z2407,Z2407⟩,⟨Z3446,(R Z7817 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5389 u107 107),Z897,Z897⟩,⟨Z1718,Z6118,Z1718,Z1718⟩,⟨(R Z2449 u107 107),Z7122,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4264,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5616,Z1114,Z1114⟩,⟨Z1831,Z6498,Z1831,Z1831⟩,⟨Z2667,Z7282,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),(R Z4518 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5718 u107 107),Z1296,Z1296⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,(R (R Z7529 u28 28) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4724,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1539 126),Z5823,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,⟨Z3254,(R (R Z7736 u28 28) u104 104),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5415,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7159,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z296,Z4374,Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5654 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1868 u116 116),(R (R Z6562 u28 28) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2752 117),(R (R Z7360 u28 28) u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z476,(R Z4594 u107 107),Z476,Z476⟩,⟨(R u91 Z1373 91),(R Z5754 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2051,Z6812,Z2051,Z2051⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z739 71),Z5253,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1583,Z5850,Z1583,Z1583⟩,⟨Z2285,Z6917,Z2285,Z2285⟩,⟨Z3327,(R (R Z7757 u28 28) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5540,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1764,Z6306,Z1764,Z1764⟩,⟨Z2570,Z7199,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z328 71),Z4432,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R Z5673 u107 107),Z1184,Z1184⟩,⟨(R u117 Z1914 117),(R (R Z6682 u104 104) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z2812 126),(R Z7446 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4631,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1393 91),Z5774,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2136,(R (R Z6846 u28 28) u116 116),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7637,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z798 78),Z5296,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5966,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,(R (R Z6996 u28 28) u104 104),Z2332,Z2332⟩,⟨Z3386,Z7784,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5575,Z1070,Z1070⟩,⟨(R Z1815 u107 107),Z6386,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2622,(R (R Z7252 u28 28) u104 104),Z2622,Z2622⟩⟩,⟨⟨(R u7 Z344 7),(R Z4478 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5692,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6744,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2855 117),(R Z7477 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4675,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5800 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7693 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z847 65),Z5358,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1658 u128 128),Z6030,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2412,(R Z7051 u116 116),Z2412,Z2412⟩,⟨Z3472,(R (R Z7825 u104 104) u116 116),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5394,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,Z6142,Z1729,Z1729⟩,⟨(R Z2453 u107 107),(R Z7131 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4278 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1123,(R Z5623 u107 107),Z1123,Z1123⟩,⟨Z1835,(R Z6514 u104 104),Z1835,Z1835⟩,⟨Z2672,Z7291,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),Z4548,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5726,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2023 71),(R Z6783 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7552 u104 104),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z707 7),Z4732,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5829,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7742 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),Z5513,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1752,(R Z6214 u104 104),Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4400,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5658,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1873,(R Z6594 u116 116),Z1873,Z1873⟩,⟨(R u117 Z2761 117),Z7384,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z486,(R Z4603 u107 107),Z486,Z486⟩,⟨(R u91 Z1377 91),(R Z5759 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2055,Z6822,Z2055,Z2055⟩,⟨(R u121 Z2952 121),Z7606,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z746 71),Z5266,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1588,Z5855,Z1588,Z1588⟩,⟨(R (R Z2292 u76 76) u107 107),Z6940,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3353,(R (R Z7762 u28 28) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5552 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1771,Z6326,Z1771,Z1771⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7210 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),Z4448,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z5678 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1928,Z6698,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z564 12),Z4643,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5781,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6856,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u57 Z3021 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z809 u76 76),Z5310,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1634,Z5982,Z1634,Z1634⟩,⟨(R (R Z2344 u110 110) u125 125),Z7003,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4208,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,Z5586,Z1082,Z1082⟩,⟨Z1819,Z6414,Z1819,Z1819⟩,⟨(R Z2635 u179 179),Z7259,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z365 71),Z4490,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5697,Z1235,Z1235⟩,⟨Z1977,Z6750,Z1977,Z1977⟩,⟨(R u117 Z2862 117),Z7495,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z644,Z4688,Z644,Z644⟩,⟨Z1485,(R Z5806 u107 107),Z1485,Z1485⟩,⟨Z2207,(R Z6874 u104 104),Z2207,Z2207⟩,⟨(R (R Z3119 u116 116) u128 128),Z7699,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z859,Z5363,Z859,Z859⟩,⟨(R u1 Z1672 1),Z6050,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2420,Z7075,Z2420,Z2420⟩,⟨Z3491,(R Z7830 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5401,Z909,Z909⟩,⟨Z1735,(R Z6162 u116 116),Z1735,Z1735⟩,⟨Z2472,(R (R Z7135 u28 28) u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u78 Z284 78),Z4296,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1127,Z5631,Z1127,Z1127⟩,⟨(R Z1839 u164 164),Z6530,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2680,(R Z7322 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u12 Z443 12),Z4571,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1337,Z5738,Z1337,Z1337⟩,⟨Z2035,Z6789,Z2035,Z2035⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7578 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z5233,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,Z5836,Z1556,Z1556⟩,⟨(R u12 Z2258 12),Z6895,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3263 u125 125),(R (R Z7749 u28 28) u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z5523 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1756,Z6234,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7175,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4414,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5664,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1895 u53 53),(R Z6622 u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7405,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4612 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1385 91),Z5765,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7618 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z754,(R Z5277 u107 107),Z754,Z754⟩,⟨(R u91 Z1592 91),Z5862,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2308,(R Z6961 u28 28),Z2308,Z2308⟩,⟨Z3373,(R (R Z7766 u28 28) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),(R Z5558 u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1790,Z6346,Z1790,Z1790⟩,⟨(R Z2607 u116 116),Z7224,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4458,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1208 u20 20),Z5682,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6724,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2832,Z7462,Z2832,Z2832⟩⟩,⟨⟨Z615,Z4655,Z615,Z615⟩,⟨Z1433,(R Z5790 u107 107),Z1433,Z1433⟩,⟨Z2171,(R Z6861 u116 116),Z2171,Z2171⟩,⟨(R u121 Z3045 121),Z7667,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z819 1),Z5340,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨Z2401,(R Z7025 u116 116),Z2401,Z2401⟩,⟨Z3430,(R (R Z7810 u104 104) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4235,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5591,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1823,(R Z6430 u104 104),Z1823,Z1823⟩,⟨Z2658,(R Z7273 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z387,Z4496,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5705,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1987 7),(R Z6754 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2866 117),(R Z7512 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4702,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1496 u125 125),(R Z5814 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2242,(R Z6879 u116 116),Z2242,Z2242⟩,⟨(R u126 Z3206 126),(R Z7718 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z873,Z5380,Z873,Z873⟩,⟨(R u65 Z1695 65),Z6070,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,(R Z7080 u116 116),Z2429,Z2429⟩,⟨Z3503,Z7839,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37882 ok37882)
