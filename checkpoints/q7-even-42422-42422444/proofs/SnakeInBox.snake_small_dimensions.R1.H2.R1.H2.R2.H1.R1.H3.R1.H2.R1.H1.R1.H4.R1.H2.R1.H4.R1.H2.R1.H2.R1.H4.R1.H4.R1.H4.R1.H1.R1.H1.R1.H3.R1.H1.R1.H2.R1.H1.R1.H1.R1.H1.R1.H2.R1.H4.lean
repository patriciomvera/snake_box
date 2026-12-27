import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848891969896476) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 9150566939844758159404) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 15033172054) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 1130534363252768862) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 14630838362) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 128654940913716) (lf 11879686285) (lf 11879686285)) (node (lf 1053962173263995074) (lf 1130500272620437512) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076833871) (lf 972878683977744396) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147990675) (lf 9150485864056349065240) (lf 12147990675) (lf 12147990675)) (node (lf 12416622771) (lf 126456320278586) (lf 12416622771) (lf 12416622771)) (node (lf 14698569875) (lf 138001058578458) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 999903577189629984) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 8412670146501176623132) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 9150666034429723279432) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 51683154083866) (lf 138001058758704) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195163) (lf 999910180299456586) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 981883680853491723) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 8633895980591412068404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113812943986883) (lf 128657491050586) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504023753) (lf 101164196823048) (lf 15504023753) (lf 15504023753))) (node (node (lf 918828892453732493) (lf 16107044875) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433767) (lf 112162400469046) (lf 1433767) (lf 1433767)) (node (lf 15906480269) (lf 1130534357481406472) (lf 15906480269) (lf 15906480269)) (node (lf 925744) (lf 7969732112650693017622) (lf 925744) (lf 925744))) (node (node (lf 954862087250788484) (lf 1035911484024733720) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015642841239) (lf 12885606464) (lf 105015642841239) (lf 105015642841239)) (node (lf 4353854988144777773126) (lf 134702925594656) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 2056411) (lf 7969849213937586257956) (lf 2056411) (lf 2056411))) (node (node (lf 2214846487) (lf 8634112140179386712092) (lf 2214846487) (lf 2214846487)) (node (lf 35738289045536) (lf 123158993305676) (lf 35738289045536) (lf 35738289045536)) (node (lf 12913153249393756454942) (lf 134703329247300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178801))) (node (node (node (lf 1155205) (lf 981890277923356679) (lf 1155205) (lf 1155205)) (node (lf 12416589989) (lf 918833285802065972) (lf 12416589989) (lf 12416589989)) (node (lf 14564270279) (lf 8634112179761805312100) (lf 14564270279) (lf 14564270279)) (node (lf 1974473) (lf 7969786148149640167432) (lf 1974473) (lf 1974473))) (node (node (lf 1695903) (lf 9150359763266782461976) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 8634085132875273601078) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 1130514566540247052) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7305766419586253045782) (lf 811091) (lf 811091))) (node (node (lf 819742003801809030) (lf 125354526933016) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136902151184567) (lf 8633995070778330677320) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332377) (lf 134702523777060) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 18144022470681) (lf 8855256905078282829868) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033730115) (lf 1080980466318360660) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490649) (lf 1130514569895690302) (lf 141302345490649) (lf 141302345490649)) (lf 3260743))) (node (node (node (lf 13745036271621) (lf 1008922873824018516) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550791331) (lf 12080300084) (lf 12550791331) (lf 12550791331)) (node (lf 58829979639883) (lf 131957099724906) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117))) (node (node (lf 1204243) (lf 7527136356769936703512) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 105565599039546) (lf 3691405331) (lf 3691405331)) (node (lf 15101141137) (lf 1103486372377247766) (lf 15101141137) (lf 15101141137)) (node (lf 1859763) (lf 8191327230915257237530) (lf 1859763) (lf 1859763))) (node (node (lf 14563877001) (lf 8633895967397272535068) (lf 14563877001) (lf 14563877001)) (node (lf 4161232946) (lf 1117002666804428872) (lf 4161232946) (lf 4161232946)) (node (lf 136903762026649) (lf 138001058676774) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260685) (lf 8781623053369664536624) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 8633995055385167888428) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 8855473099850629562452) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 1103500669249847366) (lf 15772442819) (lf 15772442819)) (lf 3187075)))) (node (node (node (node (lf 286731) (lf 1053928083772227612) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 123156845821996) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1117019159478976598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 531485236082262086) (lf 675614713043927048) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 81000834017446539126980612) (lf 15033171975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167988804) (lf 1130507969201946632) (lf 5167988804) (lf 5167988804)) (node (lf 132507192090831) (lf 7969876222341210996748) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147990681) (lf 9150503878454858579992) (lf 12147990681) (lf 12147990681)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 48384216547396) (lf 1130514567479771162) (lf 48384216547396) (lf 48384216547396)) (node (lf 991350) (lf 999906875724562464) (lf 991350) (lf 991350))) (node (node (lf 981886983818403986) (lf 116558702215196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691372719) (lf 8265096220299510841420) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 1130511270421233712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7305793463174249873470) (lf 3211553) (lf 3211553)))) (node (node (node (lf 873787397950718084) (lf 12080021511) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12282355879) (lf 9150422829054728552500) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 9150612004428334268512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974503) (lf 909801896485847048) (lf 1974503) (lf 1974503))) (node (node (lf 385055) (lf 7822122132363240767512) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 8486457137089800208438) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 137998104789004) (lf 5302214727) (lf 5302214727)) (node (lf 17248952559) (lf 7969741119849947774998) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447000599) (lf 10201251864) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 8634085138372831739968) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 138001997414432) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 8191327236412815376420) (lf 2105589) (lf 2105589))) (node (node (lf 4228112411) (lf 9150666010240467468316) (lf 4228112411) (lf 4228112411)) (node (lf 4362469408) (lf 125358016593996) (lf 4362469408) (lf 4362469408)) (node (lf 123160269373646) (lf 138002266783818) (lf 123160269373646) (lf 123160269373646)) (lf 3309873))) (node (node (node (lf 1613957) (lf 109960223178824) (lf 1613957) (lf 1613957)) (node (lf 1351817) (lf 8633995059783214399540) (lf 1351817) (lf 1351817)) (node (lf 13490512009) (lf 8855491123045232099428) (lf 13490512009) (lf 13490512009)) (node (lf 61030076801099) (lf 891813890416492552) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 9150395792063801491480) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 8634103147273783115830) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893214409) (lf 1103512759985618956) (lf 13893214409) (lf 13893214409)) (node (lf 2023669) (lf 7969876227838769135638) (lf 2023669) (lf 2023669))) (node (node (lf 48930482233367) (lf 128653061865496) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526453) (lf 954873077937373256) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 1103489671851704356) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 8191327237512327004198) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777241) (lf 102266124582956) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 8855419056655101018196) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130525565012131902) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 1117009264881107028) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102266259734690) (lf 119858847760436) (lf 102266259734690) (lf 102266259734690)) (node (lf 120410416455883) (lf 1130480481410842632) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933))) (node (node (lf 1237139) (lf 8486367048604578218008) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 7822338323837052616762) (lf 12148170915) (lf 12148170915)) (node (lf 1080977173958426768) (lf 1130514567211335702) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007269) (lf 101166210138144) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 8412553052910864777244) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 8634085142770878251080) (lf 12819325107) (lf 12819325107)) (node (lf 136903761928345) (lf 1130511269750145062) (lf 136903761928345) (lf 136903761928345)) (node (lf 3211535) (lf 999903583229689918) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 8043735273822407524396) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 9150639019429028773972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 1103512763877933126) (lf 55531981545509) (lf 55531981545509)) (lf 900803497418096664)))) (node (node (node (node (lf 548899) (lf 94567060389932) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1117024657037197398) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7231799291609604079624) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 8043681236124437119030) (lf 4228259887) (lf 4228259887)) (node (lf 13758980293) (lf 1130512367248523272) (lf 13758980293) (lf 13758980293)) (node (lf 1080995317913796782) (lf 101165136347158) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295670937) (lf 8412670144302153367576) (lf 14295670937) (lf 14295670937)) (node (lf 65425170161703) (lf 9150503900445091135552) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368595) (lf 134701180551200) (lf 14564368595) (lf 14564368595)) (node (lf 141303956299993) (lf 999910174259494944) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2147721242) (lf 8412724189696705167388) (lf 2147721242) (lf 2147721242)) (node (lf 7084410014100092207262) (lf 116561923440716) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1126021967331803290) (lf 1130514568956166192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195173) (lf 8191246185913173721150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 9150449850652492824628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9150621011627589025888) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081637) (lf 7231862342004387381256) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187975) (lf 9150287705672744402968) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 116560447045686) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731143) (lf 1103478675124649996) (lf 7449731143) (lf 7449731143)) (node (lf 16175177905) (lf 8191147084731138834454) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517546408279848181766) (lf 8486511163792654336024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 125357211287616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 138003205521440) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018097) (lf 891813892429758502) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375858207) (lf 8412526040109193527340) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 9150639015030982262860) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269275294) (lf 138003608961118) (lf 123160269275294) (lf 123160269275294)) (lf 3350935))) (node (node (node (lf 188423) (lf 1053952273028038728) (lf 188423) (lf 188423)) (node (lf 1515657) (lf 8265096207105371308084) (lf 1515657) (lf 1515657)) (node (lf 14564270277) (lf 131956697071716) (lf 14564270277) (lf 14564270277)) (node (lf 7181451338) (lf 1071957875511640072) (lf 7181451338) (lf 7181451338))) (node (node (lf 3288473609) (lf 8264961083723387158552) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 8855473083357955145782) (lf 16174686353) (lf 16174686353)) (node (lf 16175079631) (lf 137998775877654) (lf 16175079631) (lf 16175079631)) (node (lf 2056439) (lf 8191246163922941165590) (lf 2056439) (lf 2056439))) (node (node (lf 48380659310600) (lf 8633850931400998748188) (lf 48380659310600) (lf 48380659310600)) (node (lf 16711622837) (lf 8855392028460266979400) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1103500666968145956) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211529) (lf 999900284157935664) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 7822320301741961707564) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 8634085149367948017748) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1130512371275055172) (lf 7181492323) (lf 7181492323)) (lf 3277145))) (node (node (node (lf 13490004101) (lf 123154362794070) (lf 13490004101) (lf 13490004101)) (node (lf 128655344124066) (lf 123157382692916) (lf 128655344124066) (lf 128655344124066)) (node (lf 129207314784459) (lf 1130488177992351752) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 101164465258508) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 7822320290746845429784) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 116560715481146) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130525562327777302) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 972874282441244704) (lf 8121147495) (lf 8121147495))) (node (node (lf 102815008792731) (lf 8412580074508629049372) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 8634103157169387765832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117012018828214424) (lf 1130514568285077542) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3326223) (lf 972885284000301124) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 136353669906516) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778552356) (lf 1103503968053215306) (lf 6778552356) (lf 6778552356)) (lf 1008889888475185176)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 131952938975276) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 828747002958528520) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1130522262853320712) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 972859988789952534) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295670917) (lf 9150539907251877609496) (lf 14295670917) (lf 14295670917)) (node (lf 531454995955236886) (lf 8412670166292385923136) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 52232775721031) (lf 134701985955872) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018041) (lf 891813892295540772) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361549) (lf 123155772080156) (lf 10537361549) (lf 10537361549)) (node (lf 864796144030826654) (lf 13690912844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1103512762401538096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 981886979388424203) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 8265042163909842763828) (lf 11879637129) (lf 11879637129)) (node (lf 48383411142724) (lf 128657893703776) (lf 48383411142724) (lf 48383411142724)) (node (lf 2040037) (lf 7969741112153366380552) (lf 2040037) (lf 2040037))) (node (node (lf 1302663) (lf 7822194189957278826520) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 1080963973643943990) (lf 11879702701) (lf 11879702701)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 17248952497) (lf 972878684648833046) (lf 17248952497) (lf 17248952497))) (node (node (lf 100615985488019) (lf 8486529178191163850776) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 128655746220096) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 1103473179177041956) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952513) (lf 1071957877524906022) (lf 17248952513) (lf 17248952513))) (node (node (lf 12819095703) (lf 7379517379178834346028) (lf 12819095703) (lf 12819095703)) (node (lf 140750441922736) (lf 1008922871206690900) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510329944) (lf 1130511271360757822) (lf 6510329944) (lf 6510329944)) (lf 3342661))) (node (node (node (lf 1237127) (lf 13690830859) (lf 1237127) (lf 1237127)) (node (lf 15772016813) (lf 1008905279020646452) (lf 15772016813) (lf 15772016813)) (node (lf 1646729) (lf 128658296356966) (lf 1646729) (lf 1646729)) (node (lf 16040943819) (lf 8191210127429340741640) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187981) (lf 9150404799263056248856) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 131953610063926) (lf 3959857203) (lf 3959857203)) (node (lf 16175079629) (lf 1103478675795738646) (lf 16175079629) (lf 16175079629)) (node (lf 2056419) (lf 882806692369694746) (lf 2056419) (lf 2056419))) (node (node (lf 101715094462601) (lf 8855247889082935050268) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 1008916274136924232) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7969876242132420296752) (lf 3326217) (lf 3326217))) (node (node (lf 87046201075363972919787536) (lf 9150485875051465343020) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 136348502523990) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3221594124) (lf 125356405981236) (lf 3221594124) (lf 3221594124)) (node (lf 129207314768067) (lf 1130493675550572552) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929871) (lf 7453232280287582666764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 8412616101106624823320) (lf 14161240211) (lf 14161240211)) (node (lf 3557179428) (lf 119859250413626) (lf 3557179428) (lf 3557179428)) (node (lf 14698586323) (lf 1103473178505953306) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 118759604551712) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073885339) (lf 8043681221830785957916) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 8634112164368642523208) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905947) (lf 1130525563401519142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 972886383511928902) (lf 3277079) (lf 3277079))) (node (node (lf 10773132750418740527108) (lf 1080958476085805100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 1035951066443415638) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1103503968992739416) (lf 15369543845) (lf 15369543845)) (lf 10201653272))))) (node (node (node (node (node (lf 155653) (lf 954848888546885643) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1080989262411497558) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780391) (lf 630578716770140168) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 42334217805837) (lf 14630469643) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 131953475846196) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173398212802) (lf 134702523547656) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030076833839) (lf 999900281742016524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295474323) (lf 109961363914776) (lf 14295474323) (lf 14295474323)) (node (lf 12148170917) (lf 9150639005135377612858) (lf 12148170917) (lf 12148170917)) (node (lf 981901281160872082) (lf 1130507970409906202) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136356019617974) (lf 891820483057057824) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 837756402579759250) (lf 8634031075386093895708) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691405495) (lf 131954818023496) (lf 106115691405495) (lf 106115691405495)) (node (lf 50033282596890) (lf 1103486374122078256) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244315) (lf 999917876880851032) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 1026919677798285323) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 9150404814656219037748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 131956025983066) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892581) (lf 855758700152094728) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453707908) (lf 16643981319) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564847) (lf 954863182332723254) (lf 1564847) (lf 1564847)) (node (lf 130305886822541) (lf 1130485979237498892) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952559) (lf 828753600967917590) (lf 17248952559) (lf 17248952559))) (node (node (lf 954862087519223940) (lf 1053925882802651160) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 100617327796375) (lf 8855419045659984740416) (lf 100617327796375) (lf 100617327796375)) (node (lf 4353854988144777773078) (lf 138001460477984) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 2056379) (lf 8781505953182282924068) (lf 2056379) (lf 2056379))) (node (node (lf 4228128799) (lf 126454307012636) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 8634103159368411021388) (lf 4362584112) (lf 4362584112)) (node (lf 12913148743045081579550) (lf 134703463465030) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 8265060178308352278580) (lf 11879620745) (lf 11879620745)) (node (lf 1646791) (lf 8855473108646722584676) (lf 1646791) (lf 1646791)) (node (lf 2040009) (lf 8191147077034557440008) (lf 2040009) (lf 2040009))) (node (node (lf 1695919) (lf 94568200896536) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 9150593966940080570422) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 1103500665357533196) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 9150620972045170425880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639129) (lf 8855355999663247949896) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 138001058660388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 7969876236634862157862) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 9150404810258172526636) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033746499) (lf 1117009263874195540) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 1103500668712976446) (lf 17248821471) (lf 17248821471)) (lf 3293511))) (node (node (node (lf 40133852209157) (lf 1026937272333533268) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772016803) (lf 8265123228703135580212) (lf 15772016803) (lf 15772016803)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 7969885227341442498568) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812127763) (lf 7822284261949826400280) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 8412616119798322495546) (lf 3959840803) (lf 3959840803)) (node (lf 16175079569) (lf 1130507970141470742) (lf 16175079569) (lf 16175079569)) (node (lf 1728691) (lf 792723697592205344) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 9150404801462079504412) (lf 14564139161) (lf 14564139161)) (node (lf 34088820293658) (lf 13422477384) (lf 34088820293658) (lf 34088820293658)) (node (lf 136904298930377) (lf 1103486373450989606) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293453) (lf 882809992917844030) (lf 3293453) (lf 3293453))) (node (node (lf 6644097059) (lf 9150503889449974857772) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 9150621005030519259220) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 1130522267014070342) (lf 15772442787) (lf 15772442787)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 8634103141776224976940) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 15435874390) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 531485236082262054) (lf 6493929528659879837704) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 81000834017453136398098442) (lf 15033171979) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 7379562420672666271798) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5167988748) (lf 1103489669972656136) (lf 5167988748) (lf 5167988748)) (node (lf 131407411994831) (lf 8191327223218675843084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295474329) (lf 112160387203096) (lf 14295474329) (lf 14295474329)) (node (lf 34638307680295) (lf 9150485886046581620800) (lf 34638307680295) (lf 34638307680295)) (node (lf 5906276434) (lf 1130522264061280282) (lf 5906276434) (lf 5906276434)) (node (lf 8121139288) (lf 972886377069330464) (lf 8121139288) (lf 8121139288))) (node (node (lf 981886983952621714) (lf 1053928081825906716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691372703) (lf 8634031101774372962380) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1103490772168654896) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7969876249829001691198) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 102266661453876) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177416278150) (lf 125359358771296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16711999689) (lf 972852292208558088) (lf 16711999689) (lf 16711999689))) (node (node (lf 647199) (lf 8043483061248158040088) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 8634031089679745056822) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 16175194289) (lf 7231916392896497319958) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447049751) (lf 9150566928849641881624) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9150593972437638709312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 134703730999328) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 828759099599880230) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 8634112166567665778764) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 134704671424600) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 1008916276754251848) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 9150503893848021368884) (lf 12416589961) (lf 12416589961)) (node (lf 14564270277) (lf 9150639028225121796196) (lf 14564270277) (lf 14564270277)) (node (lf 60480320979018) (lf 909828288926007304) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 2214731789) (lf 98966247473176) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 8855464076158700388406) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101190349) (lf 1130534357749841932) (lf 15101190349) (lf 15101190349)) (node (lf 2007267) (lf 8191237156723686408214) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346057) (lf 9150666008041444212760) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 8265096218100487585864) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 1103490771363348516) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 882806693846089776) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 9150449846254446313516) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 119860995244116) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103512763341062206) (lf 6913040483) (lf 6913040483)) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 14228185172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128654538801314) (lf 8412724202890844700724) (lf 128654538801314) (lf 128654538801314)) (node (lf 129206509478091) (lf 1103464381204840456) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177901) (lf 7231799293808627335180) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269907) (lf 9150449835259330035736) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 9150503897146556252218) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069697327248) (lf 1103500666028621846) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2007253) (lf 882796790993436704) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 8633913981795782049820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 9150593976835685220424) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554312) (lf 1103490771497566246) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 1071961177267748926) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 8265096202707324796972) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 128657088397396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778798148) (lf 1130534361642156102) (lf 6778798148) (lf 6778798148)) (lf 954846692946640920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883591462956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 9150638997438796218412) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151028807) (lf 16107044950) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 7305586267904576503816) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 15301640203) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8412616117599299239990) (lf 7449485359) (lf 7449485359)) (node (lf 15906480331) (lf 1103492968507588616) (lf 15906480331) (lf 15906480331)) (node (lf 8855513644349823500462) (lf 855766396733489174) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147990661) (lf 8486457120597125791768) (lf 12147990661) (lf 12147990661)) (node (lf 65425170161687) (lf 112163071557696) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295916741) (lf 137999715434528) (lf 14295916741) (lf 14295916741)) (node (lf 16712130777) (lf 999917870841004064) (lf 16712130777) (lf 16712130777))) (node (node (lf 17594132414476) (lf 8486511165991677591580) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144299327662) (lf 1008918473160179788) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1126020317460381850) (lf 1103500667773452336) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227941) (lf 8191327250706466537534) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 100064618528822) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 105565196386356) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 126458870415456) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175112393) (lf 7969732104954111623176) (lf 16175112393) (lf 16175112393))) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1008906378532274230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1130500272888872972) (lf 7449862223) (lf 7449862223)) (node (lf 2105585) (lf 855785094336987158) (lf 2105585) (lf 2105585))) (node (node (lf 84023517546408279781031942) (lf 8634085116382599184408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 9150620994035402981440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 134705073340448) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 909828290939273254) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 8633886968994110799916) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272048) (lf 128656551526476) (lf 106115624272048) (lf 106115624272048)) (node (lf 122610177917086) (lf 134706147819630) (lf 122610177917086) (lf 122610177917086)) (lf 3178821))) (node (node (node (lf 319495) (lf 1117002667811340360) (lf 319495) (lf 319495)) (node (lf 828759099600830600) (lf 8634031088580233429044) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 136354743648356) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 7231979435594699227144) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288604689) (lf 8412535036313332006936) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101173961) (lf 1103472078725873686) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 8191327228716233981974) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 94568469331996) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 103972048106303450790821912) (lf 1103503965503078436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 7231979457584931782704) (lf 3227913) (lf 3227913))) (node (node (lf 87045020344130017658339344) (lf 900814489246040108) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 8855446078252865290324) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779)) (lf 3342681))) (node (node (node (lf 10268844169) (lf 123151745466379) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 134699301470216) (lf 120410416439491) (lf 120410416439491)) (node (lf 8855504637150434525356) (lf 972854491231813644) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 900803494129762328) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1026922976333447226) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1130534358420930582) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 104465953177632) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 8486367050803601473564) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8855464086054305038408) (lf 1564735) (lf 1564735)) (node (lf 1117015867454455960) (lf 1103500667102363686) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3162391) (lf 999906881764573252) (lf 3162391) (lf 3162391))) (node (node (lf 29140078338053) (lf 116559775957036) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311491) (lf 1117012562409111638) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 1130525565817438282) (lf 15369789637) (lf 15369789637)) (lf 1026904286984699928)))) (node (node (node (node (lf 1597573) (lf 864790093561856052) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 136350985551916) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 9150621008329054142554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 7305604282303086018568) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 774704907479523460) (lf 1117021359509012586) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450159) (lf 8486421108292781178934) (lf 1450159) (lf 1450159)) (node (lf 130305886871693) (lf 1103503963624030216) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 999881586956828694) (lf 1974385) (lf 1974385))) (node (node (lf 810733705035399300) (lf 116558433779736) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105015777091751) (lf 9150539929242110165056) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 138000520839200) (lf 52232775720983) (lf 52232775720983)) (node (lf 16711884985) (lf 972878685588357156) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537353356) (lf 8634103132980131954716) (lf 10537353356) (lf 10537353356)) (node (lf 860289795624386718) (lf 9150566957436944203852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690001999) (lf 1130534360165761072) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 12482723851) (lf 1122437) (lf 1122437)) (node (lf 1450151) (lf 8633977045384704884788) (lf 1450151) (lf 1450151)) (node (lf 48383411126280) (lf 9150666047623862812768) (lf 48383411126280) (lf 48383411126280)) (node (lf 1876169) (lf 828759097586614280) (lf 1876169) (lf 1876169))) (node (node (lf 1433735) (lf 774702704563159064) (lf 1433735) (lf 1433735)) (node (lf 132503030849709) (lf 1116992771199778870) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958095) (lf 1103489670241091596) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 999900282413105174) (lf 974947) (lf 974947))) (node (node (lf 6715326495144419672198) (lf 8634103130781108699160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297269) (lf 9150666030031676768320) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 1130494776941264932) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248821441) (lf 7231979452087373643814) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579351) (lf 8043600165833586163756) (lf 14966579351) (lf 14966579351)) (node (lf 140750441873584) (lf 1026937269984608340) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332622901280) (lf 1103490773108179006) (lf 53332622901280) (lf 53332622901280)) (lf 3162439))) (node (node (node (lf 1368199) (lf 116557292945492) (lf 1368199) (lf 1368199)) (node (lf 12550774947) (lf 1053941275965440052) (lf 12550774947) (lf 12550774947)) (node (lf 14564270217) (lf 131956831289446) (lf 14564270217) (lf 14564270217)) (node (lf 15772442827) (lf 8781505937789120135176) (lf 15772442827) (lf 15772442827))) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (node (lf 15101173905) (lf 1130500273559961622) (lf 15101173905) (lf 15101173905)) (node (lf 2056403) (lf 891813891624452122) (lf 2056403) (lf 2056403))) (node (node (lf 119307280507017) (lf 9150395794262824747036) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150449853405433594008) (lf 1026930672914841672) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123709622493337) (lf 1103478676869480486) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 7969885249331675054128) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972785569808) (lf 109962706092076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55530505150531) (lf 9150611997831264501844) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772475619) (lf 1130534361507938372) (lf 15772475619) (lf 15772475619)) (lf 3285391))) (node (node (node (lf 106507) (lf 1106006) (lf 106507) (lf 106507)) (node (lf 3020193804) (lf 8855473082258443518004) (lf 3020193804) (lf 3020193804)) (node (lf 981897982156300482) (lf 1103473177297993736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929839) (lf 855785093665898508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10537345171) (lf 8486403077401597247512) (lf 10537345171) (lf 10537345171)) (node (lf 434226) (lf 123157785346106) (lf 434226) (lf 434226)) (node (lf 14295916739) (lf 1130494776270176282) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 122058139484192) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008776339) (lf 9150485866255372320796) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 126457259802696) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 1103512761730449446) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 999907981276201030) (lf 3293463) (lf 3293463))) (node (node (lf 10773348923200854310916) (lf 1116987273641639980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 1053965465221333078) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1103512765085892696) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 774704900767711243))))) (node (node (node (node (node (lf 286725) (lf 1008892087498440732) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 8634085127377715462188) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1117018059967332438) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 828739306377019400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 1035951068658057312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218125) (lf 136351522422836) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 138001058430984) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 7969849200743446724620) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295670931) (lf 7822338305145354944536) (lf 14295670931) (lf 14295670931)) (node (lf 12416622757) (lf 128655343566906) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1130511268944838682) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 909834881834975264) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 8855392004271011168284) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691405487) (lf 136352864600136) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066955) (lf 1130507971886301232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 1071975470918910040) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 1053941275965161483) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 100067638165556) (lf 12282290339) (lf 12282290339)) (node (lf 927851487757353094) (lf 136354072559706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712081639) (lf 882780298318970888) (lf 16712081639) (lf 16712081639))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 1958063) (lf 8265096208204882935862) (lf 1958063) (lf 1958063)) (node (lf 1062962225558880396) (lf 1130488178260787212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974511) (lf 7231871356900223533078) (lf 1974511) (lf 1974511))) (node (node (lf 954862087519273092) (lf 1080947480969527320) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015642742935) (lf 119859653066816) (lf 105015642742935) (lf 105015642742935)) (node (lf 4353827965996922093590) (lf 134703328296992) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 2105595) (lf 7969876235535350530084) (lf 2105595) (lf 2105595))) (node (node (lf 6375612447) (lf 9150638988642703196188) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 8855464088253328293964) (lf 4362584096) (lf 4362584096)) (node (lf 123710025195727) (lf 138001998348358) (lf 123710025195727) (lf 123710025195727)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 8412634130898297126964) (lf 1450149) (lf 1450149)) (node (lf 13490512009) (lf 9150621013826612281444) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 855785093397463048) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 927837191354318982) (lf 7379508360984463310872) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686381) (lf 123157516910646) (lf 16174686381) (lf 16174686381)) (node (lf 16040714439) (lf 1103503963892465676) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8191210135125922136086) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 9150503904843137646664) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 1103486373316771876) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 7969885243834116915238) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749209) (lf 100067101294636) (lf 35736342749209) (lf 35736342749209)) (node (lf 13356277955) (lf 14227783764) (lf 13356277955) (lf 13356277955)) (node (lf 17248821465) (lf 1130522266477199422) (lf 17248821465) (lf 17248821465)) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 1035944471588290644) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115119) (lf 8634058110177997701172) (lf 15772115119) (lf 15772115119)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 8191246156226359771144) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 864774697110732824) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 9150485882748046737466) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069697327304) (lf 1103490770423824406) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9224480056518695862450) (lf 972867685371379744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878684850667656) (lf 100066027552796) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4161232922) (lf 8855419050058031251528) (lf 4161232922) (lf 4161232922)) (node (lf 123709622395033) (lf 1130507971215212582) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326221) (lf 891817192172601406) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 112161729380396) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 1103503967784779846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9060401163)))) (node (node (node (node (lf 286739) (lf 900814492534374444) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 9150611975841031946284) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 1117021358502264918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911075) (lf 828744803935240200) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293082253) (lf 1117018060974129252) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 105565330604086) (lf 1433647) (lf 1433647)) (node (lf 42336164282380) (lf 1130511267736879112) (lf 42336164282380) (lf 42336164282380)) (node (lf 131407411994799) (lf 828747003898052630) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12147957893) (lf 954846689658306584) (lf 12147957893) (lf 12147957893)) (node (lf 34638307680279) (lf 109964048269376) (lf 34638307680279) (lf 34638307680279)) (node (lf 5704925252) (lf 1130525562596212762) (lf 5704925252) (lf 5704925252)) (node (lf 991320) (lf 999907975236206624) (lf 991320) (lf 991320))) (node (node (lf 1286173) (lf 1116978477548617756) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 8855392030659290234956) (lf 105015911309487) (lf 105015911309487)) (node (lf 1126021967331868874) (lf 1130512369932877872) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 8191237178713918963774) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 12080021515) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 7527136372163099492404) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 8634112177562782056544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040039) (lf 999873890375434248) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 8412417942723020161048) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 8855392018564662329398) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 1974509) (lf 7305703369191469744150) (lf 1974509) (lf 1974509))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 123158187999296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 138002265882656) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 855785095410728998) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 7084360466799689891884) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 9150621000632472748108) (lf 141300197744825) (lf 141300197744825)) (node (lf 123160269373598) (lf 138003206307928) (lf 123160269373598) (lf 123160269373598)) (lf 3277119))) (node (node (node (lf 1105927) (lf 1026930675263766600) (lf 1105927) (lf 1105927)) (node (lf 1515697) (lf 112162266251316) (lf 1515697) (lf 1515697)) (node (lf 1646789) (lf 128658162139236) (lf 1646789) (lf 1646789)) (node (lf 7382851682) (lf 972878683709308936) (lf 7382851682) (lf 7382851682))) (node (node (lf 3288473613) (lf 7084369463003828371480) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 9150611981338590085174) (lf 12953460881) (lf 12953460881)) (node (lf 16174932173) (lf 1130488178931875862) (lf 16174932173) (lf 16174932173)) (node (lf 2007251) (lf 7453376400973216923670) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 131951596797976) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184565) (lf 8412670170690432434248) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526963769369) (lf 1103492970386636836) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 35736342700049) (lf 105564659515436) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1130534361105285182) (lf 7181475939) (lf 7181475939)) (lf 3293515))) (node (node (node (lf 9740205143286557491204) (lf 119855827861590) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128655344124076) (lf 8634085131775761973300) (lf 128655344124076) (lf 128655344124076)) (node (lf 120410282221763) (lf 1130485978969063432) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 7969669056758351577100) (lf 15906676941) (lf 15906676941))) (node (node (lf 1466515) (lf 105563317338136) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 8412670162993851039802) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069697294480) (lf 1130522263792844822) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2007221) (lf 999890383049900064) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 102265050841116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 123158724870216) (lf 12819325083) (lf 12819325083)) (node (lf 1008925627771322520) (lf 1130512369261789222) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260687) (lf 891820490707484740) (lf 3260687) (lf 3260687))) (node (node (lf 1466531) (lf 8634031084182186917932) (lf 1466531) (lf 1466531)) (node (lf 112713432342723) (lf 9150666041026793046100) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778798116) (lf 1103500669518282826) (lf 6778798116) (lf 6778798116)) (lf 83571944112152)))) (node (node (node (node (lf 1106053) (lf 1053936877918584843) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 128654404042796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 16643981398) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 7969669054559328321544) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 1117019160485757030) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 8633977046484216512566) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 1130514566271811592) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317913600174) (lf 882787994900365334) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295474309) (lf 8634031073187070640152) (lf 14295474309) (lf 14295474309)) (node (lf 65424633159703) (lf 954868679890862144) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 134701314785312) (lf 14564368581) (lf 14564368581)) (node (lf 16712130745) (lf 828753601907441700) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946370060) (lf 8634085118581622439964) (lf 1946370060) (lf 1946370060)) (node (lf 864796144299327646) (lf 1080976068271849548) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956382669815962) (lf 1103503966308384816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 8781623061066245931070) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 1116992772206690358) (lf 4630618117) (lf 4630618117)) (node (lf 1368229) (lf 7822320306140008218676) (lf 1368229) (lf 1368229)) (node (lf 48933166964745) (lf 8855491120846208843872) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974501) (lf 828753600028393480) (lf 1974501) (lf 1974501))) (node (node (lf 1433745) (lf 6715389545532692463640) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 1026920777310191670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695947) (lf 134702523580428) (lf 1695947) (lf 1695947)) (node (lf 17248952497) (lf 882806692101259286) (lf 17248952497) (lf 17248952497))) (node (node (lf 100615582834835) (lf 9150593950447406153752) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 126456722931776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 138003608223776) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018049) (lf 972878685722574886) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 9150395803058917769260) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119024) (lf 9150666036628746534988) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1843297) (lf 138004682702958) (lf 1843297) (lf 1843297)) (lf 3195205))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (node (lf 11745468579) (lf 9150539922645040398388) (lf 11745468579) (lf 11745468579)) (node (lf 1777865) (lf 8855491124144743727206) (lf 1777865) (lf 1777865)) (node (lf 15906726115) (lf 7305766411889671651336) (lf 15906726115) (lf 15906726115))) (node (node (lf 9731940489) (lf 8633895965198249279512) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 9150639002936354357302) (lf 1466419) (lf 1466419)) (node (lf 16174915785) (lf 1103473178237517846) (lf 16174915785) (lf 16174915785)) (node (lf 2023635) (lf 999883785980084250) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 8412526031313100505116) (lf 12416393367) (lf 12416393367)) (node (lf 16711688377) (lf 116561655005256) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584074776) (lf 1130525563267301412) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260681) (lf 7969849220534656024624) (lf 3260681) (lf 3260681))) (node (node (lf 87046200935750735069642768) (lf 8265042159511796252716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 1103503967650562116) (lf 15772459235) (lf 15772459235)) (lf 3211615))) (node (node (node (lf 13490069641) (lf 126452897726550) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 8634103146174271488052) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509461699) (lf 137997836353544) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 999876089398689804) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 8043681219631762702360) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1116994970223034426) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 137999044313114) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 107764488110112) (lf 8121147447) (lf 8121147447))) (node (node (lf 102814874558611) (lf 9150449837458353291292) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 9150611991234194735176) (lf 35738356244535) (lf 35738356244535)) (node (lf 9150593986187708924056) (lf 1130522264866586662) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3211543) (lf 1071964475802632260) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 981879282807259180) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 14630469718) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 1103512764146368586) (lf 15906676933) (lf 15906676933)) (lf 1053925884748972056)))) (node (node (node (node (lf 1204359) (lf 900818890580885556) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 7379517383576880857140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821732469624815622) (lf 126458467762266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7969687068957837836296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918820095555379332) (lf 15704580202) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819243183) (lf 8855355989767643299894) (lf 12819243183) (lf 12819243183)) (node (lf 15906480325) (lf 1130525561388253192) (lf 15906480325) (lf 15906480325)) (node (lf 925806) (lf 7231862349700968775702) (lf 925806) (lf 925806))) (node (node (lf 954848893111255172) (lf 1008889885857857560) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091735) (lf 116561118134336) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 16443179040) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812229816) (lf 999900283352629284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 9150611967044938924060) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8634085144969901506636) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 134702926594110) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 8191327255104513048646) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 954868683179196480) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 9150485879449511854132) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 131956428636256) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 7231916385199915925512) (lf 16712081609) (lf 16712081609))) (node (node (lf 1695879) (lf 8264916047727113371672) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 12214517814) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 1103490769752735756) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 1071957876451164182) (lf 974931) (lf 974931))) (node (node (lf 711652314142883974) (lf 8855464059666025971736) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1103478676735262756) (lf 53332287332425) (lf 53332287332425)) (node (lf 1157561459784024256) (lf 7969849215037097885734) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14966841503) (lf 8264961094718503436332) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1035944469373567060) (lf 1597507) (lf 1597507)) (node (lf 6510280736) (lf 1130512370872401982) (lf 6510280736) (lf 6510280736)) (lf 3211591))) (node (node (node (lf 1630343) (lf 116554004594699) (lf 1630343) (lf 1630343)) (node (lf 15772000419) (lf 1080962874132316212) (lf 15772000419) (lf 15772000419)) (node (lf 1663051) (lf 136354877866086) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498250) (lf 7969876220142187741192) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187977) (lf 9150422813661565763608) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 7379562422871689527354) (lf 3557187603) (lf 3557187603)) (node (lf 16174915729) (lf 134702523662358) (lf 16174915729) (lf 16174915729)) (node (lf 2056371) (lf 972878684917268506) (lf 2056371) (lf 2056371))) (node (node (lf 119309428007063) (lf 98966515908636) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 1053952271081717832) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 1130500274633703462) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195149) (lf 8191246178216592326704) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 918828887755554860) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 125358553464916) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 1103492972668338246) (lf 15504007363) (lf 15504007363)) (lf 3309935))) (node (node (node (lf 221195) (lf 704523) (lf 221195) (lf 221195)) (node (lf 26391299260428) (lf 126455917625396) (lf 26391299260428) (lf 26391299260428)) (node (lf 1053955576194228418) (lf 1130494775062216712) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856897103) (lf 882806691430170636) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147957907) (lf 8633977029991542095896) (lf 12147957907) (lf 12147957907)) (node (lf 3557179428) (lf 9150611983537613340730) (lf 3557179428) (lf 3557179428)) (node (lf 14295916691) (lf 1103478676064174106) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 130854232637472) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 8633995046589074866204) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417495893935505438) (lf 9150639012831959007304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 50033349713947) (lf 1130534359494672422) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326231) (lf 1071965575314260038) (lf 3326231) (lf 3326231))) (node (node (lf 11611185315) (lf 11543429164) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853765) (lf 1080987063388209238) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1130534362850115672) (lf 1892455) (lf 1892455)) (lf 810733703893778460))))) (node (node (node (node (node (lf 548869) (lf 1026906486007955484) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 9150593961442522431532) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 15301640278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427854647335) (lf 7969624018563054534664) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 1117015861950873696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1103486371437723656) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 8191210129628363997196) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537345157) (lf 8412634115505134338072) (lf 10537345157) (lf 10537345157)) (node (lf 1098979476296319140) (lf 131953878499386) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369477) (lf 1130512368456482842) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121139288) (lf 972885277557686304) (lf 8121139288) (lf 8121139288))) (node (node (lf 981886983952629915) (lf 9150539909450900865052) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691405471) (lf 954875276960628812) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 1071978769453793374) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 8412553066105004310580) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 8634103170363527299168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128777) (lf 891787497707929608) (lf 16175128777) (lf 16175128777))) (node (node (lf 385035) (lf 16643981323) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 8412670160794827784246) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 134699569905676) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 7305658333195195957270) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 1116976278525362200) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8412724209487914467392) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 134703462531104) (lf 1777753) (lf 1777753)) (node (lf 2056429) (lf 7969885242734605287460) (lf 2056429) (lf 2056429))) (node (node (lf 2080595991) (lf 128653330300956) (lf 2080595991) (lf 2080595991)) (node (lf 35738289045536) (lf 9150611993433217990732) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025195679) (lf 134703731900490) (lf 123710025195679) (lf 123710025195679)) (lf 3260721))) (node (node (node (lf 1351813) (lf 12885426187) (lf 1351813) (lf 1351813)) (node (lf 1515685) (lf 8486421107193269551156) (lf 1515685) (lf 1515685)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 810731501582188568) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 8486529194683838267446) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 1130525561656688652) (lf 16040845519) (lf 16040845519)) (node (lf 64877763379250) (lf 7305793441184017317910) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 18143619768329) (lf 9150638986443679940632) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297241) (lf 112163608428616) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865689) (lf 1130507971080994852) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 8191246172719034187814) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732825) (lf 9150422824656682041388) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 8486484175180238897236) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668568) (lf 1103503967247908926) (lf 140752589668568) (lf 140752589668568)) (lf 3162443))) (node (node (node (lf 9739988966106397196292) (lf 1053958870097805396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772115107) (lf 9150566944242804670516) (lf 15772115107) (lf 15772115107)) (node (lf 113813212455107) (lf 1103458883646619656) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177957) (lf 7969903241739952013320) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 8412580072309605793816) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 109963645616186) (lf 12550840499) (lf 12550840499)) (node (lf 1008919579920498832) (lf 1130512368188047382) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2040053) (lf 999889283538255904) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 8264979100320919928860) (lf 1269787) (lf 1269787)) (node (lf 3959832602) (lf 119860189937736) (lf 3959832602) (lf 3959832602)) (node (lf 136904298930329) (lf 1103489671985922086) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162383) (lf 972881985465417790) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 954857684774584364) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 8855491114249139077204) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 1130525565549002822) (lf 1876069) (lf 1876069)) (lf 1105931)))) (node (node (node (node (lf 548883) (lf 918828887084204043) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 125355869110316) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 15704342614) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007367) (lf 7010438362724686807048) (lf 15504007367) (lf 15504007367))) (node (node (lf 112710479126669) (lf 15301640199) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 900819986804178998) (lf 3288719399) (lf 3288719399)) (node (lf 5167939596) (lf 1103490769484300296) (lf 5167939596) (lf 5167939596)) (node (lf 1080995317913796814) (lf 792716001010778134) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295441541) (lf 8265096191712208519192) (lf 14295441541) (lf 14295441541)) (node (lf 34638307581975) (lf 7822338327135587500096) (lf 34638307581975) (lf 34638307581975)) (node (lf 5906276420) (lf 1130534358689366042) (lf 5906276420) (lf 5906276420)) (node (lf 17249018103) (lf 1071965570347876384) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143888236557) (lf 119857237147676) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 9150539935839179931724) (lf 105015911309471) (lf 105015911309471)) (node (lf 1126021967331868826) (lf 1103492971191943216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178789) (lf 7969885257028256448574) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 864791188308672523) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 8633941016587685855284) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8855473106447699329120) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 828752500516749320) (lf 1892553) (lf 1892553))) (node (node (lf 81605370723245044590002182) (lf 8486204919017992585240) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 9150539923744552026166) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 7969786155846221561878) (lf 16175177905) (lf 16175177905))) (node (node (lf 84023517438318590189256710) (lf 8412724187497681911832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 9150611986836148224064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 134704670638112) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754267570412) (lf 882806693175001126) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6375596055) (lf 8264952087519248678956) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 126457528238156) (lf 141300197744817) (lf 141300197744817)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309887))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 73735) (lf 73735)) (node (lf 1450121) (lf 954862082821095476) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 9150666049822886068324) (lf 13490495625) (lf 13490495625)) (node (lf 7382851658) (lf 999900281473581064) (lf 7382851658) (lf 7382851658))) (node (node (lf 2214731785) (lf 7822239225953552613400) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 125356540198966) (lf 16174817457) (lf 16174817457)) (node (lf 15101190345) (lf 134700240994326) (lf 15101190345) (lf 15101190345)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219))) (node (node (lf 48380659310614) (lf 136349643374616) (lf 48380659310614) (lf 48380659310614)) (node (lf 12416622745) (lf 8634031099575349706824) (lf 12416622745) (lf 12416622745)) (node (lf 66526426767385) (lf 1130514568150859812) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 972878686393663536) (lf 3178761) (lf 3178761))) (node (node (lf 53328528744465) (lf 7527172396562072010796) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 8486511196778003169364) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 1103490773510832196) (lf 6778806339) (lf 6778806339)) (lf 3178841))) (node (node (node (lf 9740205143287027277830) (lf 119852807929867) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 128655344107682) (lf 9150593965840568942644) (lf 128655344107682) (lf 128655344107682)) (node (lf 129206375243971) (lf 1103466580228128776) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 7453178237092054122508) (lf 15906676909) (lf 15906676909))) (node (node (lf 1728659) (lf 7527172385566955733016) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 9150539925943575281722) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069563076752) (lf 1103503964563554326) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 2023543) (lf 882802288551657504) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 8043645193033766928412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824091) (lf 8486529204579442917448) (lf 12550824091) (lf 12550824091)) (node (lf 1117015867454554264) (lf 1103492970520854566) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293455) (lf 909834889216999492) (lf 3293455) (lf 3293455))) (node (node (lf 1859747) (lf 8855392013067104190508) (lf 1859747) (lf 1859747)) (node (lf 117111478853827) (lf 131955623329876) (lf 117111478853827) (lf 117111478853827)) (node (lf 55531914428452) (lf 1130522267282505802) (lf 55531914428452) (lf 55531914428452)) (lf 981868287690473483)))) (node (node (node (node (lf 1204357) (lf 1116987274648551468) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 123159932829786) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 8191029983444245594120) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 15436144742) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 1103500665089097736) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 891795194289324054) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295670941) (lf 8855392002071987912728) (lf 14295670941) (lf 14295670941)) (node (lf 531458844581576726) (lf 8043735284817523802176) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1098997070630109380) (lf 137999849668640) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17249018073) (lf 882806693040783396) (lf 17249018073) (lf 17249018073))) (node (node (lf 2147721228) (lf 9150593952646429409308) (lf 2147721228) (lf 2147721228)) (node (lf 864796144299262110) (lf 1117004865827684428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 1130525564072607792) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 8781650082664010203198) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 12214255627) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 900818887292551220) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 9150639026026098540640) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711983305) (lf 7231871349203642138632) (lf 16711983305) (lf 16711983305))) (node (node (lf 1695889) (lf 7379472332187444281368) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 1053942375477067830) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695943) (lf 1103486371706159116) (lf 1695943) (lf 1695943)) (node (lf 1974449) (lf 891813891356016662) (lf 1974449) (lf 1974449))) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 9150639008433912496192) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 138004682096672) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952545) (lf 999900283486847014) (lf 17248952545) (lf 17248952545))) (node (node (lf 14966579355) (lf 98967589650476) (lf 14966579355) (lf 14966579355)) (node (lf 140750441922744) (lf 136353133035596) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332690018337) (lf 1103489673596534846) (lf 53332690018337) (lf 53332690018337)) (lf 3227973))) (node (node (node (lf 1122439) (lf 1053954470104891403) (lf 1122439) (lf 1122439)) (node (lf 12550791341) (lf 116560312827956) (lf 12550791341) (lf 12550791341)) (node (lf 14564270217) (lf 9150639029324633423974) (lf 14564270217) (lf 14564270217)) (node (lf 15906726091) (lf 7969849198544423469064) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879456909) (lf 8855256894083166552088) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 128655075131446) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 1130494776001740822) (lf 13758963857) (lf 13758963857)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 8633886960198017777692) (lf 14563877015) (lf 14563877015)) (node (lf 136902151184537) (lf 981894675970048072) (lf 136902151184537) (lf 136902151184537)) (node (lf 123709622493385) (lf 1103512761596231716) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 87046201075363972919820304) (lf 8633977040986658373676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 123159530176596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 1130525565414785092) (lf 15369789635) (lf 15369789635)) (lf 3277151))) (node (node (node (lf 13490135177) (lf 131950455947350) (lf 13490135177) (lf 13490135177)) (node (lf 3221594148) (lf 9150611980239078457396) (lf 3221594148) (lf 3221594148)) (node (lf 129207314800843) (lf 1103472077786349576) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 828753600296828940) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 8265042148516679974936) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 12482953274) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1130493676758532122) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 108863999754272) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 125357748158536) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1103503965637296166) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 909835988728627270) (lf 3227927) (lf 3227927))) (node (node (lf 55528357404677) (lf 1053936877918928940) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747322053) (lf 1026943867054456918) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 1130534361910591562) (lf 15906676901) (lf 15906676901)) (lf 1116976279532273688)))) (node (node (node (node (lf 1335431) (lf 918833285130780683) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8264961099116549947444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 9150639022727563657306) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 792708304429383688) (lf 16711999717) (lf 16711999717))) (node (node (lf 918828891648401540) (lf 15704342539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468655) (lf 9150503894947532996662) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 1103512759717183496) (lf 13758931085) (lf 13758931085)) (node (lf 7584202800) (lf 7305649325995941199894) (lf 7584202800) (lf 7584202800))) (node (node (lf 954862087519273106) (lf 1026904284635775000) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 135802505339063) (lf 1116998268757917760) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 16845832224) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056427) (lf 7231979450987862016036) (lf 2056427) (lf 2056427))) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150593979034708475980) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 138001461477438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 8781650096957661364312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 105562176667712) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 109963242962996) (lf 1368201) (lf 1368201)) (node (lf 13490512069) (lf 136354475212896) (lf 13490512069) (lf 13490512069)) (node (lf 2040049) (lf 7305703361494888349704) (lf 2040049) (lf 2040049))) (node (node (lf 1433759) (lf 8412490000317058220056) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 119858981978166) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 1130512367516958732) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7231979443291280621590) (lf 974899) (lf 974899))) (node (node (lf 819738705199775878) (lf 9150611964845915668504) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769429) (lf 1130500274499485732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 8781505954281794551846) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 8633895976193365557292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4765294659) (lf 1053958868151484500) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 1103492972131467326) (lf 15101321433) (lf 15101321433)) (lf 3227975))) (node (node (node (lf 1122313) (lf 981901273039798283) (lf 1122313) (lf 1122313)) (node (lf 15772115117) (lf 1116991671688151092) (lf 15772115117) (lf 15772115117)) (node (lf 58829979623499) (lf 9150666053121420951658) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177963) (lf 8191237149027105013768) (lf 16175177963) (lf 16175177963))) (node (node (lf 1450129) (lf 102264782405656) (lf 1450129) (lf 1450129)) (node (lf 3959873587) (lf 8633941019886220738618) (lf 3959873587) (lf 3959873587)) (node (lf 16175079625) (lf 138001058545686) (lf 16175079625) (lf 16175079625)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795))) (node (node (lf 12416393353) (lf 8043600157037493141532) (lf 12416393353) (lf 12416393353)) (node (lf 34638576115739) (lf 1080973869248593992) (lf 34638576115739) (lf 34638576115739)) (node (lf 119311307448473) (lf 134702523793446) (lf 119311307448473) (lf 119311307448473)) (node (lf 3244301) (lf 8191327243009885143088) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 8486421102795223040044) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8634112170965712289876) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1130514570432561222) (lf 15504007331) (lf 15504007331)) (lf 3252619))) (node (node (node (lf 614411) (lf 1008926169741606923) (lf 614411) (lf 614411)) (node (lf 11879686309) (lf 9150639001836842729524) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398221003) (lf 1103478674856214536) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856897071) (lf 891813890684928012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295441555) (lf 8855337958876459368472) (lf 14295441555) (lf 14295441555)) (node (lf 434212) (lf 125356808634426) (lf 434212) (lf 434212)) (node (lf 14698569923) (lf 1130500273828397082) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 972881979022753824) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073901723) (lf 9150503880653881835548) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 128656283091016) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 51683154083914) (lf 134702523875376) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162395) (lf 972888582535184458) (lf 3162395) (lf 3162395))) (node (node (lf 12148056227) (lf 8265123224305089069100) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 1117015860944044118) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 1103512765488545886) (lf 61029808365607) (lf 61029808365607)) (lf 918820090991050763))))))
set_option maxRecDepth 524288 in
private def p36977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c38f90cd1ae20a8c1368271072e09cc0ee8d2d033a06f40da80d31be63424259807d21154336151871f0e421c8c1388397004e429e06084828f7f43143df90890e461c8438f90cd214e33a2866d0c50f7e360484490530e461c8438f90cd214f0a8c1388027214e120c19e90d381820e6a868c0c1219f120c0138270a19b1c8c38f8d71054609b41388273004607748538d2d20e20cf406981a11a120e6c03e81bd211612cc6f94cbf8e421c7c7fe847f092a32fa864c71f1671431e391835306860e4a862d06104e6432486390c520a612b403f8d810e461c7c15182710046077483890cb2116034c068825118e9432e0d081a719e943268629053095a01fc3df8d810e461c7c151826d04e209cc01181dd19a241c40698ccd033e422a863d0890f7e429a862d053211236043df8cd7095a01fc14987230e3e0a8c1368271004607f48388d3b19f6069c8538d17210a094463e47bfa1121efa6efcd710c0a377a861c7e30eb9413682682b4a1831c8438f8cfb1a1218147fe8d06a17f010c04d47bf8f7e06e4392872304a20a8c81d5091a1221e6285ec4c3214142ee0cf818f015e021c83fc7670fc21d6a3dfc7230e3e0a8c13687bf20fd42e606682750569417e25a905ea11f034c0688c748e9b12b42588dde8e831e543ce87410e9a1d3c3e1908ea16f1dac05747bf83721c8c38f82a304da0e6c141831d04a51d1e05787670ed61d043a3874f0f7e423e847806aa16b1f7c3df50b38f3a1f643e150b1843e42be0ee8270a15b116403c50ab888610aa82fc7210e3e417a854c0cf1a35429e39287230dba1b4419890a587760e4a831c3c30a3e107a6c0d053214642246ae829720c606740dc81b519fe01f46c050638e4a1c8c1519062a13f008c1384d819b02091c128909ea1471c8438f84ad096236447fe8d8ca1431c842d9509f9a3634fc640908519b542767fe8de6a137019c001812ca133021415987a38eba1f8c3d15097896a031284ac7df0eed424e3bb90918fbe1daa3d4c74d0f51423e003841aa11b1f843b95089854e4152842c051005e033c0a3904b80ce02bc825874ea0ab1c8c38f9054a0a71c8c38f9053054e41560f58270a0a74154829507d86120e748425053a0a6418483e82811b3541f68448d591afa077c83082730e461c7c1518271004641c4687807d20fa422c0698d36a0fb1c8c151871f04e2007c83e84a7208a03140de8e00a1170a3c0298723015e413c3b5839d0e8e0e4c3cc830904394226829828320c1419e8338794a10f069c096508585663fdc10e50838fc21e52840c7250e46418e1cd9063072d41963f18780a0a7332c830907f1a6e032c829829d00f609cc39187210e3e09fc1388d590046009c01990711a1e063c042875b0e821dfc8328397018206f40dc84831c0233cc6fb80e30af605b2832d06120ca41fe39387230e3e0a2c1519078a0fb418439387230e3e02cc05a8397058e036483dc28b20f307941385077897e16ca3ddc7e10f7541d63918721030d41ce1cd829d0775410636e86d100b2016c1989040a0e306d481c506f81a6414c02981d30f0e1e2c3a087470ece1e543a980af043e01bc03385fd082600c46f58fd31bb541b63bc87db0f3541ae096806720d31dcc833c7e10e9d41961d58db4a0c70cf41dd50618e461c7c82b505f892a11fa82ec74d0f39416e3ce80af0e9a1dba82cc7230e42414282bc2a304d9415669b9053833a1c8c390819f0342343c679905181e2062a827c2b3209b02bc3d0904b8fc21d9a824c2450775411e020809aa08b1c8438f84af0956410e6f58ffd1bed410639180b901760e6a81fc0b5073540f628a8120a0770eec1cb50398e461c840c55037898616ca81aca1120671bc438443958a6e27f21c9c395017e0e4a818c7230e3e0aa434c902f81820e5a816c5490e0d40ae37583f70a2d40a616683baa04f07242dd50258de21c1a811c16903211c2e299870aa04313cc28545218dee1054290501f8a6a406280ec1bd072e030c2d8501b8dfe1b9c39a83410e3940660e885baa02f079c014501583a20e92809c1cb07494046391837105e609aa807c6e5201b008c01285e4a017023c0cd45238df614d40948522a0130a8c13444ef854209aa272c4e5016e13ba803c52b200b13cc2845003802e0094204500186e207947ffc2a304d53f6e1e68fda9ffb12f41e684829ff71bb41a483069ff303a408d4ff78f2a1f843d04ff5816602dc2d54ff380ba10927f8c7db0ef13fbe30786170dc93fb617383069fd702f401441e783ce07a43724fe980ba12f42124fe788ae01e27f2c0ef0a053f8e074811c9fc312e42764fdf8e3e1c8c5824fdd853e1a5a7edc4bd08f53f662e1872e9faf32542bd8c9c9fab1cec3974fcd878e3f327e9c4b70b5b017421e83c5084d16a62d680c10b513f2625b8fc89fa312e42d74fcf80ae037422780789f9b12447e5c4b508f53f2622284ec9f8f1bd42a6870a9f8b1b343974fc388be15fa7e0c1eb04d13efe36d86cd1f7b19c43974fbb8dc61b540d981b5065d3ee622f85829f6f133c27080c49f6b1bcc29d870a9f6703e40c24bd39f662f4c2968bfc9f6714cc29f8bc09f631bd43854faf89f613f40144fad8e161afc17c4fab8cf219ec0574fa9855e1a827d3c2df06ea0d827d2c1eb054208c27d1c59909ee15fa7d0c2af04ed) (ReplayFast.packedGroup 6 0x13c825475d814e06dc3ae91231af11d7610b80a7036a067406080bf009e1c8438f8723224644c46b28d17028e20dc86a87cd04e209cc01180270312120c0c68d7100fe43dc3f1875d010a32bc89b8d5d073e0a4482750f78ed21e24057837903a5435601690f5195d20de390871f21a920be1cf82b6842f029c82c912319ad029e0db81b520b2067405f804f014e20dc6688ce319e2033c14a9147042e452c057876b0fbe1e648814217a0b206d441b8ce3052a334406780a70dba1b4410b8335009e1c941dc8cdb073e20bc8a7483780be20dc87b80cf211e346a87bc0a7036e0674060804f0e421c8c87b829520d6051c69a90f501d632a40c4807b031a440c3ce87d92241440e05f9106a0d7013c84d87d90f3a0874006800520d520de05381b7033a02fc027871f0e4643dc14a9157106e34d40a3909b0fb21e74881509b809e1d5c3bd909aa2af033c06490f5195120de87b8295014e067406080bf009e1c7c41b87db0eda1e6c10e8223001217f4057869922ab12cc8224837a1ee0a540539059036a1b743688217066a059c171819d018202fc027871f22aa454441b87cd058a1a5456c8d370cee3eac848d091044545560539059036a1b743688217066a454a87bc0a720b206d436e86d1042e0cd40db804f0e4243dc6918dc9019e051c03387550fb6454455f51538e422afa8a8c78d0ef2067402787210e46051c096813101c216640c4818d03a9344e13f8d12814f029c0da9059009e1c946688ce3019e0a548a883b9228a0e7c423914fa0b233440da8ce3073e06dc6789147033a453c8275151a0b206dc6789147036a338c14a8cd1019e067405f804f0e421c8c8a580af0ece1f843ad90f5194600b40758189031a02148a7c2730f99453688b8cf2a29701ec8a4d1371945451e390871f095612bc6748ffd19cd029e0da80bf009e1c8438f8723061e43dc69180cf028e019c3a787510fc21f8c3b3875d228e029c1478d850f9a44dc13882731972008c042818d0311451e0da8d23019e06dc6e4819d0182013c390872321ea03ac65c818900f6063405784ab095e438c6e051459b0a0c3c66d51438e46450614e90f2a0f342543c14d3f8e3e1c8c83c8d3ea27f0c74888513d81d244e213fc1e504fd44ee06184eca27301640dd813c8f6f1f7c3db50e581d243923e2c7b10f8944de38f8723050209b289ac29f222d41fe83f80aea2671da40575131819e345a13fc71f0e4609fc1374d31a1ba074a676cd3119d944be06780c91a36344c1438ca8a25b436c3af512b81c604b2894c4f70b321602893c723036a449614e8396a2471c7c391911aa2431dbc3b180af095612bc8718d2ca23f013c06781a103a604b488ed0950f1542fe29385c6850f035c14390bea23707ac1508270a2331f6c3b64d319a6233440a68c6c9a63052c0a48c7499db33b469881471931445e3558694a2231c8c1d58392a21f110c27450fd8ede02ba82ad0591a0140c616c82fa85c71c8438f872305c640c487e9059221e36146718d230342445405f80c1036e37241389055004e07946b284831a8e0a3c6e0807f0956444288ac7210e46444e075818aa22342146cfcd9f04a23222887d0590e4a444488783b915bd443e36e86d1221d444636e86d1220a443e19a822920a944161ce91051fbd2b7e38f872315bd443616c8366a1fb40c41718725077243f256fd10515bd43f687e8cf4a217014c883c71f0e46440e857821ca1fb0b8c67f90311a061c7c1cf8b38a0630b8c818903b19fd40c687786dd0da2416487c81b5218a40c419842e385c643f487786dd0da21c7c3918a1505820e4c1cb81b9049a08ec19850fd9fbe1b7436891031a06441c1609105049a43f2884c24d0659441e38f8a14a20b1c7c88283751671441638f8ad6a207093482c871f22060b0450a51038e3e2ce436e86d1065e3f7c38f8d9f06ea2b5a171c2e31fbd4406119832ca1ff06e419847cd8e3e1c8c3e650f98e4643bc879c1b507351f36137826d004602fc81c42e3a1e60dcc1b382e305be1f3482c90f88f9b09cc390871f0e4609bc1368019004e07940f580b501860a3414d82a5090633dc67d8cff1a1e342413a8053043a01fc2568ca50f3a027c3ec84850f9a11941e0849f1a0943f611d832ca1f7091c68050f98dba1b4438f8ad7065e08f419a50f38dba1b4438f836305be0b6456b8a81067243cc8769059065d43ce36e86d10e46340c87790f3072e06e48448330a0b306cc82c50f58e421c8c87a50f78e421c8c0168cb921eb03ac0cc8188a1e71c7c680833d06922882877c2a9053a1efa873c71f055212ec87450a589ea1b1a7ebcfd718e140ee87382ab0e4a1c8c85290e721de0aac3df82a90dba1b443928723066206e481d50f189760312877c2ab20631efc39283bb0e460e4c1169030a1ab12bc25590d4a1db03ac83850eb8166411a873d0e705521c7c86280c121d31a643148694a18b1c8c86250e580b206e487250e785561efa872c31d0275432e8658ccd033e3342845c2a30e461c7c136827104e6077484550e38e421c7c23f8cbf090a43860168086a1bf1f7c3cc50dd8f16436e3ef8752a1b31c8438f8c951ffa324286bc7210e3e12b425890d59ae23ff46b650cd80a202bc84981329b0303840718d80a18b0e5c19e839a9b0341c467d47bfa112360486287bf20a6)) (q (ReplayFast.packedGroup 6 0x370425583a08ee70304390871f1ffa120c6de83bd0a3e12bc20f4753818202fc05c871f0bfa1a646e68605215636f21d0c07d033a013c3b780af01a20e823a5d0af01c6067402787210e3e1d2c10e879d0fb21dec099851f1b7a3ff46e0857b157d1d2e06080bf0e3e1c8c14782971b0a10966e6842504d901861828001018202fc38f872307260c24030828f052e346c69b9061084b0b1434a4061809e038c33e8d2d0af612ac03e8127033a030405c805f22061e743ec876f0e961dec3c280af225604cc0b6908f00c233b428f818d1a5244bc22081df084a0ef4009467d818202fc390871f0e46433a1bbc3050002049c053837319ea0ddc0df437b849a36c21bbc30f052a049c0ce804f00be0ddc676912b0ef21f6c3cd910286ef1c8487043058002345a10bc7210e46454c1ba8af880df1c845924001842e01bc000830506ee0c248888d6086ef0c1410b806f000236040538cfb028e02fc88f818f226e32ba182c06f21ce1efa000c147019e013c1bd8d43060a1e2c3c687df0fb61d4c3cc876d0f4e019c0a380bf1a7e00b400280010056033c0ce80c1017e013c38f828f0eee0adc057821f031a1a6c33e869520dd0c161bd8147019e067402781d3031a0c143b987790fc21f6c3a787a10eda1e6c033802b00020014016803106ee1dde0ce80c1016602fc38f828f05660adc057821f04e61a6c33e809b0d2a332a1bbc0b3196643546c44305833a033c0a381d3031a07646a187250e460ddc184839306f60eec0de80a70166013c18280e3031e1e0c09787a50eee1f7c6638d550ea6010c04e80670062127c6eb430599ee34342db87771a1604bc0708047060a058c08d4d438e4a1c8c1bb830907260dec1dd8147019e029c0ce80bf009e1c7c143874f0ea61f843ef87730f161e940ec81d30f0633fc14782b304e609b23c1c18d037a0674071818f025e1ddc6cb8cc7051e0acc13990ea8eef1c842cc90c712590dee1bb8309037a051c06780a7033a030405c804f222234046d8807d01c609fc6a1802f03be0a1c3a787e10e7e1dcc009812f077a147c28d8da51b5a11042124287809e43da037c217028e033c053819d009e01bc1bd91210f06340c6c280e32256447c3b9818d031e1f843bb8cb90e9e01a4143802f1a8d1e0e0ce806f06f6051c067829520d50dee03780a7042e051c06780bf19f635940719107223e1e0c657406f824e029c0df8217028e033c05f806f1aca441c657837b0f0706348758273009e44dc1418d5d1a760a4401782b300ce436c3d2437ba20e32bc0538cfb042e051c067819d017e1c7c39181d30f061e341bd87db0f4e09b489b827305663572883c0a719f601f410b8147019e067405f871f0e46063c0e9878d0fb61d841368273005a02123c1c0e300fa441c0b5406f814e02fc3928783033601bc89b83b88f070c3c8a542178e460e7410b830907261e0c187806f229742bc3bb80a71a06038c03e8127037e051c06780c1009e1c8438f914f00d21d3c3f0873f00260ef424185a91b8216d48a5514f816600ac0168031197243546dc514b814e340c03e80cf033a013c034874f0ea61f843ef873f0f16004c0ea83c1229636e2857c0bf0e3e1c8c8574777824e029c0df8721085e1ddc6dc84371b8a43862df85a88eef029c68180e300fa049c0df8147019e067406080b3009e1ddc09787730fc21d6c3c3914b03aa16d42738485093e438465c514b8166063c65c91318082435624f809c8eef030405c87210b5216fc6e2851d226236f2037c0a70e460c241c9830f1a06038c09381bf028e033c0ce80c10172013c390818d21aa07543c587df0ea61ddc037812f085e16a42df8dc50a3a10dc6de8db922630f1421250d5814e1c8c1848393024e06fc39090d480df051c067804f00dd441e39087810fc61e240ea90d58b6a16a23c1c39d0e46085c1848393028e033c053819d009e33ec6b2807d01c60dd46b088df21aa06340b5810b02c61e0c3c08af11aea1f7c3f187770f1204bc29481d4a1ab029c67d80b30e4625b40c781cb195e2bec0208163013a35d424f84d31ad210dc5734217828e033c053819d009e085c1bb8cfb22561dcc3f0874f21aa34ec87bc02f00cd435606780b3009e019c015802d195e0a0c04d509b805a43521bbc0a7033a44841bb8cff213609fc67b509b828e033c053819d018202fc027871f03be41ac84d82970fb2343c3ce90f686ef06748908377028e033c027912b0ee61f843a79107196600b40335121828e033c147906aa20f013c0a3819d22561de43ed879b0ee61f843a780cf018202fc38f906b00ce0a5c002802f0eba43de11085fd0d3143560c780848ebb09fc6ac4217842e029c0cd8377809e051c0ce837722561dcc3f0874f028e033c0ce80bf009e41ac033828f005e44dc69f4377828e033c053819d017e41ac147913719fd085e053819b031a051c0678127033a013c67d807d01c644ac3bc87770fb61f7c3b6878302d605b410b905f1ae1085e03e819d0dba1b442bd8d79037a0cd46b2910506ee118405740a7833a030405f87210dba1b4438f872320b206d40db80a7042e1d748918335226235946bc8d1721aa1f3413882730046009c0c48483031a35c403f90f7073e454c6ae9151226e1f6c6578761010943de0a390d52262074c3c687db0ec243d40428cae906f) (q (ReplayFast.packedGroup 6 0x32b46dc4579a0a63732045d12306fa1c8438f8cdb0186120c013828d0e460a6c137808b20be32ca045c2730f0a1b4438f872106fa3ff436c861d09060f1c23f857922aa06ac03e804f0e4602bc3b387e10e9e1d1c82f808b160a2c0433b8b0709b22bec2cc8af6811701f402780af0ece1f843ad871f0e4211fc242816906be022c8718caf0c0a1dea3a3c04f1bd61d1c6ed4ce380021c7c39180c704e2007c84b4cdb8e3e1c841be872304e2009c340c4b50905180e016808886fb180c14687850af645540d5807d009e0a8c14d8dc11b220344057876d0fb61eb466d868106f9336e3c2915500fa06ac301828d009e15ec14d8d9101a2448c6b88df70546370406180bb0af20d7c3bd85fd2156377a3bdc0af0ed61f7c3cc83050446078c18886c68d030e7c69646038f0a15ec6fb9155035601f4301877b0d01180e06880c91b2244dc66045ff8c0617fc3634681809e1c7c391912304e235c400f802703ba079414b8d4f015e00bc3b383050fc217f43408dde8ef702f43c2857b1bee45540d5807d0002013c38f8723224609c46b8802303ba079414b8d4f015e00bc3b3876b0fc21f7c3a7879900ce08740a2830902760e6c3bd830f1b8132fe1d58db0996703440648cb2995b10cc189479b8e3e1c8c138801f0e4e1c7c391826d04e203140f2879a9953051409e4ca38042031257cc01f017609c23d5c4dd01891e6e06c828a8f2b1c8c38f82a504e2009c39084c109051e1625d871f054a43a23c1cd2906ee063c65f47718ee202ba3bdccf10af633a23bcc7210e3e410a3bbc7210e3e36f46e48ffd0af637023b9c0af0ece1f843a7806a8e9b1c842bd898e8e8f00c4219806a8627013c3a3430d86260c34363474b9ffa37ca1d0c147223d0006891800086ef1d346f584a91bed049e3b380ae8003030438f80bf21d20002030c2c504d9000600081b900c2029e053829705323592053cd7d052a3732030c127000206e403080a7033a030405f804f0e421c9438f872306ee35f46878d371b9a3804822807d015e1d9c3b587e10fbe1d3c3c7879904e209b401381dd03ca09cc2418d591bee00bc143857b060a087403581fb029a17f4184842f0bce36d46fe82170e3601bc32282cf07710dde093806106ee0e846bc467da13a37ca1d0c0a71a1a01f40ce80c1017e02e402787210e3e1c8c138802703ba07942418d551be600bc2568305015e17f430287671bce1f843404377824e00040dc87210e4a0ddc1dc874b0cfa0e8468b8d651ae21d4c6ae4763873e2c921d0d0af07411d4e1cf857b16490e86259819d009e01f4057876b0fbe1e6439281b907720c1410e860506121d8c3a983a11a5a15ec10b47638bfa030405f80b90e3e1c8c6de8271004e10b23a9c3a1073e1d4c10b43a180fa12cc3908b2507421d4e2bd8d908e971c9400081b9077212cc053819d017e1c7c3918cfb1a0633d467f839f04e2211c0ee83a086ef12cc09380a706ee33ec053819d018202fc05c804f0e3e1c8c1389137004e0774652807b005a02bc18287670bfa18143f08d070d031d3c3a943778966049c000819d017e02e4027871f0e4601f405787670ed61f843ef874f0f320ddc68b8d1304e20a1c0119103028a0c2409f43778966049c0ce804f00fa02bc33e876d0fb61f5c3b387e10e9e1d6c05f871f0e460ddc2bd826d226e09cc84d8cc086ef049c0ce85a1014e02fc390913704fe066c4c781c9031e0a1c6564127817e033c06880c91a3644dc654400180c20004053819d017e013c38f8723199a335c678807d215e451c1388027024e33cc14b8377060a0344064914919b50dde06080b90bfa18142168ce6824f00040538ccd00c233c4060871f0e4602fc66b826d228e42bc03e819d009e1a6434a85fd024e0c1414782c519b50c1682d821e824f03443558cda80c300040dd81bd19c633440308cdf073e093466d4061800206ec66b90af014e333403e81bd19c60a5466880cf0dba1b4419a819d018202fc02787210e3e018410f85fd060a1a6466d8cf30c0a339c7fe8ce9095a02bc3b387e10eb6049a182d0af014e333403e8cd1019e338c0ce804f0e4a0aac1dc8adf06ee33cc34083a080c3013c00081bb037a338c0538ccd19ae3344067806100fa0a5436e86d1066a067406080bf0e4a1c7c3ce87950fb21f843b787a1060a45141dc82b715be1a6c7d5869519e50c16000879d0fb21d8c093c0a70376333403e8cd1019e02fc38f872304da44dc139909b1945018603e8295033a030405f87210e3e1c8c881879d0f2a1f643f0876f0f4202bc138826d004e09cc24182b319d2336c256914c80030c140938001061e0a540ce80bf22161e643ef87ab06fd000603080011a451096060871f017e445a1d0c297009e034405787670ed61f843ef87a10f320adc10f867721910dde14780c1017e1c7c34c86950bfa1a6c10f8ff7056d018605f8001074234d40938305014e030438f8cf500c20ddc14782971a3634dc83082c90d290dde06080bf009e1c7c3918d1f0756346c06883771a6e1a6434a85fd0d360adc3d287df0f3242c21bbc6750f7d049e00080a706ee0e840938cf4874306f46914127817e049c00083771a6a0e7418280c10dba1b4438f872300c20cd43a583a1051e0a5c21291448ea7109c217806a874342bc0278753043e1e743ec87c30ee6) (ReplayFast.packedGroup 6 0x18400087210e3e1c8c6818217a13e062a045c1ad036233c482c8d0c80c3085c06780d11a36018410b80cf12f1018610b80d12152085c0648cb90476085c0648caf062232b4000808b018e1b7436880610f060b2c02e80c5057a4424037406181160c4439086d90da212dc30e8ce700c119f683287bc862312ec6518217056f03448544217862219f43df82b70cfa1c7c25382a921d101be10b806e8cfb0adc188808b00021e148aa85ff0ed212c4256877b0e421c7c33e47698e4a15e41dc8d370e8f0e7c037468586860cb22ffd0a31b350ade18882b70f7e0adc1888cda856f448c15b8d2300fa013c3c280a7015e1d9c3f0874f19e60c4404580010e421c7c3428dbd0bfe359402e8ffd0f36370405a87471fa636e401887ac8e8f02bc3b487e30f921c7c39185fd060a110c0ee801104de118c1398485209a1a6c2744685856e348c03e804f0f0a029c057876f0fb21f743b687db0fae0c4404580010e8e35f46b6879d00ba12dc3428d788e8f0adc691807d009e1e1405380af19e6022c390871f0e461d1c3c780bb018617f43bc8781184219dc611904d0c8209cc2138d0b804e09ba3c0c7670fc21e84390871f184219dc4178d288ef333cc03e804f015e1d9c3f0874f0ef237ac3c087ad80d610bc215478f815e1d9c3f087a10e3e1c8c3a583050612077410b826f04e60aca3a3ccf30e3e1c8c6a142b78da21e1436c84110c3a022c39082b71a15168e137827320990ade04587850da21b64208861d1a4601f402780a7015e1db43ed87d70e420adc3a387ad0b451d1e061878e856f022c18887851a4601f402780a7015e1dac3ef87990ece1f843d08cf300021c7c3918d4f0f3602d43a3869b209a0adc139821704de0c240ee821c8e8f1b4436c84110c3a022c3908ce70116104403e804f015e1da43f187c90ece1f843a787210e8e3f346fb83c3089a351a6a7c7851a46029c679871f0e46030c6a1c2711a8609b2691c1a9033e348a6a3c463090a13a26a1c1dd04e6350a679c31119e61efc8738cf3862201f40278d8503521e146cd8299015e1db43b787db0fb21f5c3ee8cf31b1a12dc02e8d851b360a640d4808b00021eb46cb86858b421e6c2da80b51a8e1a6c34284430bfa10aa6a3c4b7088613b2679c3110f0a022c8918cf28f0301f402780af0ed21f8c3e48781011600ac0038003000a00b4231816d1a86332c242818d04e6028a6a1c07d009e02bc3b587df0f32022c827821d0612085a679c4110da21b6430e87211aba339c6cd4ced8ba219323bdd0bd0ef50c4689183108bff12dc6de4311800217fc18884a719460a748299155095a1ddc1bb90bd1be50c4618885ff0e460a74000839707564104440c0df01890c4644084b9062122062ff8723053a00041cb83ab110212dc6d2497980020a7439183970756347a440c4bb0bfe414c391829d00020e5c1d58d61000217fc14e872307360c2403e804f052e18143a5d091015d0c460d583108bff17fc06f808b00021d2c65188811b7a017468b48818af235943c1c7210db21b442088cec8e9717fc6b2808b0e421b6436884b7097633cc6de45ff8116000439085ff094e16cc3a5477b8e42129c00085af0116059c38f837708fe417c7e685bf09a6066c6e887831bc610dc4bc474b894e1c8438f877b22aa380425884ad0e960b2a3bdc4a7194517fe3bd808b00021c842ff80df1102345a3a6c18f0e9917fe25d80a70bfe12dc03045ff835201f402780af0eda1f6c3eb808b0e421b6436884110c3a17fc2d1cd790b46307428c84151aea11545b345ff81161c8467381a900fa013c2ff80ae9a7f1ef469dc7e30f91345e14d80c485971c8436c86d10e3e37ac30e8c1d1842220433b8c2305360b2a689c04f015e1d9c3f0874f00d6001418242cb8e3e1c8c13682cb01890186061808b0e421b64368871f0e4637ac30e8c21183a19dc0308c229a1735946738578995f0e046574cf38af233b630e8ce78c0a307265cc3811971338e2bc8cdb855200048404cbf815e424c0974cb38e421c7c2414cad8702332a651c71f22691eb600090a081171dec045479d80021c8481b8d6c8f1f1d9c3f0878f0e9e013c38f872304da09c41398019004607740f28d3b005e019c0fc806b028a0bdc21a84331aea40f46b4430b809e0c2a3bdc0010e421d7625c85b28bff1dac3ef87990ece1f843a791231afa0dcc0538001009e1c7c391875d0536077c1438271043a051400f802306120c3c09d8cf286f70c3c835435f85220a546ae4313898e16ca185c6050609022e3c2808b1c021c7c390830b1ffa379c258807d224635e414b860506f60d7c6e481a906250dee045830b01a2338c14d8d9686270dec38f87211ffa0c4c6f3437b8e3e1c847fe8de708663f346eb430b81160c2c068837b1b2d0e0614d91368617022c6f9830b1b921e1404587bf00021c8c14e8cbf072d0d7e03e8001009e1c7c3919123054635e4138839b052e0774184821d0f3a1f643b780af0623067c69a430ba246022c6bc87851c0212b403e81a9009e0a64057876d0fb61eb42be835f07023f7c188830b0c921b1a1afc07d03520a641af85ff0ef52c1e37d86c68eef1c8438f84b501be328c241437d849a36d2045d1230f0a022c2bc837d22aa06ac03e87210e3e336c061828d05460a6c24187771aca36141e3860501a2)))) (q (q (ReplayFast.packedGroup 6 0x34c403343778bc200a21afc0e9027f016409f43118e7a1cba0a0c05902810c3614880d3073e0aca171c05d085909fe38d8572849702dc2d842398fb21eba037c0610dba1b44037905906ed01be127815900de0184391829d07560e5c0de913f219601fc13f838120c209cc125800118e231d47eb8c7918d2038c019818f019602140b6875b039b1f843bf406f80c244fc000824b18d901860378061039908de03d80cd04ea00cc04241cda22a02fc87a81cc80c3000403082370472321210bc1b7056d05660008c8480c30004030806f20b21b743688335049e05620d4c0eb005105660b382e320b200043908c7d192a31d46368053052a01fc0d1830f0622328425687cd04fe0e041398c7918d2032c01980a908be2afa057c2d90d8d01be891806f1a0200041288c70814f00fc7e7406f80de00046cf406f8f0a029c1af86dd0da21c941dc842500de35c46c88d2d00a60e7c06980af1be606ec19a821719d101be21280bf0e4a029c1dc878500021c7c39181590b2e06ec13681cd00de31d41288d1e80df09cc36e86d1066a01bc2be835f035201f42d0839f01a62b7c23087470c9217fc66b830d15191d1e6be85ff80a6413a2d0c6dd0da20cd4037857d0e4635748a28a8d220a3f0c544806f02d2259404c8aa0842f0c3c54641598e4a029c1dc87850002085c6408d5d1a3617fc6cb805302b1109639280a707721e141af81a900fa1c842d08d711b2234b4029839f01a602bc6f985b3094e1092057c001192a015c69681a900fa1c843919155015e2c94570876702d21f844bb87870076066c0eb81d301aa16dc0a28fe71bdd168605387850e4216843ae8216884b014c38f8723018609b4139904e842f1c9405383b90f0a1c8410b874d084a0e7c3a38d7d21ae35e42bd884102b110962128d348e8f035401c872507721d1c0d4807d01a6014c1af84ad015e1d9c3f087a10f0e1c941dc8159073e015c3b1844500f205140ec882f0b6a1a6c7e447638db21b4430e8de70c0a2cd23a3ce010af61d1a3a6c0010e4231d47eb8762842f1c941dc819b0e9a085c1cf88430ed5085e0cd874d0e4a0ee436e86d11a6a15ec10b806f066a00ec0af80e90672046a3b5c39f0eda12b40ac876b198d1db63908e01199615ec0c7896e8e9b000463a874d1939168639283b900021c846408d5d1a3617fc02981590eba365a10fc053043d0736393871f0e4641ec136415986be06a403e87210dba1b442bd821700de2c9419a8159125a07440e685a1015e44643eb476b831e25da2d1c057215910962bd8251042f1b743688725065a0ed403740a78e3e1c8c10b80bf016603040ce80a71a06342467d807f00a60a542128d0f04fe0e0413684ad19ee329413980330b4602a40658cf48b4700046388485090e341422782c509d1029e2d180a7000232541258da8814f1dac05386dd0da21db419a827f0702066c127807d00021c8438f8c7d18da328463a8c7918d2014c18784ad0066063c06589612176117c4af476d842e06ec1278001193a31d41c0819b0e9b1d34634476b884a085a2d1c00100c1085e391871f053609c400f82170637037c25b80c4862713dc7e142178e461c7c14d8271003e0c441278216861713cc3634217842e0ade06f84b90189085e36886d90c3a00043908c7d194232447eb8ce6815341fc04440a5857a0312045c2bf018901861278c8880031c8c000808b056e0184153839b064a4454865406180c2085c04587bf01160004390872305520e5c1cd839d06120c4c39087230002062c0709075031a416415b80a5074206bc69a40a599a206946784061842e0adc05280a901160184000804f0e3e1c8c67d8cff20c20a8c1388273072e0e6c0ee907c859712ec34a42b78ede000404582cb056e085c04587950f7d0ade3b7808b056e0004165c723054e0e6c18d80611a010ade04586dd0da20b2c1859059056e0dde893914307560cc2185c0cf00c233d2165c76f042e022c1b9806119fe342467d82cb095a338a165c0611a1201fc845808a842f022c03080010dba1b44391829d072e0e6c1d590550661022e030808b0ede340a045d1230e420b2c0308001042e41dc04542178e3e1c841658ffd00c2000439182172226341a10bc21705961c7c39080010e460c2c0c580250d010c2e1af879508ba01840278d0f19fe33ec86084b101a212d465983c71a0a10cc68987410012087a165d123042e1e1416580a70ede01840008d0f19fe34246838cfb00fe12b418590bd01150c2e068806105c6013c38f8723015e1d9c3b587e10fbe1d3c3cc830b199a0c3c3a5821d0cee07742d1430b81a203a402e8061009e0c2c143806719ee00ac01881e500520f14682430b8002017465442cba246085c3c280a70ede10441bb80611a1e342467d82cb034633d2165c60500fe018467f80d1009e0c140ef90fb19ed085e10b829b0595085e891830b042e000488a876c8edf1c84391800122251db603080010e3e1c8c683805d053609b416180c486170c4410b8001222a1b4436c84110c3a01840008d0f19f6037c302829b112e031210bc23b00c212e406180010e421c7c391830b042e12dc683430b818600043bb806101160c4405380010e421c8c88984a70186018438f87231a1e33ec684807f070209c465281dd01920c2a3b4c7bb0e9d0c4625d8ca28597) (ReplayFast.packedGroup 6 0x3dd472884331ef944fe71a8f2f08663cc289bc1f10bd944d639a85610e3944ae2cc912aa25f1be42e886c6a25704a475d51278d4a13b2890c5350b75378e3798de2a23f0f942f5511d8cce1cba88cc45f1f45445e2ab8516a22b1bd4384511385ae0bea888c53f1bed442e279852f0a1544262e6910788be1942882c4f50a82142a306c60d0dc943d616f90f4a20717342f650fb8dea0c5a87bc6ed0e5d43d60b48362a1e700b4034912d0c0543a629f8fb0a1cf13d428550e5808a027a0f6c1ed21c707bc37250e18b6202cc275473f80a6077c39f50d980fe12ac09350d7852a06c485b4e03819a034c70150d583be07e2867c0412197035c140809ea19306d41b68182a18f131421550c58d6e12dc27450c183ca09a285ec02521363ebc08e403d807a01e285dc3e30be142ce27a8580a16317342f750af855e0e8a856c57b08c542ae023812082d7069c071816aa15344b404250a38546031284fc0f7031532fe0288cbea13b012c014509b8bba426638086e4a12717ec336866f014542460d980f10285411625e9044a11f06d41b682a30721422e37f833b0e39421e041848ea10b0a741cd508199ee0eea2cac4790b2941f627985290a1541ee2e586c6a0f3172c2f650778ace171a83ac2c1077541be1028306a0c71cd4397412581d6060a08fc125002e047a830c4f9205541761518398a0b7169423e505989f2145a82ac65f0e5d413e06c84eaa09b0d5c38e5045879a109a821c5c7077633dc1db504189e6143281ec7210e5d40de398872ea00301ec207c1f504f5101e203801b081d3fb606c809e9fd31b842fd4fe7859e0eca7efc7370e5d3f5e1ff85fa9fa714b42854fcf8baa19727e4c4710b193eae0bc858e9f4b01f403f8d969eaf1b141b34e018e720b3c1dd4dfd8e721cba6fbc50b0d7a1c1a6f9c3d90bd537be2ec85d7005137ae27c858c9bcf1b243974279855e09e26f1c52d0e0d377e10683069bb71bcc3834dd78dd61cba6e8c1e504d5373603f807b0915372603f8d9a9b831bbc3834dbd85820ed26d4c07d00f6367e0e581929b3717343284d9789ea160a3e1c2a306da43ca004c0530f8642d482e90b70012087a6c8c07f095a049a6c6d00b0189362620d8d858ed201aa6c0c5db0cb935f6018843308361da40344d799aea3d6c21b8f569aeb10cc21a8f589ae300e404e4d6d836603c40c14d698ce212926b2c5871f65339e0428ce703a935761cf81a30701356606184e89aab06e409e45e3805e01aa1bbc5e306ed353e2bb85aa9a8f12e42d84d438aee16ca63ac3d1079e1b92144c28918e934de27a857e9a6b077c1438d31a0ce0872696c2e5060d34a60c781d29a4701640dc80c49a3f01a468dd12d010d344e0aa811a8d7306ec09d46b18d721ac43974d0d8b9617ba682c0c9005a019a681c0c309cd3406334872e99ff0e1c0624cf7853a06f415b4cf5823a0494076830699e70efc20c4cf181d2050a674c13d004a3fca673d0c30f11338e420840c99b7131c6404cd789860b8a668c4c3085533360dc87de999743740ea4cc789863fca65cc4b7193932be25b8ff2802704bc7f88012995b12dc2734ca98d661ab43974ca585b20d82651c0b501660e5a650c3ad0e5d32761e28ff29933009c2054c958e3615c2648c5b70a36075488e812e991b147c0994c8980460852642c10103fe00a2640c2a90d2d31f6097907902d931e637686e706b531d6250809e98e306e40a04c6d85520e5a634c3c5087e1032570c6630e5d2b7e0028a89a1b6019a4bcc0d9093e027a4b7c3c50819258606c809a92bf0eb41c94843895e146420c484187960f24372479d80ce41a43ce482f85ae0be23f1c28f0fc3033401982750fb11f7e074813c8667111c215432b86561b5c19947dd84461f6e859841a8fb301ec84c40a980f602a2182c05306091d2e029874a8faf032c85d474180aa1d023e9c1a121091f46148882e8f9312ac83147c78e46400218dc05d06351ef60d091208c0701ec30147b980023f5a035c04f00d5019e027806680db013c0364069809e01a20b5c07d02d50876029821c811301ec044416d80fa05b20b7c07d02dd107602a841c8837015420d408580f60212232c07f08c9106602a8418883f015420f422180a60882111c053044504ce0288132825f0144097413180a204c2096c0510259118e03f8462810f01ec04347458fbe1d123c9c7df0f25049e3f081268e7f1f8439f47b58fc21f1a3d8c7b10fa51ebe3d887b88f5b1f6c3e8478d8fb61e323a1c7e30e851e463f187b48e931f8c3c840138e92004a3a2c74500251d0e3a180128e7f1cfc0094381819e013c1c0479d81c601448434799a1de43123c7c0dd1f9108c602d823086e31c8c1b8458f8e42163a2c8c7210b21164e39085928b1b1c842c6442780ba109a09dc0590275050e02c814280f3015c03c413d80b204f22fdc6e90bf5145e37585168cbb1c7c32e43078dda0c1a38ec6e70e391656390859488530174214442b80ba10aa037c45d00dd1e1600090d88f07055487247818dda3fb23bfc3cd1fd11dee02d8fa48ef3000464e4777800232623b7c00119291db60008c908ed700046464767800232023b1c00118f91d360008c748e8f00046364649800231a22ffc00118e116860008c888afb19b4397442d82aa0d7a212c14d03a90eae0a2835e8703)) (q (ReplayFast.packedGroup 6 0x389c2a7839f21421fb2303c0b1085e02f4274859700b6016402b8015095e146421887e510ee1e6c71e85c70e561c6439d8879107e464c71285430562216c12385170516384471b81a10c0e38c408586df21251e6e05e80bb0172397c4228247093e0a2c4088f470f361cba7a3c73b1f5220fa442c42f017a02c427688710d3615248cb88788fd7384c713851b0b6e21c20f1c06f00ba016402b824d1c860174055c05900ae02ac7bc8eb70a36052c0b287ec8157016402b84351d72147c0b291ab0fd901be03781e3110a1fac0554f2783ea0bfa055c42f086610d479480ab1e4d3ca672f8dd29e4f00042178d35817a02ec058801f2389180665491c283c701bc3f5805900ba078c7678f0b028e033c7bc86011a6a3e64018806700b201747678f0b0342051c067805b1e8a02ec05c87550f1a07641ce824d1eb61ef41cf830907323e3a69ac1e307b210e2422c0bd016212748cd84e883c701bc21b888503c62114000805d1b9e32a2422c63522bd078e0378437110a1fac055842f03c601746e780b1017a13a400091c083c702c421780bd09d222143f5806f0156000472f81e28fcf00b43ce40ab80ba02ac42287e70b8609347ae4845886a170c7c1824d1ebd02ae39b842f017a02c402d8059009a03440558433086a21142e18f831f363b4c12384e91e523c4c242849f005e06848e48e8a908b170c7a440ab80ba016c3f380ab0b863d1a3f3c5c31ef502ae055828f108a034402e87e7048e3c9a3f3c14b0fce06b41bd47e78e7602ec05c805d23520e641a187f881570a3c42280d10e7602ec05c805d01561f9c785814b1a6a0c24187839923511f9e14787e70fa5211602e80590b863b42055c28f01a21cec05591cf238e21128e7c73b017602e402e91cf1e16052c1bd8d3523520c241cc51cf80ba016474b51c7851e034439d80bb0172017402c839f23520e6418487bd1a6a053476751a98b863e42850ce5506860e62037c7eb00ba016402b806f1c8739247068e4d1c420594303406f910a1fac721806f016210bc05e84e9235242848e38ca8a35302c421780bd09d2008400a91a8a39b00547f691cb8cd61cba8e4c28f03be09d4054808908261d7c86f821e80df22143f58e4300de471c2e190a12381471e02e8057192e323c2188c8aa14302f405c90a080df10bc72f849d093e22143f58e430b86091c8ad91c71fb2015c0378766a38f0aac14580bb003e09a28c9c877107e0abc4084e5f8042005437586e90819390e21780bd0162017402b8e691c9e39948c984311cbe091c8e3872b0e761cdc126883f09d221dc721849f055e0a2c40851c780ae01747328e690862397c3bc8c9b085e02f40588ca90e5e127427447eb910a10bc3f585bf0b8a015c3bc8c9b017a02c471980570ef2326c8e0c72f0176007c8e051b9803a005437691b8a37f43dc00e80151bae04828dcc6eb024101be05e805b00ae0084659806f0edd1fae44291b908661fac2ad85590a4e017402c85bf1da23c340a387f68fe702f405886ad092613a23f5c433000210bc05e80b100ba01642df85c51ef63b447868de502c6051c3f5872f19520f8c274866d0fe546e644285bf2372149c21785c5237e156c2ac87f6a37f000405e80bb0162007c8df8dd5238b32a439791c389d24706338866304d546fe0008021002a1034204857d8dd215f28decccb050d46e6000842f004200548dc8515081a1024374866d2377171439751b980b216fc76581471e1146de31a84eca34b1afc17d4e33995213a2442c601085e02f40588e33110e13b43148885234a14dc43851a59c66409444341e3893a1cba0f0c1e303c21b1a303c1490a3a1fb2300c5b52349039e3758ca881cb0a3c026913322fa1d0c303860101ca039c36347d780fa1f5a8dac29506f546ce31484eca3631ce48ad51a59c6646942dc51af805a412a8d6ceb5028e3bd28d5ceb9028e3be28bfc5490e19002e8bf800b083d1fde38687f6a35318d420551a788e219728d2c5490a6221e28d1c5890b5d38c6322824d048e17f471e8e312343077c8be4d89817a00846c4519f8786118a446c4f50a11205e40b882703ea22328cec1f50be1466e01080150cd217d42054d898cd2197c23e46a7852e0a3c72886a71c75001600880051b1146661f1850ea32f18fc43b51958cde1cba772c1471e1535f61df8d7c9c6702f405886430c7e13b23f8cea11c66051c77247e98fd21fc4438854b10911fc629a853910951fa63f887e90a621fb28c9c05d00b2015c7348e170a3a39928c8ce4d029238328c7c0571c414636330847ca317051c77d5189816202f465484eca30f3dec3028f86a30b051c77b51838cde08447f4cfe9060d460605e80b1224d45fe1478008a2fb0a3c18247418e82087a8bdc2ed06e145e61df8431083145de0ef9175852e087a8b9c517024102b620d80ad043d45c601c80d500f145be2628426a2db0a4c06690b6a2d7161c0c5416f8af605ba099c1a701c604ca8b4c3d50dc9459e05883c7009200a28b2c5891fb5458e20280470bf5458619e83b6a2bf008400a84df09b2102a8aec083032d456e391872ea2b31bfc1a2871ca2af1574815515587c6454e2e685eaa2a31af4285514f87c217aa829c71f20a60aa4348514d8336010404f514b88e212928a4c5cb0bd5451e2e28516a28b19dc2e8864aa287) (q (ReplayFast.packedGroup 6 0x6c72fc26b018611f2002c6050009390e0bc85909c7f01f48864e3d816a02dc135802708f938de2638e33854a031244cc5d10ca1207e302861d1131203e407881e90af07d42f6481582f22a22407cdcd101e19b442c480f9126400440786650ce2215a407c80f0cc620526e4c2ed065920566e4881490471cac41148579b92215a40fcdcd103d20962ac871c9047145c36a871c903f207c3368663104a37244114e318dc60cc2714c2e706e1389606c80a08e83130415286590d25001600287409c230f948584e0387ca421a6bcc70108512eae83c85ed0b9a2eaa6bacb7b0cee2dfa6b8cb7b07c22eba5d6cbe307ca2eb2436c02d10d903e607c916a9a6b41b40984ccb83be0a5410e4cbf81aa35c264ac03b01d2054c08e4a8989f2163a442c1b7024921e62ef802890ef184c8b745a381ba168a277c1eb09dd21b606490a900cd21860f686e50cb609c2422c4bf234520fe33185e108de1972408c73723951a460dc83988d1f1a3c06186908fef1d243cb47f38a5e14d429d8bd4807f00fc22980788fdb1fb4430853310b51fb629f852d10e11fa616b86c68fcb18148ba47e18e661cba3cdc79704391e4e05e8021002a125c8c6840a8ee316240c247638dd61b9c2b546a780f601fc73c46078eb6021a300c1af0a3e04ba13fc27503be0a3c3f0827f073a1d7c3c990df21aa087417b830906b509fe13a808484330abc1d440e587c614ac7cc40ab835a46d2037c1a1070101960e182b280c706840678064809b2a243c5400b8cd23f7a004c42f0156002413f80bd001202c421784ed0016015c0ac8c831951002600580ab00de017402b80630432180471380570012093470f40098e3617143a3879b085e1cbc147805700b238240728747095e01343f286070fe6380c2fe8e2900121f22300c2190016463a10cc06300160864055806f085e017402b81a50c0205646418e491c8e12bc1df87630d4e1fa470246a78eca02f40588057009a007403d80cb006a1dc4353829509d239142428087031a063c8648e188ec7015c02e8e4900b2383428f84af017a02ec3e2841f0bfa18143b18e508c0302ac217879b0c02017402b876d0b8a34d23f4c5c50e5e1f9639580bd016212848e684e88c0302ac03787e50e8e1e6c21780bd017602c400f86008fcb01bc3a380ab0f3646ea3a3c597017a02e402c8057004200743908747196640e428f87b910d91e6e00e80150dda1bac0b181208ec71a9434b4607817a02c4393872d195213a4336864480c7002c055842f0b8a015c02d8c7b0ec634d2005c00b000202ac02e80630c0e17143cd8da30e5d1e6e2e2800102c646fa303c0ab085e09fc0058001085e01746d1918884ff058c13f4315861e1ef2032c1471996019a031c42f017a02ec058801f0d5a470a006c2750111002e10c80590866002c8d680ab062a1714303800b00ca018c0a284330002086403791b90f361cbc21982190016051c02d8eeb00de147c0d784af085e1fcc782807f078609340068eee8f37121402d8059009a3a9474a81a5237e12847358247049a3a748e48eaa862b002c0a28433043202ac217827f000210bc6d09188801710cc03784af043202ac21780bd0162017402d8057009a1e6c0d7851f0fca3cbc18a84ed23021adc8a18f4b0c0a034400587ea862b147c29387ed0ace0c523f2c0ab02c601bc055821908661e6c28f87ec8f37149c02c8eb50e36058c3fb4607885e181c8dc8001017a02c47194607815605140b18433043201bc21780bd0162016c02c8eb51e5e13a43f286b71e950c56386887884330c54055842f0a2a058c64a40e580b2015c0d281af1c11003614780d1009a1fac85b8063216a039420f800d043243321bdc1df04390c562178021002a0c54206884500ae056472f80ab237602f405891b6862b145405541e388663dc2055c1e300de10bc05e80b100b20134303800101561fa418a8433086a3ca41bd879b1d5e3b24068824719523a842748e99005e121424f81a5239239b23cdc06f062a10bc0f18607000202ac3f48433086a0dec28f842f086a10cc7948001017a02c465484e910ee1e6c6ba87e5028e3c1a1bdcf29017a02c402d80591d523d0c28f837a862b01bc0f1860701561fa4000842f017a02c402e805b00b20c547a28ea71ad610dc28d8f4106f732a41bd431580de078c30380ab000210bc05e80b100ba0164026831519ca3b3c756843701a20a3c7638ca9048e13a474f8e97092200bc0a681a51d9a019c86c874e862b01bc0f1860701561fa4000842f017a02c402e83151af23d6c6c588450a361cbc359837b89d21e6c43b43158c0e017418a814b1dc90c56147860701a201bc0d780ab0fd2165c835837b06120c54408851b0fda0d643848878902301747c785c7017602e439d83988fd3000421780bd0162017427687e9102237846544811885e1fa405e80b109da00042198f2919511f96257804d035e147c3f287eb81a20a3c0938cbf0e9e000c03347e9885e1fa444285310a6e0d6444340ab8c0e0174055806e8c0f017402c80571c8601bc30388110fd6146444247eb80ba016402b87ea902310bc02b8c970eee4622303c06f00ba016402b86071cc6385428f887a8c0f01bc0f185970c0e1cdc2e346078b2e017402c80570c0e38fc709851b0b8e02ec05c805d00ae1c6439d8879107e) (ReplayFast.packedGroup 6 0x1c8c7fe5197817a120a7e0c45d1f81464e0b880c4a31f14b42a18b5ca31b14b45fd51898a5a150c5af4f0795063c1c32886bb0c4228fc2a18706a3030cbc8bac1b301e20612510cfb1144145be2608694931714b44c5516da34a1c228b5c5cb0fd141b625a906ca2bf3e8c60941978396065a8a1cc39226b3e8c60750e98e363882870c4f50fd143661c7832ea1af1b9c8ad50d597d641f460750cd8dce1c8c37283710dfe0e62862c357076d201e2a08806a15314cc2a48b48a143309462e8b85182a10542cc8f9ca12729a47d18a6094cb29945368fa314b541b60be848320c7009481bc01b02453ff63748ca89bfb1b9c81b46b584ae1ce416484cd0906008435a87231bfa1b3c26e8cff06e11ad61b683b882fb1ad40be4fd383ca084c05d4eef9b362bf235ac09903361ad4234846d02ee05cc7774fcf99e20592777c0991dde0a2c57c82c31a2d3bbe0f28207017520ae37390628d6b0264319c179033505f60be858f0d9a1b5436f85010c661ad44158beb08d228bc88d846d08ba3bbc7ad80bb03ca17ec1fc8ff30c3a2fbc3278f498cee2f9244bceef17d520ae236845d17d640f439b873110563d6c44b80ba9057366c4158bdb179a1c2e379870a9057366c5dd4609882a182235ac17d0c66446c2c785010dbe1b5436684f108d211b422e882b0d6a28bc7a48f5b017607942fd83d90a193d267a48ffd1b3631448a28c468d6b11b43908fcf1eb602ec0f285fb09321ad43974fcf88ba40f46cd87310e6e3f3c7e98c529f9f30147e78bf6a0d707942fd50078e0e40063798a60912f07942fd84990d6921ae1f19006905705f42c784f110d620ac39988969ffb18743158ff29ebf0b04145486b8d9a40f2415cc0f20fa30e205dc271017600a2319c58f0a021b8c36f86d50d9a13c4236872108ba096c1b8872f105618cc399886b08da117444b8f5f00523d6c7a4cf051bc622766cd8c52912f303c7e98c628c67096c12b84690c6628bc236845d112e21ae5f58eef1eb621ac014489788d211b422e889d1e923d6c014805b00ba187432885d1112d3d267a4907d1e0b366c603489d913a00a404b8ffd1e0a03141c7911315813ff6448838f2146135c2858ab78a7a14a45ae4891a0fa444c55b46338e6211a423684dd08ba18cc01490a31eb60e3c4488d9b17ba314c61590e9159d22464488bea9f9f14fc285489198c630e48748ad68c671174004889d1b36215431988909057163c12d85010dbe11b422e882b00523d6c7e0ca811ebb366c53c4f5b88060d9e10985fa82fb11740b3817d1eb60d9c7a38b0486cf11741b34f5b9eba11a422e8f5b1ebf3d1c44e4f5d88d220ac7adc4db0fd93d067a086e49b3f2c146cd910d15fd28ae6cf889c86cf2a0432886c306ce28aa782cf0510013d266cd8c2a9e8f194436182fa9e8317243284f2995063c1e8a28a7c92cf14fc4b3850a960b4434582481d80122072782c1f105fd3bbe6cd8bdc9dd714f429f8b749d5b366c5984d9f9b362242535c3e321611ad635a85f90515259e360865090d31bbc51d902d14fd219e0e488e690cb072c0c848638a622efa0bec17d1036218600c801704e202fc0c1483d816a02cc13880230305206e0758122901314f429f852916c1201e29e852911e5064e299890c82fb05f4234846d0302096c0c987ed0052201606f820705152006161828a83270054091417d82ce11a423680810932025c048817d03261fb45388195221a259a3feca6b1b3629b23f6c25702fe03120c9c195100905f6141808102ce05f40c98a57221a2bc20c9c1670e4211740c0825b0052219c4008d9b10c61ba42fd872f0ba6219442d86f70326367c41e41938e6a21a43f6870682fb0a0c04081670e421ff437485fb0e5e05f40c981951011064e2fd81ef0b9211740c080290ca222720bec1ef0da61b842e486e90b16059c390845d105600a40c080f102fa218485182a1103619440c947fd8102201c3fe496b8a1625a636282fa901344344b6480782ce11744038195221a25ac6cd8968900f059c22e825702fe031440481951b36201a404c195101128be15286948ffb02042c581670e421ff4011801d030203c40be80f7214609c41508ead103628cc6cf895c8327255c51781cb0325206e39a8a851dd6206a0c9c19312ad289e54086510d8617341b38a269dd71bd4377833514493ab639786e70d923baa3fec0811dde1ca43fe882b005207b4377881b0e1e1cf240dc7351d9a3ab23fec72902ce117439c87310ffa00a40f686ef1d9a2a0438386510b9a29da3fec7fd1b3e206a777c72f0d921b3c37390c9105600a40f5825b1ada3bae19a8ecd150a3b967d88a249d9b14fc5424ec78a7a14fc51e4ead8e0e2a12755c1cb0b79339e0658ce6990b082c6424c91834a32423ecc0cd0fb13a9e03d916c9d4b0f848a44d0f80a6435a212c0cf0849342625c90e0801b00cc006416f835605ba683c02f21a933ee06f90c48fa3034c3e847c980aa1f22422c1b71089207e0db87708f2b0d5c89a428981b20a22301c0c90c051db603e871f0e4201fc6848ffd1a0e448c67d87951a1e1b64368881e8e8f1c843918189004a1c7c0c380c1090606d403040b98172015c02e876d0e4202f43a385b30ef13a7e3308fce81f306dc07c4d65836e359274ec2a11f813a66020809c9cf338f404f8e6b8032))))) (q (q (q (ReplayFast.packedGroup 6 0x29d64f98bdd134307d4881498b83ea0f944c589a50bde172c31289a0931717bc360898b0a1127de1e9916893c3278450583e50a1a13cc4fb4a498106122a513cf27175126ce73c863293033f142c745c9912e18d42e489b317d611746cd8e790c6626024aac1f5105d2266176838306e1193e3808dc88b93225c31a84ef1456117431f89b3113217244d28bb1189605e41f2858f09e214322e4cd9b0ca2193c4ce85c90ba219d40bc8a75188922664d988970c6a13bc5138a2b08ba22644ab81791491226632786511b3619d42e48955113205e453ac61d0daa163a4d9c897136639ac0c6812284f7020c13d4a279bee11747a38a269493163c1e98f409367008c0128e5e891b26cc53a8a4907ca020c24650cd845a187285fc3e51e09429e06c809ca127173488f48978c6a225a820c73722b540b628081810b1d3f4e22e8d9a9e8312d423e4a7383e217c244cca75113229ca782c9690a19225e22e889715f31c8c6fe817d08ba2be46cd8f05144e2ec460683e52081289e513852d0a86137c5ae4f059b3637dc6e0cbb107ca143a57cc45d15f21cdc85f8df72042301257ccaf9144e367e8c98c2895f337dc614907d18092b8e2798ac187ca1422532c72305da426a515c3cd097a11f2513c53f0a5a2fec6cd8bf691030b5c27b86c690972c947d18b20900b424c53847fd8012212a3d5c73521ad1ad630e86448c4312d427643118dfa1872073c1cb038e24ba05dc0bb01ce465c57c825b01320b1c28a84b509060f547d7810b0dd61c8c397914704ae0c442b984d723360312188c7230dd61c44372836f03350b1e7d78517078e0956081802881cf096c05d919715f23ebc37587230e5e1ad41ff914701761ad416380e704aa0c42163c25b232e2be47d783ff1b3e145a12ac723105602ec12a86b504b6465c57c8faf07fe145c29382570dd61ff416387ab0176095431086b48ffb1c8c415845d187e30547d18c248c431c8c41586eb04b6465c57c8faf08ba201431082f506e20e0c3818f408fdb1bd455e47ab81761eac35a42c78ae60b1c07f836900520f5451547ab88ba1c8c12d919715f23ebc1ff85170a4e20ac38691b88d6b1c8c12d80bb08ba1eac3fe87e10fda149c35a47fd8f5602ec44043118dd61c8c18847ab84b602ec39187ab0fc21fb4293870d18c51fb68cb8af91f5e289a3d5c7ab0dd61c8c3978dc10e7a37043f6825504b602ec8cb8af91f5e095c22e87fd0ae60b1c2b98c3906d2096c8cb8af91f5e1c8c6318ae30dd60f5437286ef205a2dfa163c37105ea00a4233815702c606fc1d982c701891ff62af880505ea0dc41b9838314ca318c3fe893317f62b0416b812921f537063f68d9f8dd61c8c44ec7170e5d1fb612a825b0176465c57c8faf2056145c1e384830052030407f8d9f0fda227461c4d9f85ea095c391882b219a18b480647ab84b602ec8cb8af91f5e1bac391872f0e6e1eaa57cc01b0d0122764d38949039216f2433c86712e11eae05d87231bfa09545138c6304b61c8c44e8dfd232e19042b987ab15c703fc01447ab8a4e095c39186eb07aa119c0ab87ab037e0da4515cdc10dc9227600d84cd090521a606083988fdb1fb45158b690a9a23f23f6cb7d186e14c4606425584b602ec8cb87ed1f5e095235ac89d1bb63c120d4c517078e06a212ac6b504aa039c05d87ed0dd61c8c397873d10d2289e2488516910311746cd88619856301c7d18c1881cf1c8c07347fda26a30823f6c0170036429c0c246b58dd61c8c05d86b51faa1fb424180250036061457180b309d9095605d825509061fb6060873181d6061212ac01b078e3bba05dc4f908da11a42c787ed15f21cc404c817702e6045405d81e504aa2204145473189f2163c3f6846d10c21cc41ff80eb01763f4c0f785fa8e631cc427c858f0fda1ff241ec33d06551ff60b3845d1b3d1cc639884f90b1e1fb4430816708da1c8422e91c5107a1ff451383ff0a2e21a62ad8b048ffb2184571845d0ffa03ac05d47fd8dd607bc0f281ed1fae1ff47ae8868907b1ccc41e4eef8a2e1584582c0eb023520f627c858f10c22b8c234883d09d92b8e07588048e6313e42c780eb0e421bac27c858f0fda21840b3846d08ba02ec40281ef03ca07b47eb86ef238a1cdc39891c7160a366c6158d9b1dde40b45714eefa21a3bba8e3c45d144d4716375903c95c744345714a2b8a9214dc5fd48318a663ec23f6c46908da11740bc818106da20c43f6485180122152418c4f9002a2014515805b00b221441ff85170a4e046c0b1832b20da00247d88830a0db0024429485190a2366c004884c90a300244284a2b802a28ac1ff85170ac2046a4b3c2830502094a402d02b0abe046a3f6c18104b61fb40148091100905f60be906d0132259c86891c12387062c0cd51c18046009413880c30905434605f90d0a37f06d41cb5143984211748a151b9983e30dc7d18c0ca36f009400d8120a36b18fc6295025a04a29f24b3d06d02fa259a794c52d0a7e2fda4b3cf2912ce46ae22e8f469e53095c04c919708ba308489a8f29187146a626b80c49e533ca40cd51978042465a3f0c6e70fc1468e2998bbaa32714a46024fc1858a0a2a794c4b509b6464a783c3d922a5259e391845d1f821ba43978ffd1502259c3998a851e0e295a4b3ca571e52187c542896714e1466e0b8819a9ffb) (ReplayFast.packedGroup 6 0x2ec40a8951112206a422e89830c3e30f48a28c32930730fc241d115158906a60d4847f131612020d4c3ff0cda465c44c8ba3016a030c130848300360f4c0d4845509d9224640a86390dd21c8c39e872f0cda12041e983c70c4e30fa2c5c6ff05da0dc4277817102ea162a24bcc39092e26541e98fab1305125e61c849717d6450c0bc84690b1e1b8c1b8895d003e402c851838f112126564d98480832f020c0cb497d86e645ea4a8cc39092e435249dc2af0d3d24ce4d9866d233523560fa9078892f450c40a84f90b1e059c37580bb08ba2f345d9893311aa0f6424b867312a2122449d8bb092a312244be449787b21bac24b8951136224ee49d89ae92a325448ce899a92771cd48ad48d5a28613e428b893317662f342c78167132a290c4d78561237228540c881c91276255446a4a4394263c9c62549a78706464a4cad143102a269a499cbb3179a450c40a84f90b1e059c5028c37184e290c0fa893307b24672499c4f922ae11a440a89950b1e02ec28b8eef0ac2011c4998493186a1c8c27680df1a0220ac5944d01855e071c7714bb3a286205468083d907fe2ecc50a9087134d340605d914309f22f3428b8d0118c615742724d01a28613e428b8527102a2f3468087230cda318c4d38eab10562ce2680c639186d2f368a184f9179a189c1ec8c4d233a28525e6d14308ba2f3468083d909122eca680d14309f2189a5e6c4f907fe189a5d7c599181d29161e384809307308422e91348b931bcc38440bb8042260c05d417d8df645aa05dc0bb228600860be86eb0b921cdc27c858f205a20543918d010041172631f85c8935f219459c45c982fa02ec2e489af102a269c27c858f02ce1bac8d8866b1766291450a4b9d8cd6456a4d7c0bb02fa13e42c78815134e30e44d78b3894872e744ca8a45140927864aa8ad48b9302ec26a85c9187126d6299854916b926c6625919d14251726631917f16fd02ee31f80ba8b170cd46e48347027902ee2c589830b16255c2e480bb14de162c533845d1f46297a4d6c10b0ae521860fa8a1a900b1c042ef86e4817705f433485c910c202ec4f045c9900a26b431a85c914f108be36f86d5045d25767ff8370900b26b42c5845d02fa257440249ad8b1626b40be8481078e0f4c31349ad9fa626b2362c7090de62fd217ec6c505f926b60be886112bb19a4375904090c3162c22e863510c1254e37886f3181508be117861c8c4f145c2938a428b1705f437584f9102a163c0b389ad236219ac334858b0c4e256c5258a451369189e2c5817d135a1bac8d88667102a11743138d9b1339189e2c5817d135a189c37591b10cd6286a313c17d135a162c4d086eb236219a4333866b141a2e9c0418bcd174d162e0be88150b1625742c589ad02fa13e42c786eb236219a4333866b02ce189c33485c9949a17348a785c88c4f26c40ca458b935a05f42c586eb2362199c335881512a5162e4d6817d09f2163c37591b10cd2199c6c4866b02ce40b48d290350b1617345d789a1229e189c4ed50358dd646c433589a1206946965d48a45141d451e27c8517078e3ab6024840a975f44545504a43a34a1c1a516c6f1175d26b631a91ab02fa20544ae8ead02fa205427c858f205a26b4519914709f2163c4d7c16710c926b60b38021135e21945168a451359008625a847d004e008400d811b0ab606a24d7c9af1486291604181949363291404189b0a36b149c28b4ead9d5a05f28d1c0d323413ab622e8ead0cd61bac82084f90b1e059c40a845d1b3630ac432899ea0d714cc5df417d8c7e05f2735c6e70e460bb437f86e497472924135417d82fa2fc40be862920662f924dfcfb103ea26fa168c4f509e62fca0bec17d05a219a44ab4b4187ca22323f4c5cd0fd226f257cc3e507c62d02524c5d920d5260e25a898292a7254c4cf4a2780961032327c22d0c9d282e2968c0082fb18d40be498b8186009c135498389b211fa0bec17d13062a046268f271429260e31a8af8891b309461f8b8509ea14f4285417d8c6a262c4c1817d091a46d4881915503ea276c31e8a1a93c3268450d498ba2da12324c1c2d112af12d423f448d9fa618d453c42d1891a0b44334866b08ba26cc4ab8b8b130629244f6495792ae1234168866717ba268433589f292af295c246c2d10cd2199c335845d1366289c246899b12ae25444c5897c891b19a4333866b1416123479389e094172e8c5248a0a944f11746cd82d10cce19ac33489b3133e289c7358083179b11742454a27979a39ac16886690cce289a735c2d11cd6424c8d151b985da0e0c37f834109de0cb28d1c6690cd62792735c6670cd6283a2c5c7010e4622642c58e6b03da29940144f5d8dfe0d041964bcd88ba0b443338f5c85a318d41684897a3462f32168c89705a246e28e3c533149d46e652b8a7517d5466e0bc858f0dbe1b8c3e385fb0932066a168c63505a145a63808330a04b14f42948b629e8f14b42a18b5892a726844a945c98c8228fa168c5c9112e0b4481291691e8e3c9c31f8a12a32713bc6e45169a22237dc29684d917f540962e491ab05a34094540408b85a2022a812ca79204a18fc5425025a2d2409252cc52d14b145a63139155147d4096812914789b229c2812c53f204943ee1168684a1af07d417c4fc58df21c22686c1f51a193d1e31f8c4a8087010c0514e5f94ae)) (q (ReplayFast.packedGroup 6 0x8c28181170a22190c316899b033602042078a11142a2864559c6770c99266e3478ab314862a047cf899b1505438e59890151281266e33b8a7c860b0c146c644978e46438c4ae430582f2266c0bc830509f246a408484f10c8606a42c88497239246ac5ee853d0a522d6a8e4c17923633f4c2c851ab8a162f7224bc497150146a60bc83050dc6257400c87c70a0213e47c08120863305e418c8faaa34b1b8c36a872b23260d1c38e519b88da199a8c9c17923250c160bc85931f5611a4182519782f20b9c8c9c4831062164424dc49b03350bf617e85808c9b1734326517f88420f5a680c0191a0145ee26491a8952b009c2814a3b8c7e19ca4ebca9513ae255451d516b8a7a457e1f1888ca2af19cc39751438b9a44d616b84f7160d3ffe391895d00463ffa81acc7505c53ffe013850303d93e061a887809ddf0b9c1a69034979b066c5d1c04102412d6653088cb144a290c2914b499dde2d2429a88f089033fb40cd41a983522e8c0bc82e70f8e1e047c084810e3238a41d68bcc91ef3ffc5ac852f11ed3e065d18d8d82f236347c050fb9cf2066a86acbaf0b2542a60bc8387229a02dc71e85b11c85428606084e6a13303d409f505d818213aa5d1c639174540d63e383069fff14ac2a2891c9ddf14c42a5890c926713dc2cc8522890741741b841cf8cee30ca0d4c6390352073c5d18483126629545378ecd1ffd24ce49981a90906444452b4ee38e560eea6c6c8310497092c8a6493394e2120e0e781a91746120c61f8bf11dde3ffa241cba31266120c0bc8899035244448898ab089072e8c0bc89331132120a499cd8d12663b8a7ffc1790b72165c7c0c19b1cf21642499cba31f0224ca7fec39920213e060d48bf10b2e16e4777c52918293b8e6c68c3e9d8f12fc23e4d8d9b1a4444763493382f224cc2c84ec78c6a2cb45048fa9187936360d4863513e62c747d48bee974718ec5d14b938a5a2e4a5c3c533170d2e8e5d181a9091b12345f84bb38032009c2044ba383523d1c3864a398dd2174c84c4a358dea1bc455444038cda006c04a84030b7525464a88a3d14de14f452a495192a23b1c2a48a3492a328e42a18a50839f073c4a88179133720c46a349518cda466c7214021975e00820e7c1a917460fe42b5840307e63b8c4a88fe5039e2ecc7f285f30dd21c8c37282f506a604820e7c40307e6073c6c6895d133605d4848805702ca04826c6c2f502423fac6c683b3049e059402c9091136536361c2838706d633c46c6805702c92f5600f8261018920265ea8809136224643f98bc292a33b8c0d48ba307f20fcc44c817102ea13bc4a88d791dde3d1e5ea880921522fc25eacbd51e8e30fa5eacbb917aa14dc5a54eef913205c40ba84ef12a21c043778eef0b5215ac38390a09ddf22640b8817509de25443778707187d3b8e2408bcd8c6a1cf25d1c63b1ffa2e8c5e68025003606a40904dc98e0e362637a86f115a52f367fe8ba30cda06a42dd8095011e2f344cd8d018046048261ac899070605c4613c13d06552f3605e84ec9747120439e81a90ad619b45d185d70bf6091c1228249076605941c1838719e12e8e33685bb011e13b40618ba2839f073c5d9c6230e052ec627b852294cb042c5328a6f14be14d446449ad935a145a5d7c4bf0b612ace55988c50a6a28da559c54b0a62231a0d4c6390351290e534859914c106a608b810b03522a145218a6594ca29c2120c3b704820ee2532c54d0a66231a521c70d150926ce333837093631534299854911e5266e333802912d305d44ae46818d0214ec2a78b588d0323dc29b891c8ccf0bcc17a80288b37166c38345bb8d0212922cec29b04d5166e37986f5156506a60d4848989f220540bc83198b2612fc182c8310b6107861e3847c839f1ba439182f30bb21b920d4c99b0e4629940d483ff07f6073c612866709c9073e0e7830507f60ffc1ec81e10b3213dc2988fc3168d0c161fd8b7f0a62303a0e7c3ff07b2290c0e781e189120ffc5cc41cf975e16ea0d4ca65035226c46128bf5021624b429a8c2117ea220c2de85b90b3616740e881cf164a46e455f82d70df604a418b831912d20a540f0912f060926c64d8810b1366149c28b84f117623054494854b0c6e2d8a5d8c5990a6a3f0c48549b3981e14d44a449b19362290c4d98baf1732117c60a8c13228a187c6054baf8b323e8c27b912908be059c44c8aa10216148c48549b38b762c844fe8fa9182516ee2cc8fa30b76117c58981d10216242a4d8c7230cce2edc631845f1f4630520d4ca65035219b42528baf136219b439185bd136616645d8882b18292ec6590810b03a224a25d7c6391849122622f8488965314cc2a48b6294cb1c34299854d021624a2521cbaf0b7126ce33684a50b7226c629385170dbe1b8c0cc87c71fad26be7c08f73090e3a0a4cdc983187e1c8c3338c3d1872187c61989958cee1a72333c6671bf9262e38090fa93071724600495187060bb419a8dc9067e04f2448c4f10a2d06a60d484bf108a16bc418c0bf037a40420d4c2f703511206374866d22b506a6448881512a202ec22e84810176254444881a9102a11743138fa3184a20c455f4627a2262af20d4c81508ba06a4240c61f0902451460e8fa3181512068af8c22835306a4374872308ba1cf4397866d09020f4c1e38a650c4e31948a28c5c9123) (q (ReplayFast.packedGroup 6 0x1bec18c88811401279648581f313070b5486b490b83e60b9c4854891a0f230c20f9c89103e6260a43cc5dd10f1224601081f3187d20164028028911305e41b8448987b222420f9c48913ca1534299888903e63c9c527c10b11752796386848891132794444802114ca12244f28889004225a24f2c4891112401a4d3c33d134d266e19e8fe692d314cc7668a4e923b14cc29f89e6891312240108969123a22640b3899a93c32a14207c40f143525a6010848907ba25a40b38021133744a460a496986e22cfc1b990150216253a48ec02111121224485891d0b9a440c0fa89c3226a27ea48ec9e11425242e0108a84911f04a4748448987ba00842448c249113045c0f9465183fe082c014460795ae2554540424b9f6227120f9c1f322220f720f9c1f307ba06a45f58e5f0212092c32841f387ba07cc8888606909711742bf48299dca3ec479389c48c0f27cc3038a5703ea3eb43cac5331789181e5e5860702ce44a45e246078f8e181c084865195623f1c48d41f387ba44440bc87c713e62fac0f98ab10c0e16064d08a5683e72fac0bc830903e6120a1eec02103520f74629452386a63802207c95515b50f7601083dd14350c66371831887bb0084631802107ba0f9e4d08a8487bb00841ee8c3e84970b9c084824b081d0f7601083dd0a46160417383e68a470f7401085230b01181e19c87808a47042401081791c520dcc2914581984a0424882894e8a47253c80a8b3e881f0cdc2778c3487cf05e43e38ffa87bb00845f8435793c229fa188c7b50eb50c162e684a285c3151c296891c84fb2b8c5cd422f8cd2456a0fbd0af118105f61f283e316850086010817d035230aa010c17d187205f401091b9045e05f40848117180224dc8858bd6804300840be81f7182e44245d0424b804625a2117ca09158a255453841f782fa28240be87230a062cb424285cd031a08bc328864d187a086433d8fa104f2068c44481f701963644303422fa15e30f2010c17902fa1b9c0d4822f0e6a3bbc8ad8021063219cc36f86e320160dc44ae8387070a13bc00f80c508d2390c26384c3062209f2117c17902fa1c8c18c8d8d0dc6140c1b8895d0546402c1258ffd17aa11a472184c7098608bc13ec64d039f073c61e424b82f207ce41891b082fb07cc8dc81a902fa103c1828c071832313453c8acf09ee166416b912f188e148c37e894110521e545ee402182f20c643718371070e1c8c01085030496390a0bec2e103e646e40be827d02160d5c6108c0f15ae24cc4a443798c5a30721abc5cd06ae0de427b84a3134227121bcc9fd12aa2af21abca0312aa2afa13ed1b904fa30846078beb0b3220a213ec7350b9a0f741bc83e706ae0eec15585812166059c414827d13f920a629485b88b032f1489a8ab087cf0f9c27a91051252236c251c2d7160d0f9e5e28ab11762246a1eec5cd06f216644d089fc86f32fd455f8bcb06170b5c37d830a82fb0b840f981a90e4605e418c84f10daa1b7c37184f90a020dc40be8503215105f60bc895d003e13bc1b883870dce1cd48ad91b90ce6402c85184691c86131c261831106f2303c56b817d18b10de639a82f7179a0d5c38e85270a1629d2170c1f323720de45308a2505c229a427b84a316b10b8653086fb1502173441688290aee05e418c84f10dc613e44ae8a5703ba14a42848d9b0d8e0f941ee83e705c219343a284ad0f96118a1bcc1f31dde05e408b837917ea41f45e5440f83e646e40d48109069a3bbc20781790b5230646038acf22562502207d091027e008c1d4c2f512b90de60f981091dde059c08b9129178a441449441f3860a06a40f9837918322ea46269119180d0de60f9830506f20ea4207858088c30f8c5c8440f88c2103c425863f18c1212e22f8fa313422982230c4610dce29344258b9913ca07d4894882f02ce3e0455043a983e60ea42c081091096223c4a491191251223e0e8888f0b324482447d109181d212e5cc890b0b32407a2c0c379060a1602387c2350661160631f8c2287530ea418281f316262ce422f884a87530c141bc863f16450de60f98305075211841bc870f055e16048848a8103ea09da2c0ca4d03ea3e821bcc30507520de450143a983e60c14230810903e60c142c083a90e1f2794207ca15223227f21d4c69b0752059c2078e288b032fd449681d10a6a16f2230cb1316422c9488c8b38881f0dcc857437988c229a20f9c37903520c140f98167180e44a460c437986f207cc0b38305081e04242c08a69225229822c0c461225226846074461934230821bcc1f302ce1c8c2818305081e0ea41bc440f93fa44a450143a9875208640e8892d225224a21d4cc232252304a1bccb2522522c820f9c70f081e0c140d481090e46140c24286e7166229e46288c4d141e223c6038c190b3213dc2c0857f08c207cc7c08ace83e70abc41790af075207cc1bc87d704f11c3e2078109060a1c3c39185030dce266c7c0c2ed0dfe042c7ff499b9336444c56c89c5055e09f60fa827d0102066a4cdca8d164a2c848a18b388e1f2984251c10b20fa295a207c40f05ce0b5418282fb1196298429a8a4314664064465440f881e0dc41b981a921c5103e4ae87230a06103c0cd86e7092e008c00c87c713363e048b984a30e1e456a4cdc7230a06103c3738713092d140e3348dfc881f0c142d4895d004e) (ReplayFast.packedGroup 6 0x424440c881117623162a1854f121922ee4408b550a8e23ca440c52d0a6e2d5240ac8bb102a2d742a78922902b22042a78814917714dc29d88fd13422312440ca8f12aa28da414c8290a5a151c45d482993ce14ec45c48178b92445455148159342231a1bcd18f169e14dc5df435792d20de44c183568f27124c397437983e6149c01087230fc20de43c988150daa27a240ac0210a4e134c399871d13fa276c29c835911851e4e1bc81f300421ccc3c9864313e6252483b859b11011e4e01087230fc224bc8c9437983e6149c48580210e461f843c987330dce0de40b888288f27008426984f9102a205c4fa87930a2d242e01087330e461f844b481f30a4e26ec4df864310ae41dc2cd8881234a242a4dfc9bb0c86268451f852b14c126ee2c089ec93731b8c28b485790ae248c29588fc92d307cc08b827d0a4e25a4084840e92d3008426586ed0e461f84399919706f2171c0b885b2881f103c179c58b05e525264a488bb0a5622da4a4c5450a5e274a42bc5450a5e2d72418cbbf122a14e45a7458b8a8a14bc5b1440f9786246429c8b5285e72404295892684fb134c010424b93e227ec29788c083e70084179873b0b1607cc4188ee51442173442b824a83e70bcc391802103e61bac39d872f1292103c339827d09c645340bc89d684fb00842ab855918c6286c5c2827d176d103e010873b0b1600844dc8559081d2526391802103e61bac179873b0e5e20c44b486731292008439d87230b8e137c26884e30d62166c1dc8385103a03124a4c02103e620c44a4496992d226e639180210dd61cec39785c7093a166c28b84f9105125a601089498ab22a1240bc11502f226ea179c70d106207cc3758021137226fc39b822f13aa1b8c17982ed0a2e042c08a83d90c7e08541ad8f1b102e25241638f7f13ea25a450981f514fd25a622f8a6712d228024fac1790b2527560f986eb004226fc39b822f13aa26e44ebc0210e6e171c2cd84d10b6526fe41889d7137d275601084f902f2257401389d490531cac41485c6902b05e440a859b090527a624e851693cb00844f0c73322b1275e01081f30e661c8c3f089b90ce61bac1bc85c702f205c441449d5902a416c2c9486190c2440c63149bf950a218417f49bd816a02cc1cc49bb8dc6466c2c949b983e600842ac883118c600842ac8982936b07c4858435786ae284a1bcc72306f1260e1f38a1a9293278c0fa8a4a91370f142144831822e07ca417c45f172d204e39d858b8706458200fc179003e204a251c3491c0107ce38681f287bb194418343798946066a185c3e507b907ce0f9830b06f1128e250872e86f30bb417389e08617162c18582ed05ce190c4f6837905aa0bea1bcc2ed05ce296c27983788617008417682e705aa20c44a4830b0c86226c4c184a28617173453484d3105e27d418589ba905f07d453581f5105e2a424a4c7230fc224be371890b82f2126c2c944a389ea173444683e313a6128c4dc489b89ea17348af8a37160e2872304c6770c1120c6173858113e50de628483e313ad07ce1bc858b17e220c40f98b41176d20c60bc881392ba0064240458b80421c8c51d87e086f30de42c5459b82e220c22c5cc6300422fc48aa84d3170914961a683b686f300841bc85770b1646e440981711102166c2698beb181e2b5c5bf894909ea1bec0948525082a18b462c459b8042162c26987230a06166a440c73320ee20a626585b29027008439187e10fd312840cd459b90261fa437e859b22aa2acc5bd47e980421fa48aa8b632216240a409c02114ea204c52b459ba2aa2e0a2c5c37921ce1c8c2818bef13e62c747d081f103ea295c1a8830686f31c8c01085030b16007c2698c210b360de48aa8b6490271ccc1a69049060d1fd605b85b28fd31ccc2b3904c86f32acc1bc459b97922acc3168bc6803f05e41b88385070e007a2c5c7230a06166c2c58373071a0e3c00f8b25140642bc611459b80421c8c3f091930b36142c2798bf48b37008439187e10a06166c2c58373071a0e3c00f8bc913d242bc58b401f804205e44ae900b003e031423485a51c85166e8c98bca87bb0f8c5a2427d83ea0f8485841f384fa2fca0d4c4db09960312010c1f3035200846154319925e14ec5fb42f98a660be2010c02103e606a43858c0685f3153448f4021835207cc0108c5283e707cc16a82e705f20c6453690d714090c6617c81f305ea0bcc371831911020f742938517021604541ec859b12d2204c45e80290a9e0fbc4ea459b92160c621eec88105f207cc176859a86331fd41ee82f903e60bb418c8f2713d626f44ff86f509ea1fa23fac3dd0b9a0be40f982ed05ce0b5450f8a510dea0c648528a6285f307cc17a82f30dc600844148a4f05f2149c28b810b022a226c4da854d07de1fd4333489b9136251c014854b07de2df217cc1f31052279452982ed05aa26fc17c4a5393ca20a40108f271425279641481f305ce00844f28a7e949f20a40f982ed05ce0f74527853f13db294c555895513d9293e0f982ed07ba20a4510cfb115ad27961768a2092d307d48584829905222040f982ed05aa25a486b824b0a66153452749699052242e44081f305da0b9c0108a651dc920a6414888103e60bb44d0891d049520a644081f305da0b9c010896910510c6618c81f29103008448585cd03e60bb44f289c313f6)))) (q (q (ReplayFast.packedGroup 6 0xf6e02880551c2500e601c8b6483f7012428b4011898e1a52003c2750022001c3cb90c30e9200340fd85cf07b617aa8dec0411fd920560758814a3730ce469651b18d0e3602604cc09128614bc5f151ab852a088a4e9c6d513a500162588004a353032403551a5854a09c28cdc4b70855464601780688d2b0aa434a47a78f1a1e9a720d191029a051c75c4e0b9c1605340a38eae9c17382c0a48e40882701542098126a32f008c08d519381c604ba8c7c90d0235076e0f68268809b01340ed518b805a018a8bcc577030945ce39d83b88bff1d1c2ff514b8e5e127435880df09d1450e28e8550887b10f465c4d1381d2344a89ac3c30952106a897c02d00d12a3e37a86f3151d44ae05980c109d1078625a81e0a24324fc8a989469327005c4c95119836e060a888c1bb0281264e012840a8ecb1ebc3b249738cca1f82457c993115e07444b94a6b81e229aa7fcc03b1ff1441601d8120a1c7050409f80b3002e01e2870c4bd079a0b8a459c8b3165a23b40e48976916722cc4cc81c7126d22ce0e881cb1165435e8b88252a18b11c42c9506581fa00a2571c7070d7617b245ec6df0b1e164c1ea8ec68fab1f5445e853f117120a64f88a070a8223023eac54d0a8e27aa125c8290495167e3768ae282db167c0b690650fa942f638f8663105542a67d78516a14b0e2c1d950a1841a41c284dc4790b1941de19f83b2a0e30cdc69642c985921ce41dc504f892a413a808c3710d9e456c33186712021416e1328257004141360cc81848ee7013c3b95043895e45e2150c2a1018940ee25483c30831347e21b84871a3d07be136826903de1972212c5b7034a109280fc0f1103d406625a84951c4a027400d825f08f932360d78c8c945f1964517501581b212d424a809d003611ea803cf35061e3d9a18bc2df062d3ffe068806a9ffb0bb419847e781921f9a7ebcebb2316393a3edc4b103be1f6a7e3c16922513eb606781d321ba01a27cfc64310a1215600488a50c8621527c0c62f0e0521c61a981648ffb1ff44384f7f83e241e2443c6e10da60cc23fec7fd110e1bcc3fe8709110d3d6e71a86051c911ff632187fc9ddf1bac28886e49dcb1cd48624d69813235a272fc6711eb5390e3368fd6801b03340064d918cc6452a6c6c73320ed33ee2218cfa94771c8c51d43478dfe1ccc1a38bc69aab009c85e427f819209fa67fc73b20851f9606791bc8fb718143ed87e4986b0124801811c986315c46d54bf3807601e25eac5570b8d2f2615586a0978f159c38e4409809210221d3c2af074d2efe2ad85c6976302fc060869497433a7430e47e39e9e3c6c74087e31e692e66255857b233d2df618f86e4826b04d41984b6581aa027a5accc15170a14ac5f84b498dc21b4c1974b438a5a2d8a591c1bd072d2c5e27c84fd03152c56024812096270bc40c54a15942a2cfa583c02902ea26ca15dc28b057609c2571c2e521352aae2798b56954706f41b847678ece40ec0304aa182ee2052548c29b04d929fe14d826894eb02cc8504a6d9e363a0413a8f4e94d706cc09e4a67911a3092532c1e504dd04ee0d980f10275298e0da818a905f2fcc4178c0c817302e40cd8a3b01d643b4024806114b70f1c0144a53818609a2527c2a304e128ee01380230e42062c83880c1146f32cc0304a1f87a611ea50ec3311aaa0cb23fac0b30fe92856584837515b528162808177140a3b1c2c94a058b1a163c23e81771fd5280e0b9858e94033ae47268f4f1e6a1ef477c49ff8e02275437249b1878a27a2340c9b10d0127f619880f581ea1b924f6c101005127a617482eb0051275617789d492f301144bc49e593b2281c29e89f093af06ec0b249d585e200a23f5c4b909cd0e5602987ea86af0d5c1ca486d9c9a21b474049d38dc60cb24dfcf671e9e0e7c77c49bb86ea237a403c8071691260e49689698b3224a24a4c7030dc924be0b98592922f1bfc472490d81da03bc37248e585e20cb2463c0eb0335215e046819a902b14042c7460792a61c222c0c38519fd0f9e332871f1fa909f61f3827d0a8a14ac49443e7978a246c29c8b54872b181c58d4357918e14b4463854711c909f65b1852f1205007e0f9852704fa008439d85c70b36132c2d98179003e066c36784a122b509f60f9802109a60e5440a81f30a4e09f41ca83570042134c4f28c0d16fa14e40858946872b07cc1ab802109a60f9c08b858107290f9e0f9852704fa0f9c4f28a1a8b0326842c043e790ae09f41f3891703e5215e08b835783e600841ab885718c6134c1bc435783e609f41ab890d125e27cc29689fc925f24bc2968f2714c124be2e48bc4921b07cc13e890d1436245e29389e4921b09f40f9885707ce0d5e084835711e723cc29685471251242e29d891691e7246c29d8bc4918f2c5429d88e290af07cc29389e504f920c642b883091772fb44a5852f1821181e58f852f11d50d5e293802106ae04245f8894f0a5e30521abc733211509f60f9802106ae134c13e8395872a276a13ec1f306ae09f408b8606902b2dfc29b8c0e8c0f0084269810b1029160651f853714c109f61ab88bb04fa231c50a85cd13e626dc4e28a030dea438213ec8bb06ae07cc303827d0b02150c4d08a3e918f008439181790336128424a89f51c861b347ec48b7918e150c2a388b6918f27442a788b891770d5c0f9802109a6) (q (ReplayFast.packedGroup 6 0x2efe39d8bbea3531cec2e3512f8e72491a355c0df0d553fe60a98ff892e71c7c4b9504f819244ba821c02d235128be25a904e8983130451742a18a32410a02dc05b054146c622b923ca263197c8d850518366414267fc0d9226127f617889fc857719ac15d4a058ab633fa440c0171409103e440840e9c6719742628e32a02f011c80b467d819619f2948c11b023e012482c5193834e464a033c7c50eb2019a947c025027d057e0af91fea44312d4910437f85320dfa946c1b521454a2e1d7872e8cb30a9432c8dd09923052464847dd852e1f72718c6d51c61497e36986e10db2491234fc73524bd19fe38386bb229d0ab6156867f0d3d4a263358dd6862f0dd418b5287a4f6008288ec6e922394a167f09283897202cc2d850818e76420491a528187de145a93fc14524d549f6116883c83c341640f08dea97932f241dd527b8ce2456a8cac6e923290c5e37d8129062d49e63388dd6a4ef19ac7ea4fdf8dd63f7a93acc5d18ca19dc63147c98f92391277ecefd1d7a051c728521d8cda11b41f984a4a35f01ec02780c9235d086e25d921c801f032401680670e9e42343dd807b009e06bc25786010a3e412c00781310436107a003c1df00a609d4019807b0f2e001c3a4874305ba07e23eec4b10c0a1f72939c10d20c949c62b784df0ae149be23888850a020474024926d808236425dcc65d16970a9434b48f78e7643da462c5371189201e40388f71696243c29c8bb8a4d7145492a414f8252053a934c17912b9499e1c98f66a4cb3ba475181471c69498e1299261854e08c219dc33b1a59497e1a68df2a4bb071c8114df3860e1b5c38e4b8d9be6145a4f3c5cb223d2746331915a8b5b19842d6491d923a14fc4f389d10a5227ea4e8c64313b524764f389d10c8624744f849e78a7a14c44f34765806a0fa43b2808682fb05f45a883e11719496e22a84e49c0f051c0a48e06a4b306840ea406f828e01ba92bd1cf0bca40344d8c0190235149639a852480bb01744d84183830606240db858ca4ab01248db840ca4a731d47f952518032008c08e4ce38092338a927c73b22b549361a58306a3e312bc2db8519083247c42a84b0d86ea2c3286ec437084a437469a4d8588663612856c4ab2159492e020819a9b0b361481d5249809e0a3c825480585ca167c40252478cd64712853c041214d491663a8428a4871cdc82a52418b4e280a8d3c663234d48fe013826904de0a9441f523d82c247fa909c66b24253f0633582071f81415638f9054a1b304dc17690d8a47708148dc52398ce20a2a880c2e520e20cdc88083b4a39f009400d811a8fe71fcc2a085470a9a2ee25e7d1cf179d15063f98bff0fe615045e14b138b32304a0c9c193126a2464294892685c30bb4589419383260b8448741938a7e064a91bc6d50dc60cba91ac73b076d3f9e7f38644a3d7176c2ea86449ebb1cd48f58f5ca41f19ac33884e89c833904907523385da2eba877c72321de0e5a918c66f0bf531f60718c7c936b0a2c1ec89b4975f3eac4fa85cf175d48be0de85b0a45b198c3388020a4571cac4b0c961094929163918dd689331264522504d81d641328d2c0d323491aae14f86ab05a5025604a8b06a45311ac834c6631b010a1e24c90e4825b04b48348286a44f110c3bf52258882488e30990c6a44312442745067844200bc83351a5852642da2d6c5d50bf50f4630985ad10ee1a4c32283d10cc217ea21fc3c5087d43c606f90f09fdf19648d242e39fde0b8a8d5c37104e143c614f90f09a6b033c0a68068861f0c3c69a91aaa43f0c3c665521d8d5613b290dc1ed04e14866220919aa42f06e40a140f581e603d2833d06700d548560d18291024d184625d8610a13b110c6574ff79082427234cc2a50982196434c46118b7e16c2111cff70445078624881e08c1b1844306443f887e21da909c6692299484618380470239273659a8b0106ea2b4a4e4cacf16620dd457f49c5939a27141ba89c89377236c4dd88eca41f3be4710814b1d21483650d891d141120a663f839f190d1f563ea8828a35b46b4723520b828e04c2622cbad188943ce06490f2a413010409152078092048a8e8c1631905011602291d0a40b05fc7145203801e1062900c3e1210d03de07b8182a3ff03745f951fd95622bc41ba8b1c95ef2bdc55e8375164147ee00c8027081905a60b4910c8f933bcc0a38eb28cfb063c0ea416f8f9219f40b751f98cd637f28fbc02509fe44662c991190b1947d623485a50b190d9e337840506cd0b7616e82faa25b1ba436586c90dce191411d861c8c0744b430151f38dd21b9c11686448443077c11051f18f761f3a8f7c17911311da63b4903aa3db125406c84b509d147ae11d83b4a3d3130c2d851e7849e0eea8f2c297051e36628f1c1df23c30a3c10f51df848e320a8eec76900d9476e8618086a3b308c412951d78e5247560de85c6a3a7474c6e78da1086a094464551d3886210dc6d18251191d3bae3208f4693cb1b9c3758f4692a31bb437386eb12a21ba44f281f517b63bac61451d18dd21bac4b74bcf979e153448948c9919207d449f51cf8a7e151c4984983930624da8e6c0eb103d472e5358334a39324340144e138dd632661968331037227f409e48858b2622142c64b6580323262551c0d1050d1a561ff85168b9f06dc55143db809e0f6a16dc2db05f5) (ReplayFast.packedGroup 6 0x24824cdc38313354c4600b809ea4af2a2425f930ca31f495c8c7530f82e64532986c4f911094c2e3ef8330a6131bac39084f90dc94c1e3758faf13fd4c161c6838f0189355600d8d54a5df04649775303a602145c1f8925ea60313ec92f52ff8b6206dc2c952fd8dbe177497dc1fb0816145a966c2ed259a0dc297ccd2302c94bde4ea832ca5eb12dc92952f3837a03128c0c2ed0706460444c52f1822a2752977c10500514bb61c183b6a5d7171c2d38fb6a3eb1c041168343026a1bb40868804826b0bc409a4f418b4a16348fa847308ee3d02974c383067a193a973c0e906614b9610587c725c703ac08e52e188de48aa96fc3530ae93e7e1a980b0940b0b9c1a4906e91130d4c502485382f20b9c4448853037a120a5a6cf9f16994b7623c865ca5b702640cd52d78582435c7af5081951e2e125a1cb4316a92b7684091a88d1b1a2c34680c495174b5c56e8a8a961b00bc0314adda5ae2c3456e52d99f2a3e2c79e8f210fb63e3a96bcae706ea2a5a96acec31cae051c77f528983da09ba02cd2890dd601620a7c1c90a6a053a547ca8f0e11356605a8d58a5a70ae416180c49f5b00bc7d652d196ea23e429d8b5a9de3382c7784ae593aa0cc251ecae5206228f25c0d1471bd51fa63f48a3c96172c2c7d48b80a5371b7c371929a8fd307d44ec40d7836a1fa489540a5859a0292050c0d70141405e0e3814e8013002480b4e37801238da7ddc0091f754ad600492b48b3f00242cf43d380120f4a0fec00903f9497e004925e96fb00245be52a980124aa2719c0091c654a36004928ca4e70024939508180124202045c009011521e60048878900b002440240958012025284bc009212d3fde0048ff6a1e3002487849ff801227fa6f7c0091bdd029600480a4a1530024854506580124192583c009160d296e0048a5a8b0300242c04255801209524f4c00913d106a600481a893ab00244ea517b801245ea328c0090ca1199e0048666936700244d942c780120b1a68bc0091a2d35560048d54a14700248514a058012281267bc00919ed085e0048216856f002415b40c5801203127dbc0091f6d00a600480289f5f00247d752cf87ca23ba966ca6b065d4b26173834f20dd4ade93d89d1003d4a863769054a13719c4415506d8dda002a5d0c5db174140ce2a3850a9f571bb47de4f9f8a5a2d6a54ac02315293a3e7a387068ca7194c3974b578af62d5a70fc6e70c89378e1a7878096d7131c2d849ed96a60c2c5ba48a58012167c84d8028912b1b941bbc00906ed21ee07e83dc90a7044c42943dd80120f7243ac00903fe19442f092b490b72dac95048558cca1cba429c0091f56096c2cf4851801248240148faf109f0fc428b412d81a204b2426c009022627b207ac0f5027918262e88608909315bc7204835848a41c2419c3bf07d11f6e1df87da904f0d2c91a481d84220a2a406c66311ed17264a98706817b1ce46eb40b18e760eea02cd0550041015e70f8e8f02963bc200ec73722390056841874f1ffd0026004801500b2213c00e805680b30054321862f003a225202bc62d0c5e214a00ec009002a172443a862f1091005681988a50c86209c8198057001202f4058906d109a18fc1a8824d048e207483c81f5101a005438584e8802b016400e80150235209e819863b0c7241b202cc057068601623fec25f072d1fe695b8ec480b3016402b834f06b24454413470b813248e202cc83300b2172441a405986b2015e96487f910f621546f187fd00ae1c2c42d405790a2016402b855f02c9378e428805900ae15940b2487b9f3e22946f1887aa5970dcc1954827a226209a803d0071d7122261738888a593016402b8e4108aa2142963c5cb07c617aa74bc6fd0e39382670484331d2d4b1695b8ec2a58708d435a52c18cba0a940ed52bf81860e6a95ec45d1f45405e375890d0a26405a642c025003a32148dc4a43948629c295dc729077539be03d807f1cdd16162c284bf143d4ae632e911a9f773eec95a87309d073bec741818f1dbd1fb637987ec83271fcc0c952b7a56e147c28d8f8ea56f3e4428e8f9287a70f4c93952b58e421b942cfc50109fe00a21e9c3d30b3d30ee1a583b297a72f4c61d8c110a522fb2959c573228d4ac674e90570659242e296890a86d706d41b580f6a097034402782930962412a4b6c0b3018213b24b2c96512d94abe2cc8b62a393015c01d91c8a55b14ac60a52ab8076092467a52a98726199c2414b7d93aa2df2953c51d20754a96321856ea3bb10cc8ee52a381be13b25b5c68116d614d448049eb923a27aa8eeccf30062477269fd19f1a7e40ea950c681124e2d842a58bfea53f146428d8ec0a53b026433885baa537494c30e529989fa046a94bc6950dbe390a290c53109ee166429047a3801a1e8c85c45d38ba648c2634c68d1b0125de4bb878a840f48dc1538e308097012c2fc8c6883fb07f410380288f4f034c15987a703b125de84a919292cb25944bb5295a006481a187c1ad061d25961ba8964a5271b5c36786dd0dc6486a079c0f3242d376e6ed87ed0e0d4a1e37d8adaa4bf03fc08780288cfb067c33e437f83620dfa923c9d1250d437601890dc8c2306f4308520b8342482a8fbc46d23ed406606c90189103008c44040b98e4602e200fc5e7003d07ce2f381f2a33f12a48cf523d8d96497a10dc0df0435))) (q (ReplayFast.packedGroup 6 0xd7c3478d751d7a35d431c88fb152604a43268b5a9527193454948fb91f62acc47c46098c1224f2489d1551281182631c8609204245546034609869a18b4874835f12262d7c55481290c112d7e3478f491d792aa63168995177918263048aa8922718b44ca8912927b24f447f8b5f22162d4249ecbef127a18e48aa8c02927b2fbc885863922aa24f20f1c34903c52d869638b6083c74d4c0f188070ada3be49aac94f187e07244d541e3900e15b439a871d1be61bf434781e31aea3e129a9d353129630448858beca6a7201c2b687350e3a37cc37e81e317054b1e8108b52a55b249c5ff81c913192b0e0948ac29dcb3b941218b8504864b1c9568bf0a6a3455460252c784864afe5f890d38a1613cc60a4243869602c439d83470ace37cc121854c9dcb3b948698b850c462fc48aa8c52a1a70d2c2b58f47169d417e24e882a9dcb1cd41a58ee5209241c2589cb1318453b9677287350696318462a873506963f8e95183ba98c341243c04c558186434a5fdc1bd257e48ba5b4c9b915012d7618380471fc52d3e93a905e956f40845f4486390c62d745a7852916d1218e4318ab70a562fea431c86317a131264358c0c97cf39342198f7896732dfc31c834b0e6a18b41dd82ab0d42315462492c717cd26e659c8bc918c517de2fb85f513720c1a5e4cbc918c14d3e28486c10bd5078e023811d004a10a47bc8639049210340f14bc9869a1cd45e450e9869a41c4387c2e50dfe3614074870e9c5743a47154ea18a9e14dc48f4939927a182449c49ff90f227fa15dcea1013a0aea9a2c4db0135390e72180ff021e37ba108c21123060c1c0869344a69b362438453498ab64d229a5c5eb268f1b0428648bd82f222f26f1c34f268e1b748374b89841a378a5c3cb8717112eee5e0853716a12d365dd8b4ca69319b41ff869514924c029a3c6ed0cd64b2410282c520de002c086828b1d420272244c5cd0bd61224363534587e627a2943ce4321af04540818dee97172f7c5c58ea5169d417e3478f849da70b143358ac8973b1dec1294b27826a3722564c28b0ef6435a563c0e71df12ad67698e4292e319ac10282c505161bac39b8fdf173a0e4c82f806090cf2b2c5638ac90c122ad2073c97101ce219c593524988520f3c28b4d1f8192347a43dc2e710f501663918058a42b1bcc943480d8e3e2032440c025110139be03e8e6e81e70c840794f5d86823d7213fc02d04fd48460689248900b1bb440243d1898a0f426c2c2e524210136067804c9a3f00d468f416d835605b2604c0311b09264606992148a5b14b46044005852e0012304c6f70c1125c64b888ad03a226420f1c1e31c994d0e39b8b9ca68309140584ea9809233d2502ca051d514cfe36a929a8573153c29b8922845708ac15c82529003093438540918ce20244400533d80764a4e88d82529d530b041a4811922363aa292bceaf0515445e3858eaf857209c2754d06f040a094c03c8ea1816a4a4a70acec31d423abc7548e150522077c3fb8d06a0674c3423e80c1024a495a3fbc7f7043d24161f183e1120904d609a8fbba4760c6209ac6230269338e37288410a261022636d1c7222d2ba61f183e115d11bd63768ce286f3440c1bc41358c5e40cc38082e5045a0ce41968373267e04d483892e9022207c45a186f4826b0b943808339045a0cb419881b9026a1e04892815304a504d619c81ff05ca1c04116832d066206e48778135021a042437691f50ca221e47dd83cf12ba31b430e4b43a67a2d0a99fd03305ca1c0419c933b845a0cb46668330a06718bc547933b20654cf629b854317894cee3f687070a6e150c0888bc4a06718bc547870d0a6e153c4944af3820a0f7237acae30e0e1afc379836115e51af638386bd0dea236c8198ab0a5cb4b943c04a59869e27a452c530f86921b8c27e928189f60f728e3c3ef25dd0c663f6870885f30be418c505b81664c3a578caf11f4e2c7252cd06500460f72492c34915b9242e0de9084919f059482d921690f70d3c43d454d869e209c7e781b910e1151e4858bc10a8e24921d4c3a90a7e15344674a51a38e296452851c78a7e471a52cc53f14b141ae1608f9ea0b703a40b24fc1872606fa794c55f2502497a714ce2902e2416c0624a0b8a7e41aa3cac7950a7e282a58cce41115d05be071816e95db024c7e04ac182fe2a9c2c886e30b9d2a9e0bf8592954b02ec2c848d191a21c1a51acaa515d9234635e86f50de228d44688a9a912f3ca444b4aa5954e3e9c58c48d195822b1a1d4c8d10a8e2a920c0c18107514ce60da812487fb0ff41f789e8a66f4cd40ff884ca66b0c1c08989e89ba337443c05333817e09aa998c55f20b14cbe03b856ea65b0fd4995c2e925dd4ca61cd83b8977714dc2a18bbaa64f0f7c5d4532582c60eda991c90d02394c8605f80f4840313f4100531f87060eca98ec59f0b194c6e10691b8a6330b0405853178cde3f52100c20f040200a267bc0b1076e33dc2e34ee187120caa40ec66f10393b4e2eb85d925dd3a2e05a80c309d51f9e72089830fcd2e4e29f8b928fcf3a2c7348ed30fce3b8298ace8b1dc2063c7895313826e0e3c195506d867e0e2c09b832a915f260c7c147958f2a2f5a26ec8af038e072c49844cd89ba1334062453ba01a2432296c52d177a14ec48949218e4641b2296c5470a5a2482299c54d0a66) (q (ReplayFast.packedGroup 6 0x1bb4108833700b923de44c83830d5f29ac19545f78cc6129202ec2110e3e078c37686af009217dc8f588f7020a0c1c3c086e30dae0ba402e932d14b619144bd92c10e560eec32291eb0e3e08ec30e868b229525ee33282c11b02249e30a825291ef1abc0f182110bee08340ff92ef078e4c3c32282450e3e1bb4181860d1dc63602357c21103c617dc35783070dc6145c18382e90f021c7c088857311ee1994493880d94fe094a357c5f703c64c3c28b81e302224d042b945f78422078c85e8bc90d3e156492d436b8efe431c74f421183c625ec108873b101a41c418386dd05d223dc977836b07e24cb4510867286d726e440682530422078c18386dd11ee1abc37185170ab2149c838836b233604d42fb908093730844493c73b04760eea47ec22d1fd520369a0821184220c1c174897b0f0209ba292c4e51fc6124c25b83d68423128c1088525101923ee8cd849307ad216e47d88fc842304d44938523170a078c08889270a46090c09a82108487090c42d497b83c60444502492783c604442b985259526078a291c7351d2d090e340892684230e746c289b883c7090c1a485250dda0c1c370803b03c61c7c36b932320e21e04108852305d247244bd846f13b311d4274497b848625ec1a485250dda0c1c37081e30e3e1b5c3c086e325821cac8f3497b8692149412186ed060e1b8401d81e30e3e1b5c99190710f020844291866520d63d7c1a58cbe8a4b092412143b588de29621a5c4ed097620fc52c424383c61bb412183378e724152121c34b04860d240f183370a4a41c49288ea9076a16b4322480d841a19122a6c5a916d11496106833706962aa432243378696090c1a481e3066e0c1c3c082530dae33d430c861500822e843328f5e866f081412181e30bb61c7c19b86230c5a103c2b883490a4a20345b0840709d212dc49e8a8f16ea25ec5a989d91c062d12292c205041607c4121862d081e15c40f185db0e3e0cdc311834b0692440437684e50776390481f8ab72646047436a802501d61034862922b202a16a471c434b8692090c0f182cf059a09148388ea9060e1e042d686d70dc233d400d854d0c8a1a7c2b6880d069614922a6c2bd059a0b3c11d854d20be2034895503f951e240271cc98326291536272896d0436425c834434b98aa13a2121c349069641c492682e904861ce45104243869641c492682e90692090c9a883b58e6a18b41da424383c604341a5924d20e227a4121854d183d090e0f1834b06921e0412190710ad6209c406912b2109090e1a48242983f139410d883e869708140ff8349048a2f241d9834b20112f261228aa886970d2c98f935096d32d1c7c14b39854a09a255bc8ad217622a2554c34d20ad28861678629076923d6024840c91df23e447888ef168223d20f1c4a303c5248e81f8e3890c73d347a584331c7520c686383d683c720c40f18349255520c60f1834b10c6093c05841e383c62adc8388a2110622aa40f18bc8922b20c449190211229288655b907110c615342938b690c4637249a94863956e41c40f1886316721a7c5104b3983c62ce42b54b69a55e4d4a55bc39d05ee078c1068b6895531af46314337866e2aa2510ca21156e3032581c8cf076d26964d28b0321ea307a5b4d2af16d14d4e17b81e3073a2da2593c025003604720f1c1e30e0a2c9c20792af026a42846e4503f9e8610cc7a24e8f98aa25b481f84ec964f2c9c1a581e30e0a4d4c6968135049e36247cf8e8ea6a709245935351869602c461d856b119d4c2e33683f31fd12c9e0f1834b261634b49a8854d0a4e2c9a9a8c34b1a5a1c147a38ddaa6571bb417392b4a617083495781e2a58f46ec0d48672a55f1c1409a8644a2030d7c1728b5c8d0b1c0434250e9896e4a8a82fd0f1195e18727f5c2e50e020cb41c582e50e024c2a40ec9f122aa2832108c0b50166036c1cd8c3a813b04343c086ed0422207404e80b52435399e30b8e6198ea3fac9294aa98dda2aa25a3cb67255e2db247fcb5516ee2d1c5a08b66848718b48cd87350486043487484e51fc61c7425a86d50da21b4c52c905f07ad23ee47d88fe9c3b033c0ec4e1b9c3610c41df8e1d1cce42b47344e1b9cc2399470d83c121590ed693183b4a1d31cd44b69057048a34b43c090852649415e39a83ba9dcb230429c89fa9d7b12e42e34d8583c62a4c1a485f6977b046403c4b618e7640a22fbcbbd0e76479c0888a05177a05642fb8b61233517de39d815921ee0dac2fb8e4d1ef219cc219849d1ee10dae39d85150b7e0eec1db8245060e1b8c37082e906d64bbc54483d70926255a5dec111177a249e6c2854b0a62249a6c2c9350a722ffa579d30f15e6145a6bad32b07b92ef61a481110ae62ef45a74be787fe13925dec5fd02222ef47bc8be71c9a45c4124823f049e3a0478d8f351e9e31860ef800723c12f9e2198f7109ca2bce1f8932b15e52ef60888a051b5a2d8630b86ed0bbe4c3c37282e725112d7e3368dd696b735d45c14b13962630f2549c5250222281439a834d18c2415a304c6e107ad177e2ee85df25dd078e772827d0c122d841a481e30c1215c439d8a93169d2aa66c2870112192a4e3118a9305ca1c04880838b045a4c2a549c35f1d72244c5498bc302522aba489c91312312a4e549812926a12a4e8aa8acc927b2f9c7b846098c5a182449e834d21d2) (ReplayFast.packedGroup 6 0x39cc7478e979376260c4598f009d1f1c4c7204e738726090c2b98bb59c8226ec5da4e11817e02cc1694185830a120a09dc13b18e20dc2045c71f02fe1bb418387810dc61b5c3708393011633d4754803b1c22197c960863f210215d4404835f0efe39044dd8f8b1cdb395c2198f8e9c23022c67a803b02fe1e0462fc39306be15b44038e4113762ed493784e4976b16a44c18f92928f0b4c8ec408b860e03b43c082e925de0e140c486e10dae1b8c38f817f0dda251c32f92c108ea0d7c2d48fc1011609a405a8bbd1d3a094a4a3c3070f020ba44a38bab816a09a24a3c17f060e1e0417492ef070a0e4c4a38af3937616a44c18f68928f2ef438f86ed06be39042b987170e5e198c272484d94a610aa413c947125624fc88489088a4b0b4428544a392ae0f5a1c2c47926190d265da8a1682ff01741a4817f00ee0e142b288270162059415e81b9048a14921c2c349070a1e0442684a28b2b317c8818c4e870b0e14579805d0c862eac320859497f747dc0144bab97f605fc25191b903e20e1408490a10222043409a89530e0e225c52c91f717552fee02e864100ba190c5fd8b450b520e141a48af30d1e49d47c34bfb82fe0e14088813512a62fea251caf309460e1402e8643269a16562ca8c649c0f1e546e44baba20617c45d5907907ca2f7a61dd10318a52fee3ca87068b2b49d434e4385869216543c08385109b0e0c42648cf97f6286a1c2c05d070a0d242ca817f115f01dc41ac8cf05ce0dc48488164870b16540bf887b0bc2009c5c48111021a01742938569106a30ec1c383850c5e1c0c995917b0b9222ba5fdcbb704f626aa41ac595069209143c0459582fe16548dc81ff247620d48048c3a906b20d42cac17f094604241a4859520921654181820502fe043452c871f00ba1bb439587351c0e3e044fb459580ba05fc03b83490b2a0b043178b9c8b2b05fc02e807706923844581817f021a29647fd8e110dc6149c9928bfb2672165402e86431cda309460a8c3f13563f1c5844e6d80ba18bc6e44e119ff61b5c371817f021a29642f080270e3e1bb439592c1076a3a2c1344c1b88f244625dacbb522ba26a20bfc34902fe1cec60d83ba975f18bc9a64b41835e3b7a554c50f17e123f66318bb717e2384462948af984a2edc6298b4117e107b62d481ec84671c7c34782450f7d05fe457817f070623f41a4823311ed22be1a488fd040a07fc804884d848a0eca0bfc8fd0606082c0ff817f109a22bc2cf8bae909b23f40ff817f109a2bcc60d830304160d2437688af0e42167c1d98aa917f61c0c4fb858c915f0d241af817f022e23f402e8e6d0c86064c4574e078bc2381a736c17f022e4a9402e4e398cee311a703c65d054a43021ead0d50b1d05fe47e830303fe083410586ed02fe047407780eb15e60f543818e07256a403432d85929c0f05fc1ea8349032615bc47e835f115f22bc701c2491c810f56321805c83db2d147c1417f91fa07fc02e930f25de0fbc28b8af3020a23f40ff834925de01749878c1b06060814105855d0e0607b498483d5261a164c2c6817f1a8d07b638183030dda07b438183bb0e4a1b942f08a6483db1c8c44a81ec986b30d450d45418a82253a6aacd55218a361661290e717e1355662e8c5317e2279c5db4c3593564d548ae8bb69837091447e4bc99836439c5f14ba1983a16646054b6982b21b92233c46707ad2d1661f8c250b32305247ec05d11fa2b5603885a291fb01741a4830720e20ba456a82530c5e23f2457c5a9115d2bce317805c95ab0b041a48781060e0ba415e8268956f1a846324aaf8516199490d49f1a54200824d2c9a515a926e630c8252846708cc1d9439b81660e6a47ed2610765236628a8c34916f22dc34fc9f10a8a23021a6c025081901761a4834d00ba04240898079016a02cc16683b304921496838878107350d3602e85250d3e04241a681170ada044c9a0834d246a02c48388781060e1b743f091410512066a34fc52500ba042408b85708a4b14945e4869e8a4b149402e8349137223642fc83f3266923664dc805d02120d2456e82430eee1494251864511fa0d7c99b83c907960f1c46c8205155e2adc55dc3c90dda20fc30682e7247d2ade957894e955f128c02e83490212191447e8a9386be390246ccaf30212420472088d90cc64abc489c913128d236672083070dae1e043bb81090dda43dc54982c104760ebc9609007255e2362549c78115ba3a3c1d9481d903a284a502ce6d1c0e39ca492c6ed0602494c061826c8a4b2494292834909461394336820d1fd1149602e810909461494322834900ba23f499b85dd06be045c39d8f4709ca25b45028235040a2a4c01092af1d1e401c5578acd157621ac8404a938e5611bc41f84a5011e1a32502c73b09ca0d243958ffb0f021b8c50284a507ae023c510c4b709d928164b684e5004a11b48f691c28a4b249402e81170212103c3bb90f709460d2499b86450bba0d247f18525096e12ec36a86e325860c1a4dcc9250946139202ec34900b907b64dc87230dda07b24dcc2e712f725749998730842345dc10f828f1ec1078e27d92ee80bb078c082805d004e0ba41ee405d83c6044402e8bbd01660b341d980b525de08441cd82490f0108460f1811100ba2ef416683bb261e2d8455485730a2e0fd439284a30dda0b946aa864480bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b622a803c90b7114c28b45ff926a072c47543fd860e0ba4371803d18da00f418385ff08b205fc3c0839307fa41645498af28bff00f42ae835f02fe1e041c98319142a116c2ff403da3fe00f232ac5390a9e27ec5cb9087131909f617392e3090507de1248306807b00f40bf81f705ce1e0483781ff041a082c13e87330caa216c08e80eb0906173c2e3485b8e661c7436a82e702761e040f892ef0a2e213c1ec8e410be222b445f9087120d19560fb82e70f02082c01e827d0ab20474075906f0f8e1c8c3768713121a19548dd427d84fa124a413c8c11212421c45844938632253a13ec1f704fa0b9c09d8e4084fb15c40fb87230dda32a40fb803d0b7e04143c081ff25de082c173906f0e4605fc37685c5237609f40c28deb08e622942498e3d09d109f637680bf22561cdc6e8422b8e661c720fbc22b03ee05fc1c9827d0c72083475486350c4616b418c868f142a49d42078f9484fb07dc593817f045623d4413862d0852216c13e926690b72a2c13e893c904f05fc0fb822b07261fd62078319142a3d9a3a6c36115dd119e18c8a14845708ac31f86ed007a08ac39984670e6e18b41af863902fe0e4c3a68a8b0f92216a3a6c6ed007a08ac39984670e6e18b41af86390a4e07dc0bf83930fea1f2448a874d1272247a3fac63902fe149c4e4919923f91cde38f8ae088cf0d7c0bf8467045618e4316835f02fe149c0fb83930e6e1f244a0874da332246a39bc9c9139a172c2f58ea507c62ba454c8375161d1c4650a84a3a4ea3daa115c57103ef00f40fb8205094608ac2efc7331be508ae0bf803d03ee25c4251906f0dc61b5c08c851706be39041028c5f05d24bbc42782eb14b60f6437086dd0dda191411585df063244822efc6650cba33fc89590f1155d128e01e817f0ab20d7c1c98319081728542ff41f7807a07dc08285df0a2e0464251871108160f1c5b2826d0dda0d7c720874d248618fc39b474d8e9a1ccc06d474d8c8a1cdc06d872b18d209a206dc5c70fea036a39bc319104d1c469968dde8bbf1b8c94044a387e235d20fbc03d0ab205fc1c981f70e6e0c6450a84a30b424472251c17f007a0c641c9835f142a1f2445888c12102136449f9201121107de01e85150a22046408281f7041a16b455a86231bde0c1c4f483850b7e44ac0928a88870b466c25141f7807a0d7c2ac817f070a07c40fb83190726318c2ff9103139107de08283850ca20c0c0ff817f007a1564840835f0a2a144408c85270dda1c7c1bb8c1b0dca1bbc381871107ae11bc0fb83930f9225944e289c90e0e48042ef47118e3e399a1c2c385060d17fe3e4894e870b04641748fc11756036a0fbc9bb0e1a252c0fb88ea846310cc77b40db94a613a201ec03d046241bc10282e905ce036c67a8eaf2679036e118906f070a0ba497780db0dc6307a136d1472619036e118906f05d24bbc28a906f0dba081437182e70dae022c1c286e109ca036c3388b19159108c601e823104da0b9c972426d846209b4955817f07260d7c72089bb100e22cc77f426d8ada08c60bf803d063208c413682e70f021f1c6e8813b02ce02d45de87110c7e3904458893510ca23aa136c03d023217fc04d80b504d917fe118817f23fe17fc324c6ed195117fe1c985a10bfe1d34324818f12c91c4631f85728bbf2bac5cd925d162108c601e817f0dda08c439182e70f0237440ff820d0416041497780bf01863ebc0c285df109e16c45c045df8bbe27dc2368673238a1c4439e45df8b6237aa118c231049208c40ff92ef0bbe07fc1058faf183d177e118820d03fe082c9778faf007a1bb428a85df0da21b4c5b486450e221cbc47d867296d31bf42b945df8a2a08c4181817f041a07fc1058e7308ce4bbc7d781f107261bb42ef8b690b421f2463a89f7261a25b46a389831cb23e342198f9096d3272483c89cc8bbf1bb42ef8b689ce74a3c9774231860e1b8c17492ef0462307a62fc6e3265a145a60fc51707e213921d3c9bb06322304458894b126a23ac0e583a6846347fc18382e904624bba233c3931fc508c6183851505d2119c1298b1904622ed605a913a96330c1c37086dd0dc605fc37689b90c5a0f5c39e879309c9119e37185150dc2036e27290e908ce4a8a01ec17f0e3e00f483782050dc61b5c173808b070a036c62f4385840a18a476940db807a41bc17386e305d24bbc60d871f040a1b5c045817f05d6199409f8e730c5a307c564408b8dda2fcc8b880db016a2aba01ecbb50c7e0e142b6808b04163d847e0811d01de03ac8628b5d02fe20242d48f01090602cc01e8b189e0320242b68f00976b022c1058f611f820e1408e80ef01d643145ae817f0ada3fa40bf8393100e47fc5da4fe992da120a7f1ca8b0f92240a7e0c2e7247e27a27b0cf611f0318fc2724f618116082c0ff838502fe0d7c7b089e9005203ac40485751e0229d42414f0187263c027b0c02502393c061248e41048a08d446643858116092438f83850c7e022c10581ff25de17847d786ed1e020b9c37286290e053c061c2863f011607fc10592ef004a3ebc0bf8c1b027e39ca747c71f07e24b846eb4385811607fc10592ef1f5e05fc1c282e7004a3ebc7478479154e351c45248cd937e401c4664e8f804a25b40c2438582fe09241c24c1b804a306a1c2c393004a04fc2f0871f0dda0c0c1c286e50b52) (ReplayFast.packedGroup 6 0xf40738205022241bc086866514b219141b086650dc21b8c161824b13b236021b0d0a70515092e12c84070982092a137c0e7007a044483782e902fe0e4c086826f12720ea4320908106c205fc15d43a981ce09bc83786dd02fe1cf47d54361863215ac7a385a9168a3e4a15dc9c923fa14f48cc426f807a039c102906f05d209cc0bf8393021a051417b826f06320aec50a84e5085e01dc1b092750d1e3c8c72d802f00da1d443a48d070ef63cfa1b0c03d01ce0814137906f05d2043415d830b8c5e139216fc6bd0f922f6a137c0e7040a199413782c5051618a465f8b9c84df039c332906f0dba05fc39e90f684970f441eb40e7849618fc31a824b01ce13640bf803d0222092c16f86412102101c1c9830b063209bc50a83a90d7a36e4555430b81ce092c376924285bf18a4125426f8632285416f424b807a0434125826f041a4c2c52c426f807a039c1258849022205fc137830b0ace177c32181f106c20ff45b78b71132a2dca1fec86716623e9c57f4361a20617c42f68b7f07c6172c5ef430b82fe0c6493a8a1b18ca24ec59f426f8c5a05fc01e824b04de0c6450a862f05be044418c8a1521020c2c0f8910318922fa2185c30705aa2a643a6426f821a0ed42ed83fd03fe1fb2125c03d021a1bb4125820d060e03f437186dd0dae1b841748492849700f4073810d049609bc2b385df03fe0c2c39986ed207a141c339430b82fe2724567899f15fe43d460c426f8496314c88a8ace849700f40738111049609bc18583610bbe190c1d4c1f1220617c457c8b8a86c30c646318bf121262eda185c26f007a04441b08643061607c41d44507928629621d4c5f10bda41e435d86c3175a1c1c283881686170d84321803d04de0434088830705aa0c2c1d485472696141e28383e50af241ec5d69115153515e65168bad0df22a7a2a3c6430af10ea64688d8486c309bc12580e706c2177c0f8896486c31914137c03d022205fc316862f0632285484086bd14e60c1c16a934b0e99092e01e80e70222149c2b2856704de092c322426fa1020c6435e915306c1092e317803d022218b4840824b04dd0c2e37182eb0a8d092e0f8824b0af2150c18585f084df05fc137862d210200f4088810d060e03f43718547075215e42a1830b05a30b442864579956244545f8453d942a150c40b43a9880e42041c983a9142a1af47c5424b84961af42f8426f807a039c2b385652102156c29383a90d7a2aa2073c26f0c7e09bc32186390af22ddc073826f0c7226942bc8c5102fe272445f862d0d1e0e4c6158a350a7a2a4c7ca4579934a09bc0bf86430c5a1a3c4f48a8b16b615e40f889c48af315e4555c6ed060e1b8c36b928893d3039c0bf89e915330f8c9a548bf84de18e44d288bf18a218b434e8a939c72313245fc9a5007a039c137817f0c8622fc316868f07262a4c0f881ff041624e42d48a9915162d1c5ad8f96953341e45f2915518b12a4e137817f007a039c32188bf0a4e0c1c07e810d05d22fec4f491990a16439c55549e995e22ac24e2d10316fd269601e89a5117e212642483fd8e3e0c1c08686e30dae1b841fe49a58c8609ba4b2c5f120f235c245fcf8104dd19fe23c84ff07ad09be33f81ff04de22fc01e88490cfd0d866e08be885bf2bf456682df06c122fe33f80e7117e08340f889650c5e25c662985f120f22eb24b2cbaf117d250e01284790b3e446249cd1f720c922fe33f81ff117e09ba467d0792162315a45fc8bf0e3e192245fc17f0cfe083410581ff03e200f418c8a15117e139407e8bfb1876269245fc67f007a1394424c20b03fe0ed43f685e120c91fb63318b390cb919fe33f830705d209ba33fc31902fe2854073803d0cfe0c1c37086d70dba1b8c08680fd07260ff42a380a30b522d147c98e87241a2edc04189aa8f930f7c1f18ba68d7b0f841f18b8e8927124c137467f860e039c29382d51bb605fc50a90d30e99151e88c847914b10d861b08afc892716b43308a5b25810ff637683b50cc64b021d4c24b0e0e45445ee424b8cfe46645c840e7822200f2038cc1b25dd00f601e83fd01ce01c432082e720de1e0412584d30c8609f60f888ce84970b9c837864302fe1fb4383824b06ae3ea42a34071807a190c249803d07fa190c1d4820519ea01c40bf827c875300f4320817f07fa0ea40f8820d0d7a0c6495f824b06ae42bc45d46bd939228544798ae289471a3c25143a98752124a2a0c8f31b910ea60bf803d07fa33d4038827d87260d7c23387c881cf00f432180e682f707240e38b2a81cf0ea4105820d040a07c41fe803d02fe18bc12480e705ce09f409d811d017e05ec0778dd11092236c35e88bf222a150245fcd5515c62b1a35ec527117e3552073c1f11272039c35e9079179e250a35ec5ed0d7a172c4a140e79376039a49cc30316ba3904293893887530ff467a803d00e218bc32189651526253c6c48707179e3f141d44965807a190c1fe856e81cf0e4c073494783263d9a49cc3930f9228546fb91fc923f02fc0598946915b3ebc63643fd915a00f41fe820b03fe3ebc2ab844d0a2d22b601e86411159039e0738ef2922b3bcc0a48eb28d0f0ddc3438948917f3ec446d48ad87fa092445683fd041607fc01e817f0606041445f92ef1f5e213c1f79059030a02cc82e48bf820a0e4c97783ef20b204fc2d48e411d2d)) (q (ReplayFast.packedGroup 6 0x1784426867f0016039c01e82e9060e1c7c3f0906f04160404321866322561202175d1fd13922a2c1f183d085d3002c073840d266e04040848703022e0c1c106820b03e21c7c376884113ee21d4262845318a60ba483c852c85d341e45e440e780160424181800b081a4cdc00d82eb05d200f40bf8117081625cc31c86431f82213420380e708f2168c4b9801b123e12060c584808817002c20686e1266e102c2d68661078e1506125865c88a723cc468440b8dc2002c20693370c8a18243328361085e045c175813f02fe0e4c205845b08a608fc07384c10a82285496c8915129d102e005840d022e0bac09f817f072615042054609881a191417484591d3a2032206c00b0c5a103417381170f0241bc084862303fe0d7c304831924d21922304c00b081a045c316862302120d7c3c093370bbe1824324c62f0492103c2b88e41127e2464495915f207d186e0c68371033217b2304c00b081a04241af878103e2188c08b862d0c5e09242b88a8f1c82246c85d89408bdb39147798eb3231639ea206c00b0212103229ec31915b51036005862f0c5a05fc08b83930ae21fd201ec00b0dda00f439182e7266e41bc01085e1081a14f432f865d13ee18a431f87028bbf05e427f84790b2515e6847819a8a7b00f400582e720de008499b840d107e09bc29e4547818621a229ec03d0f0208d4124824500160b9c8378021266e103441f8109022e05fc2b781931d1614f44de905d073114f609d8e41119910362068643081a00f400582e720de0084391817f0dda190439e8652881b002c01e840d0c7e05fc316834b0a7a12ec714453d99020aa4434440d801600f4173906f02fe1bb420686a313e1103639e924709c900f60059337007a18fc3148635063210341ec8c5322923172206c03d001605fc3208319081a18d431f908107261bb408b8c5317e20f8c6dc8ca8881b05fc31f8466807b10340058027007a20fc91f8507840a445a1e8d1fd15ee26ec29783d089371b5436983d6881b05fc2068319007a0e4c27286430c5e1c42249c6e30c11103600d8025004e00f400585e1081a19743328269016a02fc061809f238616c4452440d801611d423c8025145e13ac05991c2879708342d641f7879a4cda01ec17f072600f40fb8061079619a424943cb83ee00f4005849b079618b434743cb8c72131402481170796190c20643cb804e0f2c1f687ed040a086c38544c59ad248fc99b449b82fe0e4c18c8a150016042400581170ade251a0fbc03d03ee18fc0058109001605fc01e8319022e28540fb86410cd20e4c2ba88091b8a124e35190f683ef002c99b846f063211b4012868f1762124c316817f0726285439e81f721ed124e0c5849a83ef1b740fb85a087a347f48028af686eb2bec596837515890d2e05a80b70d2d039e37186e107ae4cda01ec6a50079027614f82d2807b139425d8e8b0c5e1a5a005c0e7013a002c26983d08017002c01e887b0696039c964817f098a20fc6e880bf0925131604e800b05ce1314283850b8b9e16c2283c00b007a21ec04e83cf069616340bf803d00164b2443d809d0dda043417380250e4631d430d84c5079e061405f8dd10d2e18fc343409d801600f443d80250a0e050c04e8781049205921fecbef1e922faa04ec09d001600f43c081f1171204442b2856706320ff2283c03d00160b9c43d834b013a039c49092c90e461bb405f80c121d63744331883f0bc212945dc83c90c190ff66298b8521762fc204ec34b01ce002c01e887b0f024b240bf849307fa0272249c02505ce061427f858d0b62030c263883f1ba10ff6005803d0696039c43d8111259202fc6e885e107fa1b541eb83ed0e2615aa210cba118650ff6005803d10f64b2405f8dd10bc2044417385270e461bb437284f107fa190c6ed850b17e10ff62b5863f12d90d2e073800b007a21ec01292c905ce04340bf83b508da374405f818481cf00f400580e706961594457434b86960f4600582e70e461bb401e887b18ea185c8cd434b8696002c1d4c7230c910d2e01e800b01ce1e04124834b0ace0ea21a5c00b0f02092401e8b890222039c964810d10f60b9c0bf86ed0c8a17741a583a9a2563f3a1a5c407004a009c391834b07ae46ec895867308f206121a5c59f22560612073c0e70c7e039c320800b007a04443c082490ad629d47e740e784de039a185c47907ad039e185817f007a002c5c492c90f0221ec12480e6858717c462740e78e7a1e040f8811105ce1c8c37691570bc21c0c41a86e509e2149c28589f317de3e8458e409d849220d2005c03d021a039c83786e1001618d4311866f230629641e3809d1d3e092e25d8bb8813b081483782e90dae1b743718eaf0139002e01e80e7040a002c31f864304960b0c048834b20de0ba489d8270869700f408680e705860814005824b012218fc321834a858700f40738205001618fc125826f8c861392125c5670bbd002e073906f0dba1bb4137824b00160b0c168c4d30c890b0e01e81110496043452c91f70632314c317908117e20f8c168424b84de039c83782e9040a00f412582c51bc619ac14582590c5232fc8ec424b807a092c03b80e7040a0b0c3bd825305564d3455b4361879a10845dc42c38c5e092e073824b20de0ba436b86dd0dc608143768eaf06c20b0c8538aae858702d4061920e8497) (q (ReplayFast.packedGroup 6 0xd4417b824d047a1c2c00383932102285416f8e531e3e3cec7a98d0703be0a3c3fb4007801600f406d81e1040a0934385823d02fe0c641a8810102260c0408b85fd069e1bb4391813b10a6096c2b8840f1cce08c48958b8506e241340458923000e244a0f0c6650bb60814126828b0e1602348f6912b0d1a19720c8c0df05360b4a06dc03d00160c040bf819106320d4408b834f049a2e1406d8393142a15c42d081e30115036e09d81e10632244c06d81f383e63bc46278b2f055e28320f1c6171249078618c852703e6314a0c8c03d00160c040bf8351022e420438f834f0dda09340c883930ae2078415d808a83c3185c97a4191827615c42078ddb129e286c6328b3f055e3bc20c2c6ed0e4646ea06dc69f0a8a2fb47d48b1a807b00f4005817f06a20d3c18085710a2a0d7c06d839321020c6450a85a1030a183c30b8eee81b7002c1a7803d02fe0d442b8835f0a2a041408c83010e4621e477786170632036c840418581463afc70784331d81036e4a780db03ee26ac0e38b3e81b70c64051cc15052a253a01ec00b047a091c12681f9069e0d440bf803d01460e4c84081850632285406d802716ca064206dc17f0146002c1a8834f03f2091c11e8301049a00f40c280db1ab209c206dd2fd04da42041c980db004e2d9418c8a150323427404540db8e3e1bb40f192ef05d218341e3865d0e56199406d4185a1020e4c0828319142a064409f8027195e022c24e849f129e0a2c20685391dca30447d48b1e814705fc0058351069e07e41268247047a00f4180827f01462d94133822681470c6408c81050e4604ec2fe86ed05ee0ba41ec80a3210244ac118818503c23f643398273129e102c10f8e148817305414ac12915b5028e12f80a3104e286c14a865516150a5650287f104ea3bc213fc17f00160d441a781f9049a091c11e8301007a0c640c8825b04ce089c5c283d9027625e44a7840d0a7230148a98c0c843f14e460a419183c6213c9774007852a001a01ec03d0726420415d830701162c9c657403d860e494418086ed05ee04ec2059081043e0b7c89590a70462120c0b3840f007a3d0c7ac8e5d1e4a3b247448315032209fa10fc40b210204ec1838b270bfa1214229891308e609cc93d86710b860a2c020901925c6103c84e87f11de2248c0ef828f043e1e5c69d87491a0e386c72e4473a10204ec4ae92e3008212043f88a051de209d440e40078fe2281477881df000e087a229c307210204ec391825f0cc63f642398453129e12062a28bf088e740b493688a488a742045938fe50c1a36048f6840d127e466448c440d8fe2281477882751435102e54788c50e1907e6005835103f219121e8c96518a50e9e2ff88b083f3002c12881f8844f0b9c082817f0dda0ba411383d083f317f4005835102fe1cf41a786ed049a091c11e84e5074e07e493d873d0dda17f41d381f9248e494439b8bb504d507e640485750eee1cf417b8393210207e40c690f70632285479e8f551e42395c13f84a11d0907e61c982bb1e7a3d5477f8f211cae0a3c0ef802f043e1e5c84180070e921d3c74281f9154609cc0a390eb02823b0a1d3c1170e7a1bb41d3872305ce375c08287370ae612741e8c7230a2e416436a818501822ec494d43a78e7a0e4c1d38fab08ce16821d3c57307260c641d38a1504860d7c96a438591e24b3c47c4307964e23d2181cb09167e0bae7d38ada85d30464854408b85d2022c73642e99f12394c21a8f8a81cf275c7e7408b886e10c472a403d8ae2103c7c5400f8c421292005c00b075200f4376800b2486003c1028a64801f00f4376800b24860c1c37186dd0dae2044944400b807a003c269800b01160b9c837878101ce0424106803d001e190c18c894f0dda04ec33982490e4646ec72040e781160b9c005803d001e05fc3c0820b20de134c073837102e209947db40e7937a027c2bc400f881a022c173878103fe002c084813b007a083483781170e461bb400787c71ba249a40b880b501862fcc32287330fc216cc33985c7256e149c4a0868f1dfa0ff48738c18801f022c173800b021204ec0bf803d0b6a1bb400780e70e6627448ff861b046326f42a384e8801f002c04581010f02082c1bb93370bbe1034173877b021204ec0bf803d041a045c39186ed06e60dc40cc80e70e661f844e891ff0cae0914118919b080e1ccc1eb86d50e3a149c47782e910c644fc1cf85bf1df607dc7108ef7001e39c2174c8e711c623844f388e88463002c04582e7021247fc09d817f1c82149c08b8781041a101c0ff810104161c8c37682450e26398447f82e904620e7c43142319c4208c477a42e996422cc44358b1c83ef382474a40e781161e04106840d0c89022e005933702fe039c18c808b0c8628541c9840d0945022e20680e705d218e401e82eb0016042408b84ff03ee49043908027060641bc10285070dae101c045838483ef07dc668858c870b124c23992d325250c0e0738d0a85d7002c084800b007a0ba4181817f0726039c31c811705d6009409f906f0c7247fc2d087e10ce616d40c684a10bd90c0e01e82e9081a1b743f08303093a1b8437188fa86070ba400586e10dc6045c31c80e7081a101c1c242e9881a039c347817f06320e4c38840e780164cdc00580e7022e00f41748643060e083438f87e10cc6101c0ff906f081a) (ReplayFast.packedGroup 6 0x126a13dc295026a18fc0bf86ed043e490c3c0830700860b9c8378b5d0ade380c0cb4135860e0a54005821f0f02082c13e82e70dda04d437f887501fa1c3a09ac135060e0a5410f8781041a07c4173906f008609ea09ac307052a002c10f8781041607fc13e820d03e20b9c837804302fe1bb4180813510f603f42f0847910ea22942d28bb90e5609941a4856525d50d262038cd109350c1e13e8295043e1e0410581ff0b3e4bbc23c859302220b9c005836d046a177a15cc91d140d09f610f82e7052a09f4005878103fe41bc4bd863f04160ae41378301868e1c3a15cc1051f5e0ddc7358006826b04d450d8fa1057109f60218295043e1e04173906f04f909ee1368c4520f20e3a136c34f174e267413d8a0c843f09b43218043043e1c8414a800b05ca1bb41a4840b06020c1c0f8820d12e1102e021826d060e18ec0f8897104da087c36a8349081a006c0138043052a002c91d811108151036442847d1d8e0304092858e86930a54005931b043e0d24021850c84db0a54005826d247610340ff852e8693002c27c8c1b020a19448dc426d84da010c14a800b02224c6c286426d808609b420785710692101c2998b2708523e642878bc317c610545a9426d843e05fc14a800b020a4c341a4826d25660c1c11a84f9098a02fc09285bf0b1d0d2614a931b001509fe00582e516ba0cc210fc21f0c8609fc14a800b043e18fc1a4834709c90d26387833a84ff0a54005821f0dfe0b940828111143a08d4183421f843e0c1c106804304fe314c0f88348843f010c14a800b2476044408c830703fe102c0218307041a314c5db821f170914ce16f89ec84ff0a54005923b060e07fc13f852f846a1bfc1729009065909fe14a800b00864c6c13f850d860e07c44b8427f80860a54005923b0dda0b940888119020a0ddc28686ff04fe0c1c0ff840b915a30d213fc295001648ec38f817f00860444205865f0c7e3f7c5a285a9032e15cc121827f03f23c4a286c71f1c261b941128fae8817046414a800b020a0ddc98d871f05ca1bb420681ff1f5e102c372440da372002a205c6ff0c890ea6112822904d10e3e6028bdb20fa30a21a7c5ef0d82172c2868be28693233c83c8c44860340cc4fb930c85730ae44a542f997b63014885893e832f065c47542b99352071c1a44197918224244588197126907de59d8b2f03ee2cca13fc27f139504d609a8b2e84ff25d458881e322b904d65998b1113ce2c6a021cfbb0086188c021931b2699010e09a8629008501c66a3858c8087172409a80710a4e0444021827f09be102c20681ff04163ebc28b83d92292454c15c8b7884ff01c42e4811105f20ea42e59137081901c6021840d03e204d4320834f0b91010e20681ff008614bc08b82268087168c206820b03fe04d432f871f06320b94184827f0e0a14cc29781171f5e010c03892ef1fbe04142e186410d0215cc2ef838f04920c022efc6af06e10c063ef87310a0d01c620681ff041614bc7d781170b4604d432f871f02fe177c7ef80710d020c022efc6410269170e32f8453114a11e455386890b61168e088852f92a604d4320852e8617167c1854579871e4812299c235081914be5a187068a0f16a43f344c588e6309c19581bb1ada2a22251c22908e5120e91f802888e746fc591858e88a70ddc96e8028881b46e418c430381ba094a09ac307041607fc0f8870d060604d47d791b507b2471c2f8840b8e0a3a8496843cb8a6e2fd21d4c53317f23ed449842e9820a0464376802910820ba21bcc23514390c0e08881358e1a001c172827f0dda181c380822d026a1c7c2ed8c99026a1c7c11687010dda176c4fe82e5065a45a40dc8109060619443178c7506f2187433a869c86070b94196817f0f0244941814379a3122eea1a7c37916990c1e8dc800686070cc464a825286031c1c37889a3160230744a2925d16690bce2638bb885d718bc94d42bb8d021c3214ac339000d09fe19c8318846322b4322422782324bbc3318e8e83f307440e38996800f002c1a88007063207e41758b08843f3a9462e417b82f6078c0e88996843319042074205a64e2dda003c3a9000d078e475817b12e9001e0058351063231940f1831900160d440038c5d132a318a0fcc17f0632002c1a88b3e800f188c00341e382fe078c00583510606001c311934c83c7001c1e5804904ce0f6431d862300160d441a7934d03f2296c01483f507922fc459389f503c507e61ec810501de03ac8018bf1218a078e1798a66800f002c1a881e3000e0c6493a8c630c9a314a0fbcab3166d001e003817f00160d44102830281b7283449d8b2e800f097c0fb811700160d441028bf102fe002c1a8820518a6001c37681f901b62742102c1e3269907de173871f03c6001c005834f06a205fc37681f7020a04641bb82671f5e25220fbc1f709a64d345f88c5303f32edc1f29347223d07de459934d1436319410c8b3e83e71cf439b41e38c5e001a0f0cc15129e2fc429792be827704ec0a681491c1d04ee711814b1d25044e92080c481b7134c39e408b855e22ea003c00b06a2001c322403d8a2a0c1a003c00b04a2022c1028007007a002c08b8801080d022e003803d00160d3c1a8817f049a045c47a8407078e1d9c55d8571081e0d7c91f8319003e07cc49f4007807a05fc00580db0632081413981170bfa)))) (q (q (ReplayFast.packedGroup 6 0x2c4814846f25da0af411d827f0d1a044a34fc69f0c910cfe19f873b25da0ed4351446f87160eda1ebd1ef0a6e416c52985b086c3198c1b0846f07ad0c2e11280290a6e0fbc8f4830a8af315e412946a38e7602c491a9029057a0e2c246827e8d3f43140bb83768d1b1bfc37386898dbe1b8c64c427794d609dc310421f822a040c10f80288d0f0e148a4468589f24a147e4467f88de35a233ac39b0caf045412a461785e203a430b4655802e07ec3718a1c8ca71dfc65c84a488c329bc7668a5487cb2edc1f28bf086730ce4230409d86960272328c13702c9193e12d80288c933f248d390c5250606dc71b462189f20f5230dc6631f9211c41794617845a45a21b2ce9d25960d92307cb93170d183602382148af3011c2bc460988d607ba301ca570bff466451f45f1a2d203a450e45ef84ba14da2f6c6dd0d9e3ef22efc71f10a9172612782490e15088e11182b289270fc441f846f106104d67d786eb005204d41f8883f08de431c24945c3872e48da2d1c02305de089450e4595a53240aa294c0990a52066a2bcc1e50429156e8fe8f6485e70bcc32e40db9416036a29bcaa1114914be223861c884741cc1db436188460d820d5c1ab16823a320d5c1a703563aea294c0eb162914968db8b150b7514363688de689bb03a45e6435786ae3782262c267160d123627c811284ff453413f818a89074c047944451808e322408d440d800e45b480087088817241c48883df11f10e16482838487bb0cf4116927d11ca44e21e9c62f0c0d0d4e1a9855b177e12e407383d180ee037427443bb83f6145c4c9811a876b1bac39b439b89f6213a1c7c04110a10e361ce84dc86f3454c8a48c5886af10cc6e9435181d6298a1a7c19d0b55044e7a0811286931f0c0cd433f8dd60f9a19dc0b507360ee219cc3e507c22d52183ca5b26390c0617691cb06e10be6059817121ca066a175c0c3205d0ba619f83ba85cf188c30342d183f62c1213dcb2904f62db207bc4f901ee4c2213fd31104fd0b0e176838309de177a14ac8e522720caa13fc8c7238509f619f80b084f714dc600427783762a22137c6610e3e1ba47ea426d85821efa125d0d7246108ce39d83530aca01dc58140f781ee0f52118c6031a0908be148839f0f4d089e57b8a8b082a2732106c4710496469a105c4510ad507fe5f08bc1082a2d420fbc9dd082a273a0bfc455235104d638f8894823304f4720410d8a663dc2084c95d26663eca005c00b173d04166cf8bda82031b7c32e40dba31a2f42045cc0d186e14a45f44071985226740e58b2e8087037c273400b8a522e5a003c6ed0086002c038872305ce001c91d83390e0208b48b491b90c9e4c6c07481b903e207fc105838d143a0f744028879022204241e9862f18ea167c4bd91310c5a187433a848d03521a7429982c280e30a54005817f0dda01c400382e50e0208b48b48685026e43bc1cb91f501860aa41754071852a002c00382e50e024cea005c07106a2002c00382e50dfe042419d810106f1002e00380db011604d403886ff0c86043431f82e524760d4431c800b0dda34b4198832d03fe055c11992730dea422c4fb922a8117001c06d808b00e1036e03886ff05ca0d440828111143a08d419d408b8dfe0d4409a827e80e3046400383392476002c376808b124201c4117933700421aa441f4071800e0ce408c923b0116002c49091b9041607fc17380db12f61f1c999859f01d60f74236807081b7001c08c808b001624848dc820b03fe036c43d883f0d1207dc2bc859f0b623f220fbc08b0016046400391b90672248491d81ff044e3bac02185a9168a19042b58f8281b7001c19c808b00160464490923b237207fc1138eeb0086082c08e856f25c603bc86281ec8117046400391b904160ce498d923b0016010c0458109022e321499b80db003e0be206dc66306ee20fc237824a8117010c08c8007263648ec8dc81f105ce05fc04587c702ce036c0888231041a07da118c00726360b4400540db8016046400391b903fe0ce491d82e7011625ec105859f0f8e03ac1ee846d0b1a4ccc98d8b270462351a045c119000e010c98d923b2372082c0ff81f1001605fc3318227011621ec1da85e1049620fa045c11d25c603bc8628a1b01b609dc0458356841b0e3c10688651121087e2cf846d0b1a24bc6a341e1882a240208cc00b000e48ec021811903c2043491f8a588233002c003923b020a046424181ff237108364c3898d20fa265a0cbc5e1004103f6154847281b714945f1907917b5002e07e80db052a010c00582e5263604248dc810103e225c437f8378826b08d48dc40fd822e036e14a821f0f0208340f8804301fa04d406d863f11f9036e09a80db043e0a543c080fd041a07c4021826f11f9036e10f87230dda32a402180fd052a087c3c0813500160c04106817f05ce41bc0f8927504da31142ca907901b504d614a821f0f0209f4173906f01fa08340058579008605fc08887df026a09ec31f8641032e4acc2b98e411bd64a0c5de427b82fe087c14a827d0f020b9c837800b041a07fc3918673238a1cf437f871705d104d607e8295043e1e04173906f041a082c0ff81f10e46010c45681350c7e0f4209ac6730fc2191207ec21f04fa0a543c0820b041a07fc17386ed060e04d432f827b10f603f423c887508a61a2432084070856) (ReplayFast.packedGroup 6 0x183478d83650232101c08641198ae609dc7204113848615cc2bc8f79012a19d430692551e3624f43f48b74812b090c2b98ef903c64ab40fc81e1071900f601e84e5045a191437f86e70452089407b823b046a1c2c08f91cf12da1f7c91c80411f5e046c4ea81130ffa0cba01ec4e5045a089411f823b046a00f42b688071e3639347a780d1005e047c0c6919b236e495449e89db00d629b43a78e9d012a06640e6835d064a3b740b58eb8807b089401e8faf022a13941128faf005613e42d484fd045a191437f823f0612100409685110082208c966896d001e046419290c9018e260c7278ebb0f3a3b7a096c23b047e08a41ea403d8752139411686451cd6089401e81970cad00f611686450dfe39ac11a823b047e08948e785e50d0a198c32d803d0bee01044b0403d8b520c2401e8401026a038407480eb1c8206ac4c18e4f1ea23c740968eba827312ec34b411385e2403a07bc06f0c7601bc173833d00de1ba407b8363027218e4089857115b9044e19e806f0dd203dc1b1813902262d845f941398c720cf42b982430c4618d427281ed169e17543244113867a01bc07b81130be223dc3118635058604e41078245214a14d209cc33d0c4618d416188f704a60af454885d50cc209a48b1919681ef01bc31d822d00de18e419e81390ae2103c08f8add0c6a03dc303833d15ba18e40f691ef075104e6037833d022617c413f8e9c822718e42b982010c6a139207bc4e505820824385406f81ee01bc111838907163eda037c0f715aa01ba03ac45b10b501be07b862f01ee190c19e839d06120e0403a81930ade393408f818d02260e2c3ef8ef900de3ae2089c11f065629ac26e4075827203dc1c0833d0dd60d8c47b8113075e190c16082cf07160b546eb87df110e02941a886a90ce60c2c97883310dde1c2419e807518a50d4615e917b06a1044e19e82cd059e0b04321832b14d61f7c13b80c103763f7408981150336027c8158527085e111c0c38e4f1df63cdc7c38f7b019e0012089c33d11ee044a1c0c23b02710d9646488c0827303dc321833d02720e2c3ef8607129e115472043638daa1a22170c60724e90b560928621081a0d8a0c3c70d168904e619e83b282270cf409c40f785aa0cf407b87010b460e0c089873b20ea402207bc11301ee0cf40c380b085ab044c111c73b22c1087e79884af1e6d061e1678644822703dc19e839d0ae6090c10f818d030e0e2c1c182230c8a1c0411685a3022645c43ef916905e2441408a8079059a09243f14113867a044c18487df1401088e19e8e00843f03dc1218573067a0e74184821f22e23a040c3838907063be406582d50bfa1c0411685a31e6a09a413982c11e9e0a3c1114187867a061c7f3421f81ee090c2b9833d043e0b567008644843f061c1c5833d25d20c2430b87df024a046c94880410a0d061e19e87010b464ba41d98113858229fa07bc63f067a03dc089833f023d03de19e86ff0c5a1cd480d86e70ada114c1c5869501ee375c8148bf3030e0d9483a833d0dfe0cc431f862d0d1e406c2b6873520522fcc0c685a3066e1b9c1ce821f0b52427c0d5926b05aa260c2108b4716263bf433b83d718710b567278f731df63f5c29041878716406c2b6833d0dfe42f4332847505c2094a07bc33d0e6a41d419e86950dfe114c1c586e70c5a1a8c1b2833105e20b5419b901b0ada03dc0c385a9073a1764166824f208e046c015838105f6290a1c0c1ab1c9e3bec7418fd707011a8e31f869fa17a139234ac23b0bb30cf482b4453867a114a1d0c307125e2daa037c3a1000601ba2d6c66f0b5a495a2e1c66f0bb2080c2fd43678dbe0d9c7d74207840e170a125c3ff049517c633782090dd24b5c8918fd48af333448708429079e163219fc6ff07b90b0e39d92ed246a18e419f82c28a6b046c3ef80230a69044e56e86af022615c2161c6a324ea414c5af427f8dd2493c33082c28227044c13f453587523b8413444938c4617541ff8e431492083c7d7849324bd1486018838084030e6c94b82010d2912f625e8e3289471b7c13b8b490946221a23ac6ff0b46045410a44538e6a0eda0e4c1c920450fbe38085f087bb1ccc412400f801e13921ebcc210a42303a10fd03d043e19ca13fd01b0dce1b0413f41138e7641d438f90bd02250f561d490c104a50d9607a900d02790cde17683831eb903de1ea80f685c3168c19b823b14d60cc4170811507ad04e61b2838b000e0ea405f832b04d204e44d84363968a30fc4d5894f06c630521b2c2c121490d8e29a902686a30d4419bc2c1059a4532185c47507de45fa03ac30b0bce0d8c1c591ef0dd60cdc13b86450c4204540b3817706ca01d4332825d0a6e336c2294075822a0e2c310817706ee0e241ee847708f20314014822500e90f7637583371bd63b8c1794075800e01d42bc436585820d94584436387160dcc8f7871f0e0208b42ed8e1305aa18840b3836316110c2e27c830b022a1a7a185c30b214a0b0482d430b8dd60cdc2f383dd04ee1914310832b169204540bb830a88df245c613427f8e761aec058902908de0b0405284cb04fd1b06390873b016211bc16082bd258d0f5636f888714d60f521eec22d0e0249f41ee89d30d7b29ac2c746bb870636f416146af8e7602c423792ed05820af40d486a28d53087c112832b07120e2c8bd41138e76)) (q (ReplayFast.packedGroup 6 0x2dc059814519d249920e9ce350602413a032c0091e5e037c795829301ba38d402780d91cee00b403d8ee9018e10dc69a874f00ca3cdc25981a5024d019606380df01ba036473b8ee900123cbc71a802d086e34d403287550f1a1d4486190db029a013c79580b7016a357c6b080f11dae063c0cf8d1f010e02140e98ea71e661214139839f096216148608f2d1e620da41e682e281e31d44861874f00123cbc06f8f2b0526037471a804f01b239dc016807b1dd2031c0f38991024e3cb40d08ea301e207a42438f330b120db482841e9810e063486441e7816602d425884ad1e623ccc8b2858903523fd2032c7570f521d4486190db1e560a4c71a804f1e2a003411b8275090e06340c782b31e663b5c0e180eb1d4e207c2598f368013037c795829301ba38d402780d91cee00b403d8ee9018e357c6b0843d1e6212c412c8f35086a34d43a787510eae264409390c30f523cb40d2819f03423cdc76b8ea300123c5411b827500c9002607880b319e203cc1948ff7108207a40f380090b0e2a5212cc43d1e6212c406f8f2b0526037471a80d91cee00b403d80c70166096441b8301828a1f7c93242599dd2069479b85bf2505085e48781cb115105de04c8d9102ee11c439091a704ba1b7c37086cb0da6096486282171fee2aba0bbc1770a024312136c6650516024c2f7424b8376351a105c69d1705082633786db0e3e1b4436c86dd0e42188c31a82090d1e0c04101806109320a2c127824d02b1080e36e86d10e4609b43df90ef0726422412690fe817319bc374809904063ef47df85ed0a1a1b6405c82090601080e1c4872525b603ac1c080990dd2082c10183f3243a35a44fb836f21a2427a105c63525b603ac1c0870b0496082c2018def24620fcc127802904b60d32105c70b05364b6c075824b070202640c6827302f205cc13885c307f2093c0d4824d000e18e41a8820b1e8e05144364389a5b61b54104870b05360e240b9821708d24b4a10bc2170b190e2631a92db01d61b4c72f820924620fcc014825b0e16093c1258381069b062c82880b301824344003824d069a0d442e2816487030e042ea8e5f04ba00a21c0c3f30cfd0dee0d1812686cb1c8c868903886a34b6c07580990cde14a429285c302f216b21a6cd6907f213b200fc25b04ce007a19bc33d20e9028605089a6862312449108b651326459a180c6e90bf61c9c37242f18bf2101a0e6c1cd25890ba628c843105421f043d6855485cf0f0424390ad0622021a16ac4b925e50ade28a8b1484fb10bc8cd42238032465a106c5770b510296003871f01ee1cec174820d068e088c1c58389059e029487884b71f6e3a7c32287010bb64332106c27d04460e2c1c4830081430e0c19e923525d2181c132899b25d20b9c05081391d3d02861ce83370706266c974833d014247bc1d9818d000e1c7c07b8b45028a16a47b48efb0c8a091412781a3085e3c747d68e4e81430e0c19e83b3066e266c173833d04be22641c1834d081a0adc10680a1176e26bc22684e4856f0bb413285cf056d083616a82e7067a4ba44cd82f104190d362cb82e7067a4ba44cd826507060edc39582f102721972178c6df0da616348c042e7861608ec18582f1067a22641c182e686170cf498f42f1800e0e0c38f82f1113205c41328301859a425a178d07701ed0b9e47b832b262645d423b80a485ab45d411d883c822b04547d742c7837a428a161c733178d0afe38486f316c50aee4c5830084271c243788b7a8407084c10180288017002c5c742b580aa01fc25490b6852b0a3c1bd427f9c96393c2bd8e1884ef0c645a2422b8c6a011c110c1e5000e0852107c58106e10836331820c83db07d40f641f9872601820f6c0071445078e5a18b5883c342343dd851f095e480c300413b82764b520e6d29f0ff106ae391839300c211742d082270f09005e00b834c832f02d4681416b8dfe08aa09ad1cf085104b602780551c91043625984b11ef503f615d803c812b240c4a28415125100f601e80f70612043404a85fd0e0218b42d182431e6a07b46d583630c2e0fbc94882ed031a03f492a812121562e8c7b8802b1e363a042998485025a4414726412d844203248ed879681fb07ec09a89ac812b043401e80f701fa090c322809503da36ac1b18579246604b492a8a3d23fe24f2096c30903f609dc195847319460afc03c8a0081fb043401e80f70dfe18fc34685a3025a047c07e8119a2e2044e463910481fb044c31f86ff0b4604b44038f7924aa3dc41df8f350612046449e87dd1f0a1a3c12f854d01fa0cac14a86bc825b1bfc32a812d0cea139209ac277060e4074195412da39e046c4ea92e6821b00f42b986ff0ada03dc09681350076040c03c8a1d016a02cc176810c826b04b42b986ff007a3fe401d91cf15c904b607b803d0ae618fc08c856d0ae61c5c93c84e482331bfc2d1863f0c1a094c708846f0fbe3ff48924113a47a10ac73580c3018204361cb846e807b00f438285730d0208b43228dab195100f601e80f7021a08fc31f857304860b147a7866b04e607b434d822d0452089472680d1012a2bb42bc859f246611cc7b38291056a1e9486d811324aa3dc449e803100d5044e112859f2466416408182c709460e8495c4095848615cc04a91cf08523de2086c23f007a18fc07b82430ae607b411682250226) (q (ReplayFast.packedGroup 6 0xf0c79b87051e6a3ba431f83a11e5e019400485b705d23cc43bf8f33078212ac3c78e35006210dc0678069168e1d3c2bb87b508c6121465643a187423cc41d78f35079a3cdc28c8ee90b6e30021e6c3af01ea3cd47a3800907850ebe1d7849d01ea15ac6af8d6111390f0e31f8fe0875f03d42b584070c62139201fc161007d019e71a8065093e39dc2488f3305ca12a41e180c90d4e1214033841f1a0a06843a78413211a1ed409884650df21744341860a80cf38d4064802d00ca019a1d5c5f312190ea65ad868f1e710e8607a824b809225bc1e28623085108ae28c851d1e6e44f4751413d9e620f043bf8f3281eb002407a813d1e5e092c1158cad0fd63cdc6f583a1236244fc5a343a19e6e3cc479a84310a322d8a115c13d1e5e092c79983c101ea14140328009085e115479a822b0222042c74c8e77006a121c1f487b30f5e1eec3ac904f1c6a11147fc8f31254e3a8a115c13d08aa41641154381888a38d2125c0f5001212d4273824b04d3115479a422b80ca16a4115424b81ea12d409e852720b2287c28b413d889a03d46af8d61027903d613480f504963cc21b7c2750461092e1cd909c81eb09a41cd8f350a0a019477480f51e5e416421883bf23e20dbc79b84c90b5606740de81b703760cac76b8ea301c61474097877d0f620e0207acee904d23cd4282806509223ccc1e180f5071a38d421a91f104963cda1c6c153014d0e2621a82e481eb124479984a9093e1a9c73b8ee900aa09a479a84850a0a0024751851d0712088421a80f484433ba4751806501fe042c0b28249049e3c54795800d0ebe1d6c84a89912326088479643898a3a0f0c03291f1207634fc79b87c10aee12e42d78ff1036e464c76b42e58ed2413a134c4850a0a14541c48f2f236238d40048ee9019e0b94134913f096e13b42b9838b8c4a466a1c4c5151e5e46c471a85050012157c77482e5227e12dc8d9919a87030c642a9436f995e3cc42188b630a3a14647518f3703763f421a8c51d16c50c8622c8e348603110c79842e5819e09a4018806500d21d443c8883307d23cc41de8cae84d300c4032842f088201a479882598ea21e44419422b93063cda032c0651dd1079e139827504563c520a4c11f023603bc28b413d9952139207ac03f1c69031e07482b6810b1ebc12c4065828a00240328e35010a3a8c0a48f350076116c03c408581d205140328e3500760024003910500f2333409f89d300e901960a2805f029a499479a80e900ca021409f813d07de0304199408580ca017c0a68f3503ce3cdc93280e9019e051479880851dae031c07a820b0a0a14545448f2f227e00c41df80070236473c0208e77031e0b9c3b28f33090a3f2a105c007023d03d600381b906e203a402f82b71e5e44fc09f89d314062f3476b8f370336141405f8f3100be082c01881b90182033c07a875100d503d60138f2d0f2220cc242847b219e3ccc79583b30ea5031e02f8300810b017c063926480cb017c0a68f3503ce3cdc93280e9019e05146af8d610dae1b8407a8e77005a0d4419082ed05de0b9415b8f2f06de087c9908065005a3cdc0d280cf031e0b9c7998f2d005a013c03d82691fde09cc79c8085053241fa1b7ca6b1dae063c1738f3321c21dfc7f7852e86a3017c1d5926485c7001c09042598eb2410a07ac05f24ca051407a835f017e0bb4177820b92ce09a207ac6e10dae03d206ac0d5033503d66af8d61028a03d493241e9800e048a0e9c18f0aee1cc476b40c7828a29aa044c18f1dad01965358ed68013036406e8e771c6a019468280091e72037471a8ee901b239dc06f8f2b018e02dc05a874f0ea21ed486181d3085e07a479a820b1e6e022421e8f2f0d4a184c43b90450d260ef47998647090e12ac2324089885e38d4027802d00f644fc10f85150092264479680891e2a003411b8485031a063c8018221a1923b5a044c2f10bf2121411082730111082e71a81e91e6a00b42df820b227e0124352925b090a00340448f1504e617e4110420b885e488a0f4c437086a3cbc21f8f3083a7074c79a875121861d3c3dd80091e72037471a80d91cee00b477480df1e56031c05981e904b23cc4105844d1e5e0a8479b8351010a08dc13982e286a306340c78ed701d61dc2105c0091e721a94105434d903e3b5a171c6591e2909660048f39079a110c43b41e99e6609640f48f3084b3074c79a874f0f76002479c80dd1c6a013c06c8e7700f63ba406f8f2b016612a481d9135132214642fe8f2d1e6e336c2718d4683d3002479c86a50c260d2a0e9c0091e723ba40f4922503a507a60d281a31e6e184479641d39e621d543c6806500123ce406e8e35009e3ba406c8e7701be3cac06380b303a612a410f8f330b7e18444228f2d1dae0e7c69441d38e9e01ec4c88f2d0c223cdc0f08ea301e3055c3ef406581ba02cc180400981ba38d406c8e77005a031c00481d31e6e019489f80f100d2079e0a2913d24c903c60328f310962074c79b80df1e560a4c06e8e35009e036473b807b1dd2031c3a780f1024e067c76b406580ca3cd40e98f3700123cbc06f8f2b0526037471a804f01b239dc0168ee90882079c3bf8f33095a121c3eb8ed701e234120e9c0651e6a002406f8f2b0526037471a804f01b239dc016807b1dd2031c05984b3034a3a9c86d845503a644fc41b81e781ba) (ReplayFast.packedGroup 6 0xfc3bf408984e6002407a8003003a38d40438e77005a019c2da80651abe16fc2e284b708823ba479b920f034a339c8ad818f1dae1dfc65780eb079e060a043c00901ea000c6af8d61208e3a6433891ba80cf00fc798800901ea000c00e85bf1dd23cdc0438f2f009233fc28a8e7701e6055c2b38ea30a3e019c2039003252a2ecc2fa8307030a10340c48089131903ce0018cff1cee145402480f50b7e3cdc774806511b24b8c08e84911dae2054799818f0af622aa043c0f51dd216fc79b80090006007471a80cf007e3cc40328433006201a43a781e11d46055c481403f81ea155c0018565041500761eb81610aae082a001c01d1e5e000c73b8ee903323b5c0cf80f5031a16d403280091abe358401f8e350062033c0ea878b21b601a42178437227e32a479a84b709d212848dd403f800639dc0cc8ed70082063407a80091abe35848d88f35007e12dc222807902a63a8c043809f102213a2043c0e30b6a357c6b0849509423ccc7ec8f370af6146c255816c807f46c479a801d1e5e000c73b81991dae03d46af8d611e6210c401f849509a612847998fd91e6e164428c8b56807f007479791b11e6a000c73b8ee903323b5c0cf8041031a03d40048d5f1ac2027c40890cb0b6a01940048f2b01a607543c590b505423cdc25c845909d100760018e771dd2066476b819f0082063407a80091abe358424f8979087a204400e8e35007e093c227838d1e6a3cac2748ea301a612e40718c911e6d007679885b500ca357c6b080cf03aa1e2c86d801d1e2a464455184351e563cd414491ba803b0a0c4bc4003803a3b5c77480031c6a03cc79780f51abe35840438f350a2a112c8dd849d0bea101a043c0c9031a16d40328009087a3cc421a904f0eaa1e340ea842503463cdc79684b92519007604081670335000e0798f2f089e029c085800304963cc2001c0f31e5e0e34751818d00ca03d42da813d089e3ba492c878921861e2c84a878703420144053810b001200fc56e8f3500f6358428e812f0006339c0438273090a102420383c7003a3ccc27484a9018612ec09382d31e720a4c79540f381e604f60658ee881e703d40798f35027a3a8c8d8803507b206342da8065001238d477481a124b2339c3c5878921b6430c8278087227e121425b910f19f6079c795413d81e63cd401a83d901ea06342da80650012357c6b080e902ae44e479b813d1c6a3ba40d281d50f161e2486d90c3209e021c89f8485096e32a4887413d87ae155c17140f387b2357c6b08527027a3a8c07981071c6a0b8c0a9835f06c6145a083ced701ea16d40328437209e1d543c680f98cfa3ba2079c13d1d4603a40c6800903663ba40798f3108620efc07c8485090e3ccc84b81071c6a437479b8589031609944ab410782a629aa07cc03500ca0ebc3b28e350a0a0b8a079cee9027a3a8c0748035031a03d42da80650012357c6b081a7090a021c3b0878d03aa06940d18f371e5a130c8488ccd01e60ca49828107206a31d407c89fe834f3ba401a818d01ea16d40328009034e021c3b0878d03aa06940d18f371e5a130c94641a7890e0c84799413d827a147479880f5006a06342da8065034e021c0f48760834f121c9138f32827b00d40c6806504d21f043b0813d010e3cc424284871e663f6c2bb83211dae069c63e4321945612dc0c680f50012357c8b28f371dd2490c86e838109d109a60c680f50b6a01940f4c78d24b23ba209ec3bf0862107420c903b0bfa12c479986991e7103d6032813d085e0e2c79781e901ea06341348485092a39dc01a8321075f413c0648d1a84d307a425a800904d213aa1d0ca5108c109a66af8d61195103d60f4800901ea125474c40f5827a03d41348e3500ee082a134c38b1e5e04f42218f31085e39dc032904f0e9e1eec22a8f3505423cdc3ab87a90ea2430c02f81e9096a03d400482691e2a0e84275848521e600341398f2b1a2e38440dd800710e2047a1d0c69b0d6e1a947958f39052642e2134c13d00ca07a425a80f50012011c21780070c76190409184eb0046121410a827321e507a609e81e904d10b960748007241107a607a83a105c638d41c58f2f1e660f0409e842f00ca110c79884a903d239dc827848705ca1d3c28c87b51e6e118c25c81bb1a9d07a6799813d08863cc4254838b1e5e002407a83a105c638d4018804f00fe10bc0f4818d03323ba476b80cf1a6a43740cf874f1e6e049c25c81bb051a03120f4c04101ea0e8407481e887433ccc1c58f2f027a10bc75184550886116479a8f311c6a1474018903b0f8a1d6469a8ee88717113409e42e381d200ec0a982e285d33a6473b413d9dd2002417483d707860e841ea83cd027a44fc1c583ae879b0e847978009090a3a641e68e76827b2d8c1d08f2f07d20efc09e43e985d2019400483d71c6a0e847978031019e01a43a887910a4e40841f443d782c22fca1eac3c305d200246b091b11c6a033c1eb8ed707de0f543a787b507e63f8427284ed145e3cdc25b8f331e6212145cc43f3a42637f21eac3a11e5e0ba48d88e35006201946af8d6107aa01a21f7c19b07af0e8479782e9236238d4018818d00ca357c6b081991cee0f34043875f21b6413c1eacca9075d0f360048485090e29d40cb90971e650f0e17480f50ad50ebe1d08009144244fa174c0f505d23d1c79a42e98012))))) (q (q (q (ReplayFast.packedGroup 6 0xd6e06d856300ba09cc1a8c341069b203c3f043418f9a1db2194c3410652229c003834d00fe3e8c43e434d90de20841a8834d0fde442c42f87350e46203c6eb434d869a220a1a8ce3f10710d3606d856100fa01fc6cb8fa310b90d06194887f10e613dc03e807f0b050ca64538007101e1c84415426d84da011c29b43218186182213ec55904f90a361468a7083f31c8c0fc430b92fe2c440e58b9e81ab035403c43078c9a318a180c1e5051505ee0bd83a685eb3d347b2839f1ded0ba612d802085cf485460a403b80760522172c2e5198d0b466b282d085cb18ac66b40db86aa036a171c8cb2062237a06dc63f000e036a14ac3ed06c1036e3218639052a036c39a8a61147e1054171871d0da61b542918a7915ba29c42988ea5132a2934540861b148616a48cd8f9c84fb09f41af8ece85c7001c54180db8c7e0b8c06d863918a10b8e06d901b222618fc1718f271381036e88980da857f127427240db8c72406c06d83d9052a452456740db8e6a1c7436a901b22262af406d8acf057e190c54b42bf90d60afa06dd1130e6a406c55e869b052a1c7436a85230c6e2a5c20a80db0a560afe28b8ab081b73de4863836b01b63e1214ac6390e6a1c7436a82bf052a148c3218c0b188e30cc5bd85312332145c5f2429585c60f6414a85230c72311c8ce8a1085c71cd483a42bf8e6a33da14ac0070a4629f213dc3d304f50a368188afa81db008c08180ed12f5085e10b88e2839f073c6164289804e20fc2ce403d8dfe1c1432183450c7200f4392871c85070ffc94b8047029109a6003835a84cb0d040ac424b8a9615145eb422f8092473c08d83ab1d59084e366821284571c841b24221896e443a032c43700c906063788180843f1a2c914421183be084210ac04126890426371810884271b6c99f41ed885e22da0f4c1e116ed005601780150529078631c81e083cf0afc5c241e1970a188c10941d5867a36f20e9c2c10615069e5098677142d067e57a88dd02522a1a0cccac317fd04f609e89c2831f444c46541899b2213e407c90c4830b442c28783df16c5060e2b280e683031bdc60a416d8bae17ea092c6b30249054e0118180818f055c063413d83da2b32092c7210cd204f4238812502a61cbc0b686cf12ba09842e784cc82db1c844c041538e42162439786ed017504f633487210e5e1b342c68aa709b2351a092c13d058a0494236866903fa04be0a9828a824b049417a85cf025d0496092813c82a7025c327413d958204be12b84cc824b097c00380ba810f066c92580d9010d04763749316820f059c4be40f9808203ac0cc811a81eb009c00d821481b72b64569867715ad022e06d808a81e73d6c72840ef828a201a044c36d149d021e250920f1fd901a63e889910f41019e97f85a8807f18a4822401d8c52466a004c5771f99000e0048f31096e01a47f980091e6200fc00e8003079e145c033406980120c02032c0311a69002601f8f2f003a3cd400180f50b6a019421880870a0a145c07780091d4614748a187cf0f7642340f0903b23263cdc1a68f32801303d4043803f003a145c07790590a0a3cbc1df8f350862000c2da8065001245d47748ed723e23cdc89c81531c6a00c406780690ea21d543c8878d106619f424282e8810f000c0448e77010e0b947514087810e03d400e8f35007e3cbc218851d09a62d8a044c087003a3cd401f8f2f086203d42698089010e03d4269803f0102136400e8f351e5e10c40018065192a03cc71a8f33094a032425486631afa17f41d44087803a3cd401f8f2f0862000c03280091d3239dc0438f33090e03e47518c951c6a347c82783890e9e14643da8f37233e3ba40dd81d281f3021c79984a90012000c74c8e77007e3cbc243801d1e6a10c407a85b500ca14746798d3f0f8215dc7f887ad0416464c2aa8ed7063203ac39893130311021e00480031d3239dc208801d1e6a03d42da806501e63a8c28e8087043e3ba407c91cd1dad03e64bb867c81e7007479a803f1e5e10c40018065192a38d4827874f0f760a8479b901f020d021e00e8f35007e3cbc21880f50b6a019428e8cf30f821eb42068554807f007479a800301ea16d40328009087a3cc402a8cff1cee01ec01f8f330952021c0798e35209e03241c4874f0eaa146428e822b0f1a3cdc75184b903763ba4073867d1dae04940629305051a0dec79640f3810e10f4798801d1e6a113c1c6808986a23a8a043c43d1e6200fc79984a9000633fc73b807b00aa012400e8f3501ea16d40328d5f1ac210d471a838d014e09241278ea3000e3ba478a8f2b0a3a06840198275045e339c796818f1dae206c0da8731044237ac2d2848519520f4201fc43d1e62007479a8009010e38d421a8009003a021c71a83c70922000c67f8e77087a3cc4032904f0eaa1e343d6803f0a0a1134204403f803a3cd400180f50b6a01948a185511d461464074803f1e6d021e1e384911f9a113c20491470c6a4882033c00720c500fe40f80f91dad00760338087007e007479780490a2a0f144b784090cda194a00ec089001203d4001801d1c6a021c73b802d019216d403285bf1dd23cdc0d280f31e6612ac1e08487023a3b5c09e8e1d02da04bc3e5416d873a3ccc0018d5f1ac2118c2bb8731036a3cb41cf8f2b0d62384209ec0650f1604be86d8d04823b063c17340f380ce) (ReplayFast.packedGroup 6 0x360c69e80650e9e420c6bf823d1ab6332c90f830919b204de0aa8c7881c7038c645803718ed03d637586e70dd2191421780130e5a020413a800d05161d7c86d9043192e1f5415c8c830686381a078c6e90dce1134322404d8d961cb42a0402d848e08d40268da11906013c0098d7f01a21ba437586ed00060a3c226804b05e2289c6d184850922026c07a8da7005a09cc2548231015234740e081c50fb101366418031009a36cc0098d7f0dce1bac11a800301e2110c0f084371b561dfc2b585711b4e16fc0a284ad1b5e34740d283a681e3004c6bf80d11b661ba436586c90dce4b0c6d1842f00090136009823500361b243678d7f1906000c6d18031051e10cc0f08fff0c5e11543a78dab0f760a846d78cdb065a1d046d58c83086600c40098d7f01a2369c2548c090712067428e8cf119b9006e37486e7088605ca009c3f901e2004c396801b0ca601143bf804d1ad21bb465780250dd640da026c01301e21cb400d8653195e020437486ed01ea013200dccfb002709346d180f103c210cc126805f00261adc89690f12256121400d82310137368424f8cb4803705140ca4013848a09cc0788137049e004c657801b009a319c7f6922305110136009843d01c603c4657801b01be1b9c375872d049a1adc67d90e90ca6026c0268145081e30c2026c18d0b6a3474026839d0321038e018802f1a91004e12780df01e2078437487290dce1bac12686b7225a0a7c87886ab0976086c89583b70b6a33dc1658d23037a16040da8571247e051447a8013197a319c2198cba80271ba4375912b247e23d41ed819d03c21b2c8f690eb0fda06340ee8013191e352c6938b0d19c9004e0c18c771916326c6358c6f077e00dc0718012830710cc6a487e51a4904de1398081026e0a6c078872d0ca632bc3bf831b2336009c895913104d504de14d80f10dd21ca4375872d01be093435b82d3225a43c489584c1076e12941c381368027147c0094137a47e23d2078c23b026e0fd43948183049a03c422a8b02837737fc6bb80051bc903c61fa8183049a091409b842f20da03c41f4418380ee0fd2082c897020904de14d824504760fd403b824d085e060c22a8136836736bc28f8cdc81e31b2436780f1066104de366816507d206ec0d981b9026e163c1f783f287d33f3c1848d1d0006320c6a080cf07d20a5c8788db283071ca42b285c7030619447db43f58dce0934317824f0c0e253c0cac19507e90fe6126824f1905065637586ed07da06cc074819487eb1f7c1f643f38d9e1b9c6ce8daf0b9e119a1f7c6e704ed0fb666e8c83028e34721f4c1df1a62178a1e9cc4d0cee31421e7cc411c72310a0f4c4ad235d0126024896e83cf001c07b41e1879e2dec0f481e116fe079c31f8ab3170507860f0825f000e28fc8188ae683c307841e943d78e461f8401043d396ee0f4c0038a3e87ab1c8c3f043d391aa276a1e7c62d03cd0ace066827505650f361a280fc879708f46d543c38a860f0a005c60f00150f1e57e81f514510f16302800286cf399476881471e1905b61fa816c8413096c1b3411d841204721e1c54917ad0ebe1ad879a80d31b2c37486b480c30184034401380c2004a1d5c06120950ea603091a2874f0184908439580c226421c6c06123490e2e0308836871301843b9438180c246821bdc06107290dae030917c86cb018439f436180c2343a1adc0610e850d460309132824f0184093434d80c242da1a0c06121f90cbe0308744865301843a542a580c21f4a02bce0b00ad09f62ac80da84f3181434e426d8d8a3094136864316cd09b61978c25065209e41368341164909b61978c2504fa2afc1a38c17054a09b45e5810b1d56263a1a0c32f184a09f406d856117ea21ac5e5427d84fa3094197c2a50e1909f613e8bcb04da0ca631c8c1884fb0ca413e842f06aa18b47008c1d1846265434f8c2084fb156413e4329964a0cbc2ac8c17164a0ca4496432f925a09f460b832983a20ca213ec62d13c22fd460e8415125a0a9455f812904f90ca660b85bd054b0a94496853917e90a961528279157d0a961e58c25068e305c2988bf484f3001c8898a6884db001c136864304f2001c534427996ce09c61f18f0484db29a48b68c2484571ca41dc8c78832b2f3408f41778dd61b9c2b841738c261912037c00700dd02e615192f881172f4c33b808a80ff07445eb406180c21c24379887c80fb198c23584bb0cb901ee19882a7065d018603d807d032a211c6d4888b05ee229c030837b069901f6030880a80f7001c4164061914e0654030807d108e206403d863f04f2228203ec07f02e601f2044c17125b501fe04480b904be01fa0b9c22b0c66022405c822b04e205cc03f8177054a12ec878825d018a4a0c13642719cde11c403fc07f1126366c44f407d910601f403f85831eae20ea115c0990113373442c4061868225cc194807f00f61c8c390876d00c208ac66040618eda28ec3908723013202241388061018611fa1a0c3410653001c1a641958652229c06d85630ace156402e819502320d4403f8973069a1c8c390876d0ede08ae8e0822a832b0ca4453836106f60d6c06d856300ba159c293873b032a426c1b58364832b01f403d81950ff50dee3a3876c86d71b9c407903d030a3e943f7436580fa01ec0ca87fe86c30ca445380db0ab201f403d81951005)) (q (ReplayFast.packedGroup 6 0x5bc67c41918026362c66c8cfd02de363a066c34302ed031e0028033005a03340c880c6832b16fc2b5419185460012066c02d00261b9c375830923e6094c1a1831d0aea16fc6ca8d331aee1ef467740c780261ba437380c7019a354c6ca8d330c8a08f42fe8d7723c6420c3a78aa3028e1e0c67740cd8dce1bac0de85bf25be0e62063c013257636bc055c1bd073100ce63987630b7e326c05681a50dd21b9c32285fd005a31dc0098c7f18f631841d48c67095647b46494005806602ac22a802d18ee321c0098c7f000a17f463981a3015a31ec63083a918ce129c06c91ed09da324c2df84ab193502b611e8c82815700cc22a80ab0066001401680ad00261b2436780c70c3226e419a81630455031e00981e102ee05140b18927018e10cc6d140c7802603346c580c71b9d033600980cd1b0634646cc8cd909620a6415240cd809e2a8c3a780c71b6e34946ec84b10729031e37486eb0dda101c00b849f240e06345518751218600bc11b8cb71aba329a056c6e700661bac2b88157006502ae0198005005a1ba437586ed1a8a11540f080ab1a9610cc6a484070922127c6a68cab095202b40638cd2815b004c69e82910dd21bb40d6927f235d02ae22a80131a7a034430c89b91a7202a466980ab028e3442054c6e70dd605742b84033800a18bc0194065885e17f40098c971b263784226802f01a2374c03583bf0e9e1eec841841b096237ec30a8d7303be02b2019c065000a17f401680130dd21bac0f080f50066325c02acd931bc210cc6e98407093e330c6d58c61047a35ca019c1e1005a004c37486eb030631fc6438c8f052201542188c8b080e124424f84851926319c2548033019a09d405481a318e5060e0f080130dd21b9c375872d086e10d46e78d8b080e127c242828b197a09d4118814503d903d663b8d4b086a3542032c02d096e110c0f0806518ee03c66a88437193a3522032c0050dd2110c0f08619096e17f4375806501e213a420380d901ea05ce0098c7f086e361a078c1e100261ba437580f118fe10dc0248d8681e3001439680f10ca503d607a843718f6318463340f59ace318465d40f1802600b44dc81e123da011407180f11ace10dc63d40f18bfa1b3c37586ed00a6077c8f0879721061d3c0388c8b190e324c1e0835b01c203c418c898b174503c637386eb17e21514295894f061e055463540718dce1bac551854f0901019600980050886184c30c85fd192e364c6e18dfb1ae6013c068829122ee31843cb90df198634ec06c91ed008a08846f68dd3090a0f04256846306c20d342bb8df9033a1d7202dc01309da139404880d9009a364c6b98c61198501360f086eb07862542002c065000a1ca437486e70c8a11542e3400580ca1ba437386eb00b61394226925b000a322c64b81050f2a0f92002c02d09ca1134071844324b63a2c09c842f009a28bc0c8806b0e9e1eec0388137053200140d8823d1b5d013627284430d9a496c373802d089a038c7458139085e163402680f101a205ca078c0130dce3654030c40d1689016e01680130dd21b9c39680610516036424f8a2f009a191436480650d1e00b4009842f0992110c078805b030603440ca8d9880b7016c88d877b047a43649664061890a0194016801301ea2d2c0e0842f089a110c22a80e30376018463f41bb80261b9c37581bb1b0e362c6c98d951b3212c428c87f323b906ee068806b0e9e1d443dd90c300e204dc14881b11aa603440068cc5037628bc02684ee836306c4259838883831ba470f41279916323c63b87db18f500160c8806b0e9e436c3dd8071000a37946b584b306c1001602784b1000a049c0d88d76832b004c6c38d8b1a7a1f6c6ad4191802603440648cb0830710bc347802d0dce1134221845501c605ce035874f0f760b8409bcde91bf637646ff83bf108503d637486e709921912078c68f0dce0b8464f40719b6e36ec6e182a11b8d019601680f101c61ba43738645085e110c22a8065030604dc269806101a201ac3a787510eaa1d5c86d87b521861e343d4817301a212140098729077212e400680f5052201c46938ca7092a34ac8cf82b50aee0d3a07ac4b90d9a32dc24a806680e3053406886e90dce1bac37681a3073e0c346ae81d9163a063429f807103ea28c2030c6e70dd21914269848508aa110c217802d01c6322c6398c87191e31dc0698291034603d402a83bf18ce125464984a9056a01841a890b50f6e34ec89a83eb1566119209bc02d01c61ba43738645085e110c22a80650306004c09b8c8b18e6321c6478c77105201541df8c83047a31ec0ef81910f4a437c1978ccb243e03841848c6b02aa1ae20c8c291061a0acc13991bd18cd04de37386e90c8a110c21780d100d61d5c3d4813702e7352c6a28d1103461f440a683ab0d3904de37486e70c8a10bc068806b0e9e420c0098729077205cc6908d1d047a345400a921f061204dc66741738dd21b9c322842f01a201ac3ab87a90eaa1e3422181731b76367411e8d63002a001414783091b9631e40aa8ce1054a12a43a08dbe82e7053406886e90dce1bac14881a3073e35740ec8b1d056606342da853f02e601c418585e9223d060e64b8dc31bc234bc068829103460e2425884a91bf61d046f641739b6e32ec6ae830d031a09cc712406580261ca41dc8455005a361c63f8d931a32) (q (ReplayFast.packedGroup 6 0x19a43368643000e317402c805b15022654541405b80b62354625405b932a268462740598cc619c4321862f18ba19a40d38a130cda1934506404d808203e44d9404b86720782024c00507ce1cec338800b1f7a026496d8a3b21da090492b4045800a0f9a01fc05909c900ce8cd8da4805f152c0f0401d845a1c0417682ba80370f84016401587c60782009c6610925002e93d8005800a004c03b801d00161b9c3758251089218bc11f8db31b460f1429640138036078400e800b000a004c37486eb1b6635fc14980151b4610c46d0802f0492101c34d8d41090a1e8c04d4015800a004c6bf800b1b66078400e86e90dce1bac00a84b71b42092411f8d410006466c3bf8ff31e8e17f46d383bd081a478c25682df0f2e121469d84630aee004c6bf801d0a4e1ca468e85c7075206742d9401d800a011401f8251003a056c019403f808a001437486e700921914128823f049217f401f815b1b550126002845b0039011600e8045000a1b9c375845b032900be00580050d921b9c0174045800a1ba4373845904a201143228033000a094400281611b5501162fe80050492002c0098251047e35046d98cdd1b5e35fc00184b3035e0ea468e403f800a004c8b88d411afe000c6308cb4805f08fc034401d800a09446d5400b8016006e12880048017001437386eb0016006c997800500ee36ac37386eb0325006e005800501ba12ec893400b800a116425d800501ba1a940098d7f0dd21b9c0f084e90492006c3228d411b4608fc2fe800318c2478c65a809b0f3e45c48f683bf08621f146d38dab095216fc0ad81b3083d0016024801d005e00fc00284d9001500be4f2802e807f00bc0f080050dd21b9c37580451916012c7a3402f805e00fc64b40458dd21bac203849f005e1ba43758407090a004c63f80050d36319c0228c9f05261e8c8ef8c76808b1a94002402f803a00bc005c1e10dd21bac203800b009900be01781e1009a00fe375800b80161b9c0ca402f8016001436684b909b21244033400b800a1ba437386eb0d9a00bc02481e1007e002c022804d080e124426c858d00c101368e98356808b012400ec01d0009002e00580490089012e26c840d05bd01160b18176807f0124005802f000a00fc6778045015237e2022c0131b2a01240f0802f000a1ba43758437086a37546f28407093e012c24284d9198a01146a9403f9a66051c0d080131b2a1a946ff829301a207840268dd5006210cc1c58de5095a00fc6f8404d8026365414986e90dd6101c248849f1be207a466240498c820012005c0051b5e347402484df09aa11546d585b70dda29c43758bd71b561ba43738105217e002a024c02f000a1ba437581e100921d8c26c84d1080e36842198da30c520cca024c1e1005e1ba43758dab086e10d46d080491b450116125836e80671b9c37592711b5500be39486e70dd6326c0178c6b008a325c28d80330b8e3d1a019c00500661b9c26f8c8318e616dc5ff83430631011600286e70dd64744938402f800a1b9c375802f008a49c464b4045800a00ce37386eb043100be0aa8c82805b19040f040158dd61ba4203872d008a194a006c6fb13f500160068455001a1b2c373872d0d9a001425a84bb0972133c2c6865d081a2d146ff862f24e90016019800d085e0014016804d1aa211342218dd300ca00541e58d72802b00bc0098d931ffe1d3c3dd8de1077e436c068804f051e00543ed8365061237ec0708cdb1bf212bc90b834d19e604ac675404d801a0134373862f00ab103462e404d801a110c019800d085e001401680130dd21b2c37386eb0e5a1bb422680e3009a01540c987f3020a0e84036874f0f76016c12983430632235415c828b01b228bc15182d50cba022c09b405b847a05940dc832519e10156002800d09c20b1c39485c6809b17f46404033801a110c0198c8f192e1b2c373872d0d9a12d425d84b90992133c649865d1936163413d8519105d00ce0068443089a00b4002842f0c5e320464f80ad024d0036002802d00261ba439486e703c200cc32285fd00aa31fc64b8c77001a322c2188c8f096e186463d805b18c2319c06c82a305aa171a006cc77192e004c63f86e90dd61cb4203849f090a0a2c633804d001a132c26d875f23ae437c06291e3054e31ea02ac6e90dce00b401986450bfa078402a84b701e21ba4373802d006619142fe8055096e32740f0800500661ba4373802d0c8a17f402a86130c32031c21b81731ace478c841874f00e1031e25b804f0026364c6fd8d7301a20a4c1088c6121be330c06c91ed1bda12b41a6819d214501560f080130dd21bac07a818300a900ce37486e70c8a03340638597000a00cc01680130bfa057495d82531a8234746bf89b91b6647cc153802f019e0694149810d0d220fb41c5415d802608f4054815d1a7a34646cc8d5b19b212cc8f282a482bb013c068815d1a22355c69c8cd3034a12cc1c6836b028e2b7a0aec15d096612ac6bd8df518c247b4664415d81a2057468a8ccf035e0e020aec0d1034a0e046bd8cd505260a92066c0c7000a00cc01680130976320449384bb19021b9c375801b0c2a15ac066816f02ba31c20b7c4bb190217f4154801302ee05147cf839307320d741b6819d098206440b78d4b1a4e35ac6ee84ab075105be06884af02de334c1c08cd482df12bc28f837b1ade) (ReplayFast.packedGroup 6 0x1034185413d881a04f20cfc40d169d06762068532833310344514195881a2bd20c8c40d14bd062620689e2830f10345254183881a2c420bfc40d167d05ee2068c6482ef10345db4173881a2c220b7c40d182905a62068c3e82cb10345f84163881a271a0aec40d150d05562068aee82a310344d5414f881a261a0a4c40d18c5051e0f085310b7904de12b80c48267103450d4127881a2a1208ecaa104d904261e983ce812319c404c870b01220b1400740d789f209b2015c72305da00aa068c3f10211033e36d80d08147163413640718cd248d405880d7053a06a2024c3df03c1011608e873b058245cc067804517aa155c0de8ebd09c2428a022c0cf014602dc061848d04da0b048b9873b066e3154038931906aa0c640228049176e049c0b3812b850a066a093cc631f7213dc60a40a38e760cdc1609173014602341a440a3819e0b048b9873b066e4c64024906b008a2fcc09380a3225e255c87c879904da06f43dc4127809213a2067d31920d60b048b983550e760cdc0038049024e0c6420381190a661dac0678349011a13a41aa873b0ae23af2093c73b066e41ac00382c122e60d240228049024e22045d141278e760cdc1609173069202340bf8127099e1602093c1bd18aa16ca07ac0f52209044629581e0821f1b7438f92b08213100412a410585da1c8c1048a3881ff144c47a40f99ee63dbc2bd8ed881ef06a40784005800a463a07ac0050a7503c6002822e81c7001497a40e1800a1e4a068c00506c5033e0029276819b00142ef40c9800a338a063c005248902e60028736815b00149a140a9800a3282051c0051021026e00292b4811700145be4085800a274203bc005248d01d6002928a80e30014927406b800a076a034c0051f790196002904080b700144864059800a125a026c0051fa9011e00286b0808300146544035800a3f62018c0050e5d00ae00286e4801b190c0158319000e00d422a866d001a00c41fb851702921b7c8b1403580b2198c032826d009a00c4269800d129e00ac01a8527030e30fc02390271266258a01ac031001a019426983f70a2e05242788041094a117401a826c80b30194136804d0062134c006894f00d2473c01583f700b219c42dd8b4500ee025c293859480b3016c17f400d89a600c4026806504da00ac2af811100b219b43388663081a01ac03482ff1e4e01c4006813c80e30bfc793813d14260b5c244406b94ee26740b48afc80b301c402c406994e2256c5148fc714bd0166032803107ee043c02c896108ba157c28b84f104da15fc2698065168901661fb84830b86157c28b84f102220134015825d06320b9c6318c530b9a1b1c54282d9161100c6269810b009a019401585a90c7609dc03a802b063200141fb802b00ca09dc08b810b06be0134136842f00d21cdc045894f073a16a475d8ecb0762257c7588ec51d3600c41288e168063068c069818d0062053403587550f1a01640eb406987ee042c4a781170056019413b85a9010a009c1af804d04da4a740458e9b1d76094470b814d00d101d61c980748117253c0cf81992062288c4998a5e80d31c34034407584d2119c7b4404d809a134c0328075010b115433a407587ee48b4013807504ce16ea03ac09904ce0082026c4d3081a01945a28075129e01dc293804c80ef30fc81389aa809b0134331807500ca0fdc33885170212001c111407580560134331866d07ee157c088851709e2314c5428c1518c60c1456d404d80ca16a4136802b07ee01c45a2804d00ea09a40bd8efa809b001c0328071168a09b41fb8077239e013428b814909e201042dd806d909617da026c005005618ec0388065168a01dc4a7806d239e456c1fb8527010a0eb402685bb04be286c2dc8f2714e10216015835f00ca2d142d480a31d7501de1fb806504da01d62af810f0906145c12d84f110962582038c02b063101b65668c29180a053c4ce4069950a2184629406588aa418202dd113027901665a285b8808f26340e48af4806b2d142bf402b881a134c003805b0e3e00ac08580f70c86190400281f28057016c00383f700ca134c0c48643006a3174015800700b61c7c02c806501ee253c323830902f616a45a2800707ee011c22d803a808f0fdc7848505090a10bc7168031008e03e40208ed50292344c22083671d360efc41987b3211a1ed4099841708ca125478840479e1200c424284a51cea438482182591e1900d6002800700b6019411191cf0e3e03dc3218309085e17f42ed8701045a4c1c8e484d30b522d14023804102f638b47768ee71cea0324833402b8c86001c02d871f07ee019407b894f0a0a1214217802b0a4e155c0bd8ef5006a010408d80e101d2110477b806900be0542034ce2100623a4418488330f66423464685a91fad00d61fb8ef50a0a12142178e7108ae110401a8e2100d23bda015c00700b6019438f83f701ee190c2828485085e165401d802b0082134c0bd84431dea3bdc7388e2100d30214419406587ee016403b83430abe043c981851709ae089412e89d312c211ac05c405b87ee016402d80770686157c085933101fe4c0c1cd84d70b760894823828103fa094a02dc64309a60194320805a80cb001c19e80f70e4216a45a28db080b7001432184d300b21cf481e84d30c861cf42d48b4500b2375c36d80750ef10166206862f0cc6)))) (q (q (ReplayFast.packedGroup 6 0x265402a4039a0d6075200fc88900e90046045866101121c8c032804d0022011c0b2801f02ce00e2032c08900ca05fc049cfa902f5022631a808a808f022c31a804703e205b486b85fb080a024c0ba80890521024e045801b008e07c494390d70bf618d404982f902da101433383fb000e1c8c1b8810b02061f7c06482b7034e03540448d790e020c9c18f80550d1e067c08c814b01e5024e045804703e205b400d90d70bf6101433392870e46024c1b881030112008402682f92551024e045804703e205b486b85fb080a05d404481490c6a188c1444047800e1c8c049804d011618d400f81670022062417e8a71008e0642049c08b0c6a01940bf8fa102f501f603e85c68117001c12c80648113099c014407d9d7a350a032c01b026500e60c490b2802305e4008401f803600840088723003e02dc925914d00720dc4054801b004208340c48059020603ec2b781931f0501661bb807c80731b8403e401fa496066c06c801b0042027c10786e30cce053c27640118e4600c4049804d0022099c046801f033a492c014401f803e0234133801b0e4607cc0f485c103b6066c9258039013e2c1c01489bd01d203ec0458e41034d007e36f865b03d1004600d80110dbe1b8436980588023024c08080650036007c0f681e90dc60dc43e3895d058e402c008801b09de019408b80890c5e084a08bc0d7050a17ea00fc0930202006c00f81f30b36066c9258e792016072485189b2803f024c080801b0dc606843e3895d08fa007c80581b103360a1c2fd4101803607140f681d903ba43ea049c01b0042024c0ec81ed03d2131c080409380360084046826724962c1c014922f023902360d081d703d1011e0b3912902f1006e00d804702f205c40d981b104be05242e6808d04ae06a2023d2db0366097c02381b102921734046d10702ed02260d882e10345011e0cd801b0126023402381c5037a04da023c11d03e60684327401b836606c4044817704be05242e69107003606cc0d88179008d006e00d873d0e4600c408b812a803709ec08b808902ee006c0d981b104be052414080d721260592140c25710ae097c0f481f3145645bc76384bf0bba066c2c0850b0dae0a0430e823d076509ee044816904be05240bb845f1f4605ba08bc25f02f202240bb814903120c4c0b74089a5b6059c13d8169225205ba00dc01b02f206cc0d8804702f6097c170869c808f011c1b8825f0dc605247e981e88037006c12f8148803701540d981b1003605dc0448ab302f5006e32381b308be0a5414c811700350a660b284f503123f0a14ac647036201542e582e10c950a46311828b82920a2602a82e119d906ce0d9825f0c6a17f41708ced02910a1631d8bb283db05e40f6408984ae0224266427b82f24b6a13bc0c1016e12f213ac007024e06c403a906b038106560ca827182224082137cbf302b10756022873b04de07541c180b084df0114136c0070443049409341c19e4e04ca03ac04500ea0cf429e8007008a444c09340b1800e070203ac075016104f6818817280eb001c0228127008a0b0403a911320620bfc31181b1027a3c9c97481628233383475c82191d6d025e093809705f501d603a8045057a0b3c09c811904de0b8208cc119059a0b3c126866d0c76093c2fa82211ca204be7ba821b1ef904661be804c80eb0114160800700aa049c0d888d5026501c6097840a808b190c13e8355000e1cec1368119016248d4814815900ea079c03887c30089018e10d8ef700c63ada136c27d041509ae00a900484d3159c06d4259836209567938126849726f42a384ec84830fec5f341b9898a096c339418982d216640b74187800e06e40c38f270311026e04d848e846f035c051422f83b607b20f0c43903c108ae21d81e0843710cc0f04219886a078210ac43703c1084621881e0841314e40f04203882a07820fec53103c1062e2bb818a83e7163c13641ed8b2209b20f4c59304d90776234826c83b711c413641d988ee09b20ebc47904d90726236826c838b169413641bd8b4e09b20bcc17904d9068627f826c833b140413641538e4209b2076c15301d9043e391810e8307198c1904045808a453207fc3c901fd057610a8e24829f178414a412f8bce0e12092d1130a79041e432810720250396003812681a3078457b822723fa03944e440bb9d4a078204dc3e103c1026677b871b1e1500b61f1802c812f0b6416b815c808f097c0a480ad06e6018432081e1008e18d40d885cd012e453c04c4097812e09b400380470c820db404d819a812f097c02380070c6a06c405680610c8205241b980bb0036025a05dd1090131011e056864103c2097c1b6837325b6001c092826d00c218d402381b1017629c41388bd6817706c48b58b1d2026053a04dc25f0c6a0da412d836d054602b445e8881011a024c00d8aa50c9e026c20381bd018a12fc261849a813306841d28182812f06748a9406185921ce433586a5040600c2023c635029206c409287230cd601842d480bb0132025c783804701a2008c01381e5025d03467d785170a4e16e40b440998e4619ac25280471369006e335801b0132070439181250b5202ec6b48047060203420e0c173037740c409341b9a29e078200dc635029206c40bb801b22a506ce31180548363103462941ad881a0f1a0d3c40d129d068e20683068343) (q (ReplayFast.packedGroup 6 0x8240174039808222cc2fe8135015e00e404a8203005f00bc60040398082029445985fd026a02bc01d83d900721a3c1208f0f2292042201cc011015a149c272896d1a8e01bc01c40ad8022149c27284b9015a01be786806f007a0824313403b8a4e00ec78182151c4d02be05782030b7a3002057c0990021029600880a5119602c40e38a61005a29f403a8209040602ba058c04114650296008862d0022029431c8a78814b00440208a7d146602c40e58a71014a00442e585610daa2e32058c5cb016229c400885610bd60f6428b86d5014b0d6405240b1802229843218146815f04d404c40a587ba004204fc041178a028404f8bd6814300440508bc50c8600440038a571562029431c835917ba18b45f2820312aa27cc05780bb172102be00880410e66002c8cd83930ab502960208b1d1236082480b40a18022001c0508347023d02865eb8bc50082027e008864303fa3aac58e409b868a0042020c01106aa0044321804080bb30040808c06808b30cc0808c468083026c0208015008a010c83e8c068083004439a9075008227cc04f802d00822f9446a805c8137010404d8bc50022026c020802d01b6149c0458be4813f18e45ee409b8022036c293850e808b004431c8011008a01045eb80db0a4e09c4287801517ed025e78c8f17043638ba049c0152291022631e801080bb0174003804314f1011600882690089017602e80758c86004202ec011000e0174465826914e20404003804114ad0176008804101b6051403a856c801f1c9c0ac9171014e037400740418022022402040438c720042020c01101b60104127871b20ad010600880db0ac2010413281e68083004406d87350e360edc008873501b61c6c83a80930c5a157402e8561044618e42288097057a0b3431f827d00860e1c0208fe100ff425c11b40418022036c38d862d0126157402e856104461cd483a863908a2025c0218387239e01fc15e82cd06be18fc214827d0a4e08342729097217a03b404d91ad0082027c8bc827e813f086c8c2409b80de16e449b40438022036c38d85610aba017404991cf00fe1c9c62a804280ff00443d5882b18aa242c03f815319661ee204bd2630765010e00880db0aba09f439a80430a0613b4951833a8087004406d855d04fa1cd40cb8a7500864ca201fc077007d024e008873501b61c6c814863f0aba09f404984e509da01dc62a83b680ab015407c40938022036c38d80930ac2079a049c01101b615742b08735205209ba044c51501b5020e45a81f511a5020635682be8083004406d855d1c1a010475a821b1d6e18b490c404199be004406d855d00820afa03fc0110e6a06d4211406f92d224da033c06700de395410a8f8e80df084410d8e5680cf3e2c72982191f11018658e807f042d015613f821b0111011e17a8211137d00b63168010803f07f47bc401d8c7e0042009c0110e66156400985170db6035c7df91f90035004e00885590e66001c00986310506465400d8152802700442ac827d0e66001c009871d003a18b41a281aa803b0044399927901e1006e0088733225601f2009c0110e66156436a86d124f20eea008c0070022006c09980130c6a024a008c1270022007409e401b802205fa009c0550192004400e81728023006c00f802d0022001c04b4011808e001c009801b00ce06c4008800d02d2049c0b7813303fa26840a4821f0b72062401c401180ce06c4008801302ee04cc0a880830c5e026a016c0130e0200b40e980a0805b00b403084e50c5e004a033c6230025018600986230036003419e806100de15cc1218dac80c3015400382c1024e41dc1b98ca502e501560d88133000e0952016c6290027004c0308133005a18d4009402d800e06c402a88d5024d004e14580070026006c31d800d01aa05dc0b78127005a01540d885cb030241e40f8825f1ebe05cc04080af0916443427884f7013d00b6009863b0362001c33280b08027004c330802c8027006c009871f017900e606b81db00ce02b2009c01b00720294009857304021912009c0390036004c32240ad83b608da052c01b00ea4d2413a4039803600e405680e5014a0d4a072c03909c902b603a84e4807318d40d880550b9601840c3402d8cbe191200dc0e502de059400d907d02d1006e0168039005a02b440982f705fe40c40aa816300360652056c02d02ca05bc88581a7046602b2081d1d500f9040681280fb802a4d3a06ac1b10163070409340ad82de078c810402d82fe00b4056801d0161032600381ba815b3ea4099402d805a05ea054c1db0cc608bc0f486df05e500b60b2802d000e02a40c884f30a12190408840a99e0a00b60b28635005a06c2046c1db177100a604681e9033a00a204fc16708ba07a2045c20303c1006e31d81ac8023004400d802081133dec76d857b1eed019627284852546037c06182d304e608c2026c1bd03e5011e0038127003a074c092401d803a02b40038169044205fc00d810702a1007612f826d008e006c0d8817f02a205ec0a483090c9a265417086790cf608b400e837307460e9415881c703860ca40d383430005011e072804d0a0a18d4023404d8c6a097c0a4812502ca05ec18482fb05fe3c1416e82db0d861afc0f8803707b2174c0bf819900aa0b848a2860b055a0f041d7404782ca001c093825f02f6052417b8221020a) (ReplayFast.packedGroup 6 0x304a00cc0190046004400e802d233600ec7bc401980220074016919b0a0a00648128f7918b600ee1018c1280330044016919b003e05ac00e8c2f17fa080c00c8f788023007c0b58043005a00440228011005a466c021801f02d600bc812807900b9004600f816b003a00b42728007007a25b46a3919b027a008c02393030022089417784ed00060cb406184bb0076461c093805904ce26546074047803e05ac5eb804703fa2f12023c023005a466c7bc82031789008e0168be5005a302c00f816b003a1394003803d12da351c09e93030022089417784ed065a030c25d803b024e01641338f831f0e07f40e7401f804600b407480230266080c0238023026600b48cd801f005d011e01180430296040436a804701da172c2f583d9002a145c0954047804600b40744023804605b40c8801d035a0b1c01340359efa02647b64023805a466c037804700ee008c0538086804701dc06e801d00463f840ce86d1097213a4016919b00de011c043849d0069021e7b18f4b073e3bd2011c077005a466c03782f5137e008c01380ad047e302c13c800280ef007404380e700ee009c4b6408780de0d7c016919b05ea390404a406f85561a84011c023003a010c0168c5117de024c62d4023804600b4037801d005a316c0178c1303fa01e61018f7880470074016802315a2001c8898a7a8047052c08086d1005a466c021801d000e008c03c8087040607fc6018a5d12aa279c4fc80691729021e00e802d2336008c7bc8c1302222fba03ccab9155a080c0888f788047052c016919b004600742e38ebd00f22ae41018f790412235c0738073049e0b1c17a4079803a001c03c82032226297203cc14b02021b5428b802d23363bdc7bc8079028a05340538e4880f3007400391131196042c05289588047007407840218efe3344051401181ba004200cc11103fa2f5a008c01104ce007402180110032001c0598023004201dc08d825b034e0ba426d86728043037c01040278296171a010c1eb0136079412940118022006401389d5027a026c112816f065900460138043003a004401080af00361392010c0b300ee001c26d8223003a00440118079003a010c188802080f302cc05b85b1011e08dc0c5819a80ef02f47e74021811e007400880b3016a046405b8027005a109c0338517162e035c04384a503124af40c34011804601dc008802109c901de00380230032048a02cc599005d004600c8059027a01dc092804323f6009c09b842901a2019c062802301ba01e400e801107a103160a58ebc80ef016409e86d702960984020837102e201da020c14b0082171a02cc14b004600640038101017a0482008c02d008600840a58167004e10a400891fb0da205240348059017e064c09c85c70b2e01040db81bd2022021c06881ef1ec611740238d370255016601680430042136c013842900220314130805880ef01f40bc4059829200b4021814b02ce47ec00c812501a2019c03c824f02ca38dc1318f63008e0264095813302223e52010c027005a10a4021801123f625b427680b501ba00840b38077023203440334021829e07940f58180802312dc01684b9018202dc0618027003247ec01084e5029605940b38079022e019c06881b9002100868fd84b9096a12dc06080c3004e00642658d6900b20084093811d027a026c11292f6823b030401681430182030c8fd8d69003201640108127016e04740688067039a01e409980bd008e3d8a0c0c4ed25460c0a0bbc177002a0602055c4fb0a2d010602080aa80c3010403041ad8082092a032c04100c9034602080d083570104113401187aa00420d3c3d70021068e02082ea83430b94008419f808207e201ec03d002106761618010833301041034197867e00420cac041035505ae0b58010813b010404e4193808238420c8c0410a8d06260208374830f010457b4181808227220bfc041139905ee02089ba82ef01048fe417592e600420b9c041116505be0208ca282db01044de41699cd600420b3d159002105966c6801082c715a400841558ac600420a8c5670021053e38c801082971ccc00841498e2a004209ec6ff002104de37e8010826b1574008413380822c82095c0411639049e0208396824b01041c9411d80820b4a08cc0410721045e0208398820f010447641058e360042080c71d002103e60208a8c81e3010459e40ed80822cc2074c041166903960208b2c81b71c5c00840d58ac20042064c5590021027e04f8984817b0d6400840bb813e22a2057c0d725f50236331808c815b07f40174099821200541fe405b856e49ac00887130be6016a03fc01101d244142ae87df01662fca01dc0c1016e030c25c807e80730044293871b013238ac10d8ef4805f004431f8007015a0f640218c2b14e24674504802f15f6097c8a98c38805f00ec01c80ad0086042c1ec8041002224dc0178c01165a0c5c1158ac500020f32056c041187a2cb40568fa9141102b60088043185600e43168c331efe0244272403b80862f5c6158015002218b48a48c32807329c44cc8039013e25ac0888c0080732664538803b007101be44d9248807700443168c330c72004461e85611856452446a83d91412145c4ca84fb24be097461c4039808202944598039007630cc0089113051a2b14391861f079900ee2de802f805e24a40fe8936805f))) (q (ReplayFast.packedGroup 6 0xc03a8019001a00042da801101020094004819f0061004600085b5004a054c0408030801b008c00085b5024a145c36d86e301ae00ac106800d030e07f42cc8e691f36086c0718f9c801b038c0334001801a06240648027006a01d40178001030e003c0168017002205ec0bf81ab0412015c0198f0b1d9e0c547a2400d80ea049400680c9004e00d401d8036801b30040928039007a00bc00681350886022468481cc807b049400c8023007a145c36d86e301c600da01ec0190072049421e800f06be007494281cc807300e401dc44d000e0324092802f000204ec00782e2807303240928027006a01d401bc00100cd00d6064843d01560682019c2030412398a000c15f000100be2168000805709440004025829e0002011c1490001007e1238000803304140004017849a0002008c23d0001003e05e80008007026c000c01d002e00040cb801102a20554003802d0086003c0118003080e46dc2148019003e00547b6802503ee277a012c01102aa00b429380071e4e29040458a46803f0064021800317510066000801102aa003c29380490a1d000e00b8001005a00440a88019047e000c017832b110e05a400f8025005500be0088151000e01fa015c0170002065c016801102a2010c11f824f027a001c19587bf01e90096000814b01710066000800f0022052c0aa8019002a02e41ec8001008600b400881550d1e0424728919b025d00660118043005a001c00c8c5b18a228646868a828033008c000802d0022055400c809d244600b40158043004a28448a48a0e804b0004021802d002205547938c07188e0094076402b800200440aa8007016229f44db8a61004b0abc1018f4c80330004021801102a205540038019004a49ac7ba4019801e00040a580110a4e021444680230306198c000802d002205440ed808d015207bc3708a6b00310096021802d0065008e000814b005e008c2e480248047000401681750d1e003c021801102aa00ac011803386f20422017c0170002065c0088151041500ae00a8204804b05640344023802e065c0088155029636d47ba8069080d003e00b8001032e001c52b800f002e00040a58043005a065c0088155178a2f745f2820302ea1a3c1fe8db51efa01a444d804b1ee900860508988801f005c0008197008600b45ee89f311aa2f92001c0cf002d000601680230022003c0b1800301b6000400e8145243213945da896d1a8e04e4012812f005e0084015402f821a013c02f801100ca34143a790db211a00e40178eb71ef63d340d7838c805f005c184821b1ee63ad428f920a805739f410d8e7e804b00440b180db00020afc01840238022055c0074003803a00440078163250a0074008800f02c6000c1a584bb09d9007e0d18c808007007c124801f001e08d41228e3b002e000c1478e511c9e12cc00881630612388406981a50652466c079401f802e0074008800f02c60c2400f824f02b238bc7278e5101b608ec259800300a6077c14b821d21be38840d2834d019638142728021894200c200fc011001e007c0b08e50803f010c008800f02c6005c09e83090042056472782531c7612cc1148293003e0c8c1928e21018e391406981a5025a0e7c1a0823906fd007e00b8159027a0074008800f01aa058c0a28e0d0046391c04c8647004a10ac063923d04ee03041768665003d009600b8e47035e014425983091c9213941df851f090a04c43ba90951a763a9c2328e0523da392a011c1af00a212cc00b83091136101c724851f02624254753849f1c09008600780730022056c00b813d003a058c11f88871c620cac01581a309d9007e00b813d021e0664035400f80ea003a00cc017027a01ea007c01d002e003c00c85e7000e03f200cc04300ea311c00b8007180e080c01980fc802f0074008801902ae006409f802518e205040608a370022426406d91112122007c03a8ff312da44ac07080c9009a15f400b8054803f0064008807502b6438a00cc043003201d4010801f005e074400885270b79007e03a8011003e301c293892901aa03ec5e2401f806e006403a8023005a00442938203006a03544a088db12aa230c00e801f20f2022c0f8919b07b202440b98ef6806b01d40088527006a2b3c1358ab0806b006403a8023004200dc017803517ba25544f981470396262400e80110a4e41e404581f109ca0f640484035803201d40118203005a0044293801d200a0f642729219176a06b409c8f65006a036c0428176806f01d401080190022149c0038a79144a00dc46580d50c0500de017800703a2223c530402380ea008c01680110a4e311c4a280d517ca09ac6054023804200b400c8ad3181600bc0e8888e804304cc0088527004203b4083816301aa09ac095402181f200b400c8129002203a40728933221604ac09a80d70406008475b401f802204d42724019800e00440a880c9023e00b400881550032065400f800702a2016a00fc02d00224864008802d0032010c00e85bf02aa06540c680c902a2052c2da80071a02007c0118fd7007603343068097006e018c7248e0d0a3e301c00a8bc48077004406481550d1e026477e40238022054406480071a0205540a588cb00e201a43068097031e020a00fc01102a205548d680951ed90066008815102aa45c406480070225004603a801f02d600640568011003a) (q (ReplayFast.packedGroup 4 0x1400e8075008600445ec818517490046000801d00ea002c0be80050a1e2fba006c00b003a0032005c005003e005c00e80750012002c0008009008625ac5ee400b8002000c00780930256002c5eb8fa90b7a074403088b90e161392005c00100162554558400580ea0024002858b0126010c0078940801b003c4a640058002010c5ee88d50002010c5ee801f002e01d4007800b01de27ac002870b0d0d002e000802113e61c2c02591488013000403a800f0086232c53c8a570b1617fa002c0bb000301d400e800d0022004c272800101d60022000c005004a000439180e0800b009400c80010016003c00380110446010c00286e309fa03fc1c785f712b9001601280190002001c0078011005a010c011872303f60ed40024013800e003c00891cf044600b402180190046000439180d7015e07ec0028b0503b600a2008c00d0002009401f400d8032003c001835f003a010c0008025001a145c3718011148a0454133825b04c219cc0d480410b9e05c40df4011801a00ac00780070026088c0ae80070032145c06b86e309e2003c00e8025004e01f4081801b0b2e0b4405f806d2355003600c800d003a00040128ebd09d21274522400d800e003c00c802300021c8c05a80b3016e009c6a180d70a2e03dc06c8179033500264b691788003) (ReplayFast.packedGroup 2 0x3a8007008600b40028003000100160078003188e00144a2400180022f92002c58b01f5000e00080430006002400c802500ea007401580050eee002c0068acb155a172c00a911f1a1a2a7403489c0801b002c002801f002e007403a804300120034628895501f6000404f870b13dd0036000800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36977 : (runProg 6 (evenMask 217) (s36977,get4 s36977 0) p36977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),Z5290,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1756,Z1756⟩,⟨Z2629,Z6708,Z2629,Z2629⟩⟩,⟨⟨Z247,(R (R Z4646 u63 63) u127 127),Z247,Z247⟩,⟨(R u85 Z1105 85),(R (R Z5414 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1922 u69 69),Z5988,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2837,(R Z6997 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z472 74),Z4847,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u74 Z1317 74),(R (R Z5580 u63 63) u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2128 121),(R Z6256 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7458 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z5015,Z644,Z644⟩,⟨(R Z1579 u63 63),Z5705,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6496 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3443,(R Z7756 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4283,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z5323,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1792,(R (R Z5834 u63 63) u127 127),Z1792,Z1792⟩,⟨(R u116 Z2695 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4727 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5463 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u104 Z1966 104),Z6028,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z7211,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4871 u107 107),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1379,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1379,Z1379⟩,⟨(R Z2210 u171 171),(R Z6314 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7535,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z5047,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z5737 u63 63) u127 127),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2425 u63 63),(R Z6538 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4437,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1007 84),(R Z5364 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1849 104),Z5853,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6835,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4782,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),Z5490,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),Z6080,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z7258,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4893 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1427,Z5659,Z1427,Z1427⟩,⟨Z2255,(R Z6362 u28 28),Z2255,Z2255⟩,⟨Z3318,Z7605,Z3318,Z3318⟩⟩,⟨⟨Z759,Z5219,Z759,Z759⟩,⟨(R u1 Z1666 1),(R Z5758 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2486,Z6580,Z2486,Z2486⟩,Z3647⟩⟩,⟨⟨⟨Z152,Z4562,Z152,Z152⟩,⟨(R u85 Z1060 85),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1885,(R (R Z5870 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z387,Z4827,Z387,Z387⟩,⟨(R u57 Z1251 57),(R (R Z5520 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u104 Z2074 104),Z6198,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2962 121),Z7392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z587 74),Z4962,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z5678 u107 107),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2284,(R Z6412 u28 28),Z2284,Z2284⟩,⟨Z3376,Z7729,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),Z5264,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z5780,Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6638,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4106,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5297 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,(R Z5809 u107 107),Z1760,Z1760⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z6749 u80 80),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z270,(R (R Z4669 u63 63) u127 127),Z270,Z270⟩,⟨Z1118,(R (R Z5430 u63 63) u127 127),Z1118,Z1118⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5996,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2854,Z7012,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z478 74),Z4857,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1341,(R (R Z5586 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6272,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7465 u80 80),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5020 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1584,Z5710,Z1584,Z1584⟩,⟨Z2336,Z6504,Z2336,Z2336⟩,⟨Z3470,Z7769,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4309 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z948 84),Z5338,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1815 u107 107),Z5841,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6787 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4741,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R Z6044 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2912 104),Z7223,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z503,(R (R (R Z4875 u63 63) u107 107) u127 127),Z503,Z503⟩,⟨Z1386,Z5634,Z1386,Z1386⟩,⟨Z2243,(R Z6324 u80 80),Z2243,Z2243⟩,⟨(R u126 Z3200 126),Z7561,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z719 7),Z5054,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5742 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6548 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4478 u107 107),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5369,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1854 116),Z5857,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2731,(R Z6841 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),Z4797,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5495,Z1223,Z1223⟩,⟨(R u104 Z2057 104),Z6098,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2949 121),Z7268,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z553,(R (R Z4900 u63 63) u127 127),Z553,Z553⟩,⟨(R u84 Z1431 84),(R Z5663 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z6370,Z2259,Z2259⟩,⟨Z3323,Z7627,Z3323,Z3323⟩⟩,⟨⟨Z771,(R (R Z5234 u63 63) u127 127),Z771,Z771⟩,⟨(R u65 Z1694 65),Z5765,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6592,Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨Z163,Z4582,Z163,Z163⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5396 u63 63) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1899,Z5956,Z1899,Z1899⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4833,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1270 121),Z5532,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2079 104),Z6212,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,Z4973,Z609,Z609⟩,⟨(R u85 Z1484 85),Z5689,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2288,Z6420,Z2288,Z2288⟩,⟨Z3384,(R Z7738 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z847 65),Z5269,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5784,Z1734,Z1734⟩,⟨Z2570,Z6650,Z2570,Z2570⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4218 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R (R Z5306 u63 63) u127 127),Z908,Z908⟩,⟨Z1765,(R Z5814 u107 107),Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z6756,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z289,(R (R Z4690 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1137 7),Z5446,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1951 104),Z6004,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2873 u127 127),(R (R Z7192 u28 28) u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u74 Z482 74),Z4862,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1359,Z5606,Z1359,Z1359⟩,⟨(R u74 Z2166 74),(R Z6294 u80 80),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3103,(R Z7476 u80 80),Z3103,Z3103⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),Z5036,(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1600,(R (R Z5716 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2345 u110 110),Z6512,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3489,Z7779,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5350,Z969,Z969⟩,⟨Z1820,Z5845,Z1820,Z1820⟩,⟨(R u116 Z2703 116),Z6798,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4749,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R (R Z5472 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u7 Z1996 7),Z6058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2920 104),Z7245,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z518,Z4884,Z518,Z518⟩,⟨Z1391,(R (R Z5642 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2247,(R Z6336 u80 80),Z2247,Z2247⟩,⟨(R u126 Z3301 126),(R Z7590 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z725 7),Z5202,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,Z5748,Z1650,Z1650⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6560 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5375,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1858 116),(R (R Z5861 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R Z6847 u28 28),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z5500,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2064 104),(R Z6176 u80 80),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2954 121),Z7275,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4933,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u84 Z1435 84),Z5669,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2264,Z6386,Z2264,Z2264⟩,⟨Z3352,(R Z7694 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z777,Z5248,Z777,Z777⟩,⟨(R u65 Z1701 65),Z5770,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6604,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4594 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5402 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6224,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7440 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z628,Z4985,Z628,Z628⟩,⟨(R Z1496 u94 94),Z5694,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2292 u107 107),Z6428,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3390,(R Z7744 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z864,Z5275,Z864,Z864⟩,⟨Z1743,(R (R Z5788 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6662,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4251 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R (R Z5311 u63 63) u127 127),Z932,Z932⟩,⟨Z1787,(R (R Z5827 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R Z6769 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z293,(R (R Z4707 u63 63) u127 127),Z293,Z293⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6016,Z1957,Z1957⟩,⟨(R Z2877 u127 127),(R Z7198 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u74 Z486 74),Z4866,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5611,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2194,(R Z6306 u80 80),Z2194,Z2194⟩,⟨(R u116 Z3115 116),(R Z7524 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5041 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1604 u127 127),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6530,Z2402,Z2402⟩,⟨Z3501,Z7799,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4391,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z5356,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R Z5849 u63 63) u127 127),(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6814,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4774,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),(R Z5478 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6068,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2924 104),(R Z7253 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z531,Z4889,Z531,Z531⟩,⟨(R u84 Z1422 84),(R (R Z5649 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2251,Z6350,Z2251,Z2251⟩,⟨(R u126 Z3305 126),(R Z7596 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5210,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5754 u107 107),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6572,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1053 85),(R Z5383 u107 107),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5865 u63 63) u127 127),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u85 Z2761 85),Z6853,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4811,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1242 57),(R (R Z5507 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2070 104),Z6190,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2958 121),(R Z7354 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z580,Z4949,Z580,Z580⟩,⟨(R u84 Z1440 84),(R Z5673 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2280,Z6400,Z2280,Z2280⟩,⟨Z3359,Z7708,Z3359,Z3359⟩⟩,⟨⟨Z783,Z5256,Z783,Z783⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨Z189,(R Z4614 u107 107),Z189,Z189⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5407 u63 63) u127 127),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1914,Z5976,Z1914,Z1914⟩,⟨Z2828,Z6965,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4843,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5565 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),Z6242,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R (R Z7449 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z635,Z4994,Z635,Z635⟩,⟨Z1558,Z5698,Z1558,Z1558⟩,⟨Z2308,Z6440,Z2308,Z2308⟩,⟨Z3427,(R Z7750 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z885 u20 20),(R Z5282 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,(R Z5797 u107 107),Z1750,Z1750⟩,⟨(R u116 Z2602 116),Z6690,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5291 u63 63) u127 127),Z897,Z897⟩,⟨Z1757,(R Z5804 u107 107),Z1757,Z1757⟩,⟨Z2631,(R Z6716 u80 80),Z2631,Z2631⟩⟩,⟨⟨Z267,(R (R Z4647 u63 63) u127 127),Z267,Z267⟩,⟨(R u85 Z1108 85),(R (R Z5416 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1923 u69 69),(R Z5990 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2838,(R Z6998 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4848 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u74 Z1322 74),Z5582,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2131 u107 107),Z6260,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7461 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z646 u69 69),Z5017,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1580,(R (R Z5706 u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6498,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R Z7763 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),Z5325,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R (R Z5836 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6784 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4729 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5464 u107 107),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z1969,Z6036,Z1969,Z1969⟩,⟨(R u116 Z2909 116),(R Z7217 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4872 u107 107),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1381,Z5629,Z1381,Z1381⟩,⟨(R Z2212 u171 171),(R Z6316 u80 80),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7538,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5050 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5739,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2427 u63 63),(R Z6542 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4465 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),Z5366,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5854,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6836,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4783 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),Z5492,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z6086,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z7261,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4896,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1428 84),Z5660,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2256,(R Z6364 u28 28),Z2256,Z2256⟩,⟨Z3319,Z7608,Z3319,Z3319⟩⟩,⟨⟨Z761,Z5220,Z761,Z761⟩,⟨(R u1 Z1672 1),(R Z5759 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2488 104),Z6586,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3649⟩⟩,⟨⟨⟨Z156,Z4566,Z156,Z156⟩,⟨(R u85 Z1062 85),Z5390,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1893,(R (R Z5871 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z6865,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),Z5526,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2076 104),Z6200,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2963 121),(R Z7400 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z588 74),Z4964,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2285,Z6414,Z2285,Z2285⟩,⟨Z3378,(R Z7733 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z827 1),Z5266,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,Z5781,Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6640,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4119 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z904 84),Z5299,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1761,Z1761⟩,⟨(R (R Z2635 u52 52) u179 179),Z6753,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z271,(R (R Z4671 u63 63) u127 127),Z271,Z271⟩,⟨(R Z1128 u94 94),Z5431,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5998,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2863,Z7031,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4858 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1352,Z5596,Z1352,Z1352⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6280,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7470 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z651 u69 69),(R Z5025 u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1585,Z5713,Z1585,Z1585⟩,⟨Z2339,Z6506,Z2339,Z2339⟩,⟨Z3471,Z7772,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4310 u63 63) u127 127),Z35,Z35⟩,⟨(R u84 Z950 84),(R (R Z5339 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1816 u107 107),(R (R Z5842 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2700 116),(R Z6789 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4743,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5469,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2914 104),Z7240,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z512,Z4881,Z512,Z512⟩,⟨Z1388,Z5636,Z1388,Z1388⟩,⟨Z2244,(R Z6326 u80 80),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7578 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5056 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5743,Z1637,Z1637⟩,⟨(R Z2449 u107 107),(R Z6554 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4486,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5371,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1855 104),Z5858,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6842 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4798 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z5496,Z1224,Z1224⟩,⟨(R u104 Z2058 104),Z6100,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2951 121),Z7269,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z555,Z4901,Z555,Z555⟩,⟨Z1432,Z5665,Z1432,Z1432⟩,⟨Z2260,Z6374,Z2260,Z2260⟩,⟨Z3325,(R Z7689 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z774,Z5245,Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6598,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4586 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5397,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1900,Z5962,Z1900,Z1900⟩,⟨(R u126 Z2813 126),Z6909,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4836,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1271 121),Z5540,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2080 104),Z6218,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7415 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4975,Z620,Z620⟩,⟨Z1485,Z5691,Z1485,Z1485⟩,⟨(R Z2289 u107 107),Z6422,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3385,(R Z7740 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5270,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1735,(R (R Z5785 u63 63) u127 127),Z1735,Z1735⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6652,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4226,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5308,Z909,Z909⟩,⟨Z1771,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1771,Z1771⟩,⟨(R u116 Z2645 116),Z6757,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z290,(R (R Z4691 u63 63) u127 127),Z290,Z290⟩,⟨(R u7 Z1139 7),Z5448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1953 104),Z6006,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2874,(R Z7193 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u74 Z483 74),Z4863,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1360,(R (R Z5607 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u74 Z2171 74),(R Z6296 u80 80),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u116 Z3105 116),(R Z7483 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5037,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u127 127),(R Z5718 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2346 u110 110),Z6518,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3491,Z7791,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5351 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R (R Z5846 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u116 Z2704 116),Z6802,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4750 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R Z5474 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),Z6060,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R Z7248 u28 28),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨Z519,Z4885,Z519,Z519⟩,⟨Z1392,Z5645,Z1392,Z1392⟩,⟨Z2248,(R Z6338 u80 80),Z2248,Z2248⟩,⟨(R u126 Z3302 126),(R Z7591 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),Z5204,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5749 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6566 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4506,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1017 84),Z5378,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1860 116),(R (R Z5862 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u85 Z2749 85),Z6848,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨(R u7 Z342 7),Z4807,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R (R Z5502 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u104 Z2067 104),Z6178,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2955 121),Z7287,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z4936 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1437 84),Z5670,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2266,Z6390,Z2266,Z2266⟩,⟨Z3353,Z7697,Z3353,Z3353⟩⟩,⟨⟨Z779,(R Z5249 u107 107),Z779,Z779⟩,⟨(R u65 Z1703 65),Z5771,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4595 u107 107),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z1908,(R Z5970 u80 80),Z1908,Z1908⟩,⟨Z2821,(R Z6942 u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z427 65),(R Z4840 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5553 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6232,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,Z4986,Z629,Z629⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨(R Z2293 u107 107),Z6434,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3422,(R Z7745 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z881,(R (R Z5276 u63 63) u127 127),Z881,Z881⟩,⟨Z1744,(R Z5794 u107 107),Z1744,Z1744⟩,⟨(R u116 Z2589 116),Z6664,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4262,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z5312 u63 63) u127 127),Z935,Z935⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨Z2656,Z6772,Z2656,Z2656⟩⟩,⟨⟨(R Z294 u69 69),Z4714,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5459,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z1960,Z6018,Z1960,Z1960⟩,⟨Z2878,(R Z7199 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u74 Z487 74),(R (R Z4867 u63 63) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1372,Z5615,Z1372,Z1372⟩,⟨Z2196,(R Z6308 u80 80),Z2196,Z2196⟩,⟨(R u116 Z3117 116),(R Z7527 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5043,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1605 u127 127),Z5730,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2406,Z6532,Z2406,Z2406⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4419 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5359,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),Z5850,(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6829 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4775 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1212,(R Z5479 u107 107),Z1212,Z1212⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6070,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2939 57),(R Z7254 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z540,Z4890,Z540,Z540⟩,⟨Z1424,Z5650,Z1424,Z1424⟩,⟨Z2252,Z6352,Z2252,Z2252⟩,⟨(R u126 Z3306 126),Z7597,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z749 71),Z5214,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5755 u107 107),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6574,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1054 85),(R Z5386 u107 107),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u116 Z1864 116),(R (R Z5867 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u85 Z2764 85),Z6855,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4812 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R Z5508 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2071 104),Z6192,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2959 121),(R Z7355 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z581,Z4950,Z581,Z581⟩,⟨Z1443,(R Z5674 u107 107),Z1443,Z1443⟩,⟨Z2281,Z6406,Z2281,Z2281⟩,⟨Z3372,Z7714,Z3372,Z3372⟩⟩,⟨⟨Z784,(R (R Z5257 u63 63) u127 127),Z784,Z784⟩,⟨Z1718,Z5777,Z1718,Z1718⟩,⟨(R u121 Z2544 121),Z6628,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5409,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R Z1919 u69 69),Z5978,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2829,(R Z6992 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u74 Z467 74),Z4844,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5571 u63 63) u127 127),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z6244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z637,Z5000,Z637,Z637⟩,⟨Z1564,(R (R Z5701 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2310,Z6446,Z2310,Z2310⟩,⟨Z3428,(R Z7751 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z887 u20 20),(R Z5283 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1752,(R Z5798 u107 107),Z1752,Z1752⟩,⟨Z2611,Z6698,Z2611,Z2611⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5294,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,(R Z5805 u107 107),Z1758,Z1758⟩,⟨Z2632,(R Z6721 u28 28),Z2632,Z2632⟩⟩,⟨⟨Z268,Z4654,Z268,Z268⟩,⟨(R u85 Z1112 85),(R (R Z5417 u63 63) u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1924,(R Z5992 u28 28),Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z7005,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u74 Z476 74),Z4849,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u74 Z1328 74),(R (R Z5583 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2136,Z6264,Z2136,Z2136⟩,⟨Z3071,(R Z7462 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R Z647 u69 69),Z5018,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1581,(R (R Z5707 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2332,Z6500,Z2332,Z2332⟩,⟨Z3447,(R Z7765 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R (R Z5326 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1813 u107 107),(R (R Z5837 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2697 116),(R Z6785 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4730 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5466,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R Z1975 u110 110),Z6040,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7219,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4873 u107 107),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1384,(R (R Z5631 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2213 u171 171),(R Z6318 u80 80),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R u126 Z3195 126),Z7542,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z714 7),Z5052,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5740,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2429,(R Z6544 u28 28),Z2429,Z2429⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4466 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5367,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 Z1851 104),Z5855,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u116 Z2713 116),(R Z6839 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4787,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1221 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2022 71),Z6090,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R (R Z4897 u63 63) u127 127),Z546,Z546⟩,⟨(R u84 Z1429 84),Z5661,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2257,Z6366,Z2257,Z2257⟩,⟨Z3321,Z7614,Z3321,Z3321⟩⟩,⟨⟨Z764,(R (R Z5221 u63 63) u127 127),Z764,Z764⟩,⟨(R u65 Z1689 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2497 104),Z6588,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3651⟩⟩,⟨⟨⟨Z159,Z4570,Z159,Z159⟩,⟨(R u85 Z1064 85),Z5393,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1894,(R (R Z5872 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2807 126),Z6866,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4829 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5530,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2077 104),Z6206,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2964 121),(R Z7407 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4965 u63 63) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),Z5684,(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2286,Z6416,Z2286,Z2286⟩,⟨Z3380,(R Z7734 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5267 u63 63) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1729,(R (R Z5782 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2556,Z6642,Z2556,Z2556⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4206,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5301,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,(R Z5812 u107 107),Z1762,Z1762⟩,⟨(R u116 Z2640 116),(R Z6754 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z287,Z4686,Z287,Z287⟩,⟨Z1129,(R (R Z5442 u63 63) u127 127),Z1129,Z1129⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6000,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2864,(R Z7178 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z480 74),(R Z4859 u107 107),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1353,(R (R Z5597 u63 63) u127 127),Z1353,Z1353⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6284,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7471 u80 80),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z652,(R Z5027 u107 107),Z652,Z652⟩,⟨Z1590,Z5714,Z1590,Z1590⟩,⟨(R Z2342 u110 110),Z6508,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3472,Z7773,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4311 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5341,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1817 u107 107),Z5843,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6790 u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4745,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,Z5470,Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7241,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z514,(R (R Z4882 u63 63) u127 127),Z514,Z514⟩,⟨Z1389,(R (R Z5637 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2245,(R Z6328 u80 80),Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R Z7588 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z5195,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,Z5745,Z1639,Z1639⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6556 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z4490,Z88,Z88⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5372 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z5859 u63 63) u127 127),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z337 7),Z4800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z5497,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2059 104),Z6172,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2952 121),Z7272,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z564,(R (R Z4902 u63 63) u127 127),Z564,Z564⟩,⟨Z1433,Z5666,Z1433,Z1433⟩,⟨Z2261,Z6378,Z2261,Z2261⟩,⟨Z3326,(R Z7690 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z775,(R (R Z5246 u63 63) u127 127),Z775,Z775⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6600,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4590 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5399,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1902,Z5964,Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6913,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4837 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1274 121),Z5545,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2081 104),Z6220,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7420 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4978 u63 63) u127 127),Z621,Z621⟩,⟨(R u85 Z1487 85),(R (R Z5692 u63 63) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2290 u107 107),Z6424,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5273,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1739,Z5786,Z1739,Z1739⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6658,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4239,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5309 u63 63) u127 127),Z915,Z915⟩,⟨Z1773,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1773,Z1773⟩,⟨(R u116 Z2646 116),Z6760,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z291,Z4702,Z291,Z291⟩,⟨(R u7 Z1146 7),Z5450,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1954 104),Z6008,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2875 u127 127),(R Z7194 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u74 Z484 74),Z4864,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1361,(R Z5608 u107 107),Z1361,Z1361⟩,⟨(R u74 Z2177 74),(R Z6298 u80 80),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u116 Z3106 116),(R Z7491 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5038,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u127 127),(R Z5722 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2347,Z6522,Z2347,Z2347⟩,⟨Z3498,Z7793,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4362,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5353,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1827,Z5847,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4769,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),(R Z5475 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6062 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u116 Z2922 116),(R Z7249 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z522,Z4887,Z522,Z522⟩,⟨Z1393,(R (R Z5646 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2249,(R Z6340 u80 80),Z2249,Z2249⟩,⟨(R u126 Z3303 126),(R Z7593 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),Z5206,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u94 94),Z5750,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2454,(R Z6568 u28 28),Z2454,Z2454⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1050 85),Z5380,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5863,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u85 Z2752 85),Z6849,(R u85 Z2752 85),(R u85 Z2752 85)⟩⟩,⟨⟨(R u71 Z361 71),Z4809,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨(R u104 Z2068 104),Z6182,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2956 121),(R Z7304 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z575 74),Z4946,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u84 Z1438 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2267,Z6392,Z2267,Z2267⟩,⟨Z3355,Z7701,Z3355,Z3355⟩⟩,⟨⟨Z780,Z5251,Z780,Z780⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z6618,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4602 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,Z5404,Z1088,Z1088⟩,⟨Z1909,(R Z5972 u80 80),Z1909,Z1909⟩,⟨Z2825,(R Z6943 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5557 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z6236 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R (R Z7445 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨Z1554,Z5696,Z1554,Z1554⟩,⟨Z2294,Z6436,Z2294,Z2294⟩,⟨Z3424,(R Z7747 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z882,(R Z5277 u107 107),Z882,Z882⟩,⟨Z1746,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z6670,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),Z5315,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1789,(R (R Z5831 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2665,Z6775,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4718 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1163 71),Z5461,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1962 104),Z6020,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z7207,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4869 u107 107),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1373,(R (R Z5616 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2198,(R (R Z6310 u28 28) u80 80),Z2198,Z2198⟩,⟨Z3120,(R Z7528 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z705,Z5045,Z705,Z705⟩,⟨Z1606,Z5734,Z1606,Z1606⟩,⟨Z2408,(R Z6534 u28 28),Z2408,Z2408⟩,⟨Z3505,Z7827,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5361,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u104 Z1845 104),(R (R Z5851 u63 63) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2709 116),Z6831,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4777,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z6074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z7256 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4891,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1425 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨(R Z3315 u127 127),Z7601,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),Z5215,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5756 u107 107),Z1659,Z1659⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6576,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 Z1056 85),(R Z5387 u107 107),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1871,(R (R Z5868 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2766,Z6859,Z2766,Z2766⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4824,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1245 57),Z5509,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2072 104),(R Z6194 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2960 121),(R Z7358 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z582,(R (R Z4951 u63 63) u127 127),Z582,Z582⟩,⟨Z1447,(R Z5676 u107 107),Z1447,Z1447⟩,⟨Z2282,Z6408,Z2282,Z2282⟩,⟨Z3373,Z7715,Z3373,Z3373⟩⟩,⟨⟨Z811,(R Z5259 u107 107),Z811,Z811⟩,⟨Z1720,(R (R Z5778 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6630,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5411 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z1920 u69 69),Z5980,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2831,(R Z6993 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u74 Z469 74),Z4845,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5575,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z6250,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R (R Z7452 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,Z5008,Z638,Z638⟩,⟨(R Z1577 u63 63),Z5703,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2313,Z6448,Z2313,Z2313⟩,⟨Z3430,(R Z7753 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1753,(R Z5799 u107 107),Z1753,Z1753⟩,⟨Z2613,Z6700,Z2613,Z2613⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4098,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5296,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1759,Z1759⟩,⟨Z2633,Z6727,Z2633,Z2633⟩⟩,⟨⟨Z269,Z4666,Z269,Z269⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨Z2852,Z7006,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z477 74),Z4853,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R Z1336 u94 94),(R (R Z5585 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2138,Z6268,Z2138,Z2138⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7464 u80 80),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z649 u69 69),Z5019,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1582,(R Z5708 u107 107),Z1582,Z1582⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,⟨Z3469,(R Z7767 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5334,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,Z5839,Z1814,Z1814⟩,⟨(R u116 Z2698 116),(R Z6786 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4731 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5467,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z6042 u80 80),Z1977,Z1977⟩,⟨(R u116 Z2911 116),Z7220,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,(R Z4874 u107 107),Z493,Z493⟩,⟨Z1385,Z5632,Z1385,Z1385⟩,⟨Z2242,(R Z6322 u80 80),Z2242,Z2242⟩,⟨(R u126 Z3197 126),Z7548,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5741,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2431,(R Z6546 u28 28),Z2431,Z2431⟩,Z3548⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4467 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5368,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1852 116),(R (R Z5856 u63 63) u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z334,(R Z4790 u107 107),Z334,Z334⟩,⟨Z1222,Z5494,Z1222,Z1222⟩,⟨(R u71 Z2023 71),Z6092,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7265,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z551,Z4899,Z551,Z551⟩,⟨Z1430,(R (R Z5662 u63 63) u127 127),Z1430,Z1430⟩,⟨Z2258,Z6368,Z2258,Z2258⟩,⟨Z3322,Z7615,Z3322,Z3322⟩⟩,⟨⟨Z770,Z5233,Z770,Z770⟩,⟨(R u65 Z1692 65),Z5763,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6590,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4574,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 Z1067 85),Z5395,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1898,Z5954,Z1898,Z1898⟩,⟨(R u126 Z2809 126),Z6870,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4832,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R (R Z5531 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2078 104),Z6208,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7408 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4972,Z599,Z599⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R Z5686 u63 63) u127 127),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2287,Z6418,Z2287,Z2287⟩,⟨Z3382,(R Z7737 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z5268 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,Z5783,Z1732,Z1732⟩,⟨Z2560,Z6644,Z2560,Z2560⟩,(R (R Z3971 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R (R Z5302 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1764,Z1764⟩,⟨(R u116 Z2642 116),Z6755,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z288,(R (R Z4689 u63 63) u127 127),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5445 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6002,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2872 u127 127),(R Z7191 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u74 Z481 74),Z4861,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1358,Z5598,Z1358,Z1358⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6292,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3102 116),(R Z7473 u80 80),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z654,(R (R Z5035 u63 63) u127 127),Z654,Z654⟩,⟨Z1591,Z5715,Z1591,Z1591⟩,⟨(R Z2344 u110 110),Z6510,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3488,Z7778,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,Z5348,Z958,Z958⟩,⟨Z1818,Z5844,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6796 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4746,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z5471,Z1197,Z1197⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z2917 116),Z7244,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z515,Z4883,Z515,Z515⟩,⟨Z1390,Z5641,Z1390,Z1390⟩,⟨Z2246,(R Z6334 u80 80),Z2246,Z2246⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7589 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z5201,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,(R (R Z5746 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2451 u127 127),(R Z6558 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5373 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u104 Z1857 104),Z5860,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R Z6845 u28 28),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z339 7),Z4803,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2061 104),(R Z6174 u80 80),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2953 121),Z7274,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R Z4903 u63 63) u127 127),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u84 Z1434 84),Z5668,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2262,Z6380,Z2262,Z2262⟩,⟨Z3351,(R Z7693 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨(R u65 Z1700 65),Z5769,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),Z6602,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3725⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4591 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5401,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1903,Z5966,Z1903,Z1903⟩,⟨(R u126 Z2816 126),Z6926,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4838,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1276 121),Z5549,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2082 104),Z6222,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3018,(R Z7436 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4983,Z625,Z625⟩,⟨(R u85 Z1490 85),Z5693,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2291 u107 107),Z6426,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3388,(R Z7742 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5274,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1740,(R (R Z5787 u63 63) u127 127),Z1740,Z1740⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6660,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4246,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5310,Z917,Z917⟩,⟨Z1782,(R (R Z5822 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u116 Z2647 116),Z6761,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z292,(R (R Z4706 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1148 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨(R Z2876 u127 127),(R Z7195 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u74 Z485 74),Z4865,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5609,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2183 u110 110),(R Z6300 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3114 116),(R Z7523 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5040,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),(R Z5723 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2401,Z6524,Z2401,Z2401⟩,⟨Z3500,Z7795,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4367 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5354 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1833,Z5848,Z1833,Z1833⟩,⟨(R u116 Z2706 116),Z6810,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4772,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R Z5477 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6066,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7250 u28 28),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z525,(R (R Z4888 u63 63) u127 127),Z525,Z525⟩,⟨Z1421,Z5648,Z1421,Z1421⟩,⟨Z2250,(R Z6348 u80 80),Z2250,Z2250⟩,⟨(R u126 Z3304 126),(R Z7594 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5207 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5752 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4539,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1051 85),(R (R Z5381 u63 63) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 Z1862 104),Z5864,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u85 Z2755 85),Z6852,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u71 Z363 71),Z4810,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5505 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2069 104),Z6184,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z576 74),Z4948,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1439,(R Z5672 u107 107),Z1439,Z1439⟩,⟨Z2279,Z6398,Z2279,Z2279⟩,⟨Z3357,Z7705,Z3357,Z3357⟩⟩,⟨⟨Z782,Z5254,Z782,Z782⟩,⟨Z1706,(R (R Z5773 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6620,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4610 u107 107),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5406,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1911,Z5974,Z1911,Z1911⟩,⟨Z2826,(R Z6961 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4842,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6240,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R Z7446 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z632,(R (R Z4990 u63 63) u127 127),Z632,Z632⟩,⟨Z1555,(R (R Z5697 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨Z3425,(R Z7748 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z883,(R Z5281 u107 107),Z883,Z883⟩,⟨Z1749,(R Z5796 u107 107),Z1749,Z1749⟩,⟨(R u116 Z2599 116),Z6672,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4271,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z5320,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,Z5833,Z1791,Z1791⟩,⟨(R u116 Z2694 116),(R Z6782 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4719 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1165 71),Z5462,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1963 104),Z6026,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7208,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4870 u107 107),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1374,(R Z5623 u107 107),Z1374,Z1374⟩,⟨Z2207,(R (R Z6312 u28 28) u80 80),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7531,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5046 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5736,Z1614,Z1614⟩,⟨Z2423,(R Z6536 u28 28),Z2423,Z2423⟩,⟨Z3506,Z7850,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4434 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5362 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1847 116),(R (R Z5852 u63 63) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6832,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4778,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2018 71),Z6076,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z7257,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4892,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1426,(R (R Z5652 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2254,Z6360,Z2254,Z2254⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R Z754 u80 80),Z5218,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5757 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2485 104),Z6578,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z4559,Z141,Z141⟩,⟨(R u85 Z1058 85),(R Z5388 u107 107),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1879,Z5869,Z1879,Z1879⟩,⟨(R u126 Z2800 126),Z6860,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4825 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1248 57),Z5517,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2073 104),(R Z6196 u28 28),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z586 74),Z4958,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1459,(R Z5677 u107 107),Z1459,Z1459⟩,⟨Z2283,(R Z6410 u28 28),Z2283,Z2283⟩,⟨Z3375,Z7727,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z5263,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5779,Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6632,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4623,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1103 85),Z5413,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1921 u69 69),Z5986,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2832,(R Z6994 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u74 Z470 74),Z4846,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z5576 u63 63) u127 127),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6252,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z7457 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z641,Z5010,Z641,Z641⟩,⟨(R Z1578 u63 63),(R (R Z5704 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6494 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3441,(R Z7755 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u84 Z892 84),Z5285,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,(R Z5800 u107 107),Z1755,Z1755⟩,⟨Z2626,Z6706,Z2626,Z2626⟩,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36977 ok36977)
