import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 1044923081460072480) (lf 57349)) (node (lf 10773348927598900822020) (lf 126454038577176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342723) (lf 123159530176596) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772442787) (lf 1044919782924828680) (lf 15772442787) (lf 15772442787))) (node (node (lf 1400971) (lf 819749699241558060) (lf 127555697705030) (lf 1400971)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 16643981412) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503516619794991923246) (lf 1071984262045827080) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570224147) (lf 112159246549068) (lf 5570224147) (lf 5570224147)) (node (lf 101716973740197) (lf 9150593965840568942644) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 1103509462390210586) (lf 6107586627) (lf 6107586627)) (node (lf 140753864720572) (lf 101165002047508) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1279039888305635340) (lf 136348502573176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548461) (lf 136352327729216) (lf 1548461) (lf 1548461)) (node (lf 122610379350219) (lf 1103509464806129726) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 122052099489814) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335429) (lf 3424627) (lf 936838887815823396) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1116991671687872540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 9150566962934502342742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 90164651393032) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139271) (lf 918833285130780683) (lf 1071961172301365310) (lf 139271)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 134701583253512) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 1117009264881107028) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 9150503894947532996662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 1103486373316771876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 101165002440724) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 810731502521712664) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 8265123239698251857992) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 1103509466953613406) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 7231871359099246788634) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 882796791127900198) (lf 4630585349)) (node (lf 15637815461) (lf 1053954470104891420) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 14362329174) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 909823886718533640) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 100064618643510) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 128654404042796) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1103478675124649996) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 720652910891106316) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279781031942) (lf 119855828156506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614297269) (lf 1035927978309894198) (lf 136901614297269) (lf 136901614297269)) (node (lf 135254830145746) (lf 1103503965637296166) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293455) (lf 738678302235164694) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954585) (lf 7896107267041817853976) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 116561923440716) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099679) (lf 693635708220506120) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342661) (lf 999883785980395546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 83569594793995) (lf 999895880608301104) (lf 319495)) (node (lf 15772000427) (lf 15033171996) (lf 15772000427) (lf 15772000427)) (node (lf 58829979623499) (lf 15033204832) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 107756837699592) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288473609) (lf 105562176995392) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 7896125296833490157620) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 1103489670777962516) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161192) (lf 855785093665898508) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12349284500) (lf 9060728932) (lf 12349284500) (lf 12349284500)) (node (lf 16711622809) (lf 116561118134336) (lf 16711622809) (lf 16711622809)) (node (lf 8120868889) (lf 1103496269726875696) (lf 8120868889) (lf 8120868889)) (node (lf 3391773) (lf 792726996127137814) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 8043744270026546003992) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 112158642569292) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 107756703105032) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277145) (lf 855785095008075808) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 828753601907441700) (lf 548869)) (node (lf 12148121765) (lf 918828887084204060) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 14227898452) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 101165807435784) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 918828891312324652) (lf 1044946176573243466) (lf 42334217805837)) (node (lf 103915460010125) (lf 7896107278036934131756) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448843) (lf 136354877866086) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994799) (lf 6051198665889813790732) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 128654940913716) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 134702523744288) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 693635711173345300) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846491) (lf 1008889885857382424) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 7896161336625625464904) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1103512763743715396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178801) (lf 1071984262045827094) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597575) (lf 3408249) (lf 828755801064947750) (lf 1597575)) (node (lf 12282355879) (lf 963875879145439260) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 792724797103849480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 98962757812235) (lf 1044942872669372484) (lf 253963)) (node (lf 7449600047) (lf 963864886713696300) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 134703328296968) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023635) (lf 792710503452557324) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 1008923973335646294) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 963870382527004726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 1103496268921569316) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227913) (lf 936830091722801172) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 819738701776470040) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 9150593976835685220424) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 76967290437640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162431) (lf 828755800259641370) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 83571943637016) (lf 792726997603581994) (lf 4630683653)) (node (lf 1044936280432230564) (lf 116554944118812) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047094345) (lf 123159932829786) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 12348604424) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 7896026217641687826484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 134699570216972) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 7010501415318493364236) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 15033491552) (lf 1677910037) (lf 1677910037)) (node (lf 12416639129) (lf 7822320312737077985344) (lf 12416639129) (lf 12416639129)) (node (lf 5839167513) (lf 1103489672254357546) (lf 5839167513) (lf 5839167513)) (node (lf 3227925) (lf 855771894291628054) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454617) (lf 9150485864056349065240) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 117661435084876) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708908190) (lf 882786895388639240) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260743) (lf 8781650062872800903194) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 1116976279532273688) (lf 104465953243198) (lf 9739988966106397196292)) (node (lf 1417261) (lf 819228) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 126458870415456) (lf 113813212455107) (lf 113813212455107)) (node (lf 876645) (lf 1044942872669356040) (lf 876645) (lf 876645))) (node (node (lf 5436219409) (lf 1008916276754251848) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8043735278220454035508) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 1103509461987557396) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 999900281742016524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404098780955983101962) (lf 15435874315) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12684976283) (lf 117660629778496) (lf 12684976283) (lf 12684976283)) (node (lf 8120770585) (lf 134702926594110) (lf 8120770585) (lf 8120770585)) (node (lf 3211553) (lf 104465953177622) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 117657945423896) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1053954471447314508) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 122052099096584) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440987) (lf 936849888300892192) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 8560054952304818077732) (lf 548875)) (node (lf 810742502000967812) (lf 1035922479140667420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7822338331541218279556) (lf 128657088397396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 909815090625380360) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 94567328940076) (lf 1071971072872398928) (lf 95117487743109)) (node (lf 846771849111306380) (lf 8043699245025388494892) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448781) (lf 15704506474) (lf 5436448781) (lf 5436448781)) (node (lf 131407344681134) (lf 828743704692031500) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 29139004465171) (lf 112158642372619) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 900819987743703094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 1103492970118201376) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 7010483405318030360596) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2080595991) (lf 7379472332187444281368) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 9150539933640156676168) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999920078253867162) (lf 134705744511046) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326257) (lf 828750302701420570) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3539321) (lf 882806693175001126) (lf 1335443)) (node (lf 8486322024707295297670) (lf 105561572507676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 117656200708182) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999206) (lf 909818389160312840) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647199) (lf 12080021515) (lf 999913472794427462) (lf 647199)) (node (lf 16040468655) (lf 8634085127377715462188) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 134705073340424) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 6125012663782550487052) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 1117010364392734806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 9150566945342316298294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 1103475378334548006) (lf 5839052823) (lf 5839052823)) (node (lf 3178765) (lf 747682203089190934) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777241) (lf 7822284261949826400280) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 1117002666804543560) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451359) (lf 765688905285599240) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 7453277323980437848090) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 864774700399067160) (lf 936842186350706730) (lf 13221601413)) (node (lf 127555698294948) (lf 1008923970718318620) (lf 127555698294948) (lf 127555698294948)) (node (lf 128107132035269) (lf 119855223963738) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 127555697704968) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695919) (lf 918839882200645643) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 864790091213045812) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1103512759985618956) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 1117015862219309152) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 9150485886046581620800) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120885321) (lf 1103503965905731626) (lf 8120885321) (lf 8120885321)) (node (lf 3277079) (lf 1071944679626637334) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 119860458373196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6510338129) (lf 1044916484389896200) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 8191093047033168429088) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143287027277830) (lf 116557292929052) (lf 1071961177267748926) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1117021358502264860) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 9150639026026098540640) (lf 129206375243971) (lf 129206375243971)) (node (lf 827437) (lf 122052099489800) (lf 827437) (lf 827437))) (node (node (lf 11879587985) (lf 13422362635) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 9150539922645040398388) (lf 1466531) (lf 1466531)) (node (lf 1008921229322158224) (lf 16443179030) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 8560145011103226118156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698143899) (lf 15704612970) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 123158187999296) (lf 12013887643) (lf 12013887643)) (node (lf 12691900407449786056728) (lf 134704134553680) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3195173) (lf 122058139484182) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 981868288362102808) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214430625952) (lf 747682203089190920) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3318163) (lf 855771894828744736) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 999900283352629284) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 963869282075574300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 954875284611965060) (lf 1117009264277127252) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 61029808365607) (lf 1071944679626637320) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918813498284261508) (lf 94567060717612) (lf 882809985267433534) (lf 918813498284261508)) (node (lf 3288719399) (lf 918828890439909420) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 16441851912) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 7453151215494289850380) (lf 811059) (lf 811059))) (node (node (lf 46732801187861) (lf 116554944118795) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 900819989488533558) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 1103473179177041956) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 8264916047727113371672) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372719) (lf 8634040106774604464200) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305051) (lf 1103509465611436106) (lf 15101305051) (lf 15101305051)) (node (lf 3473717) (lf 738675005982015514) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3359103) (lf 999900283486847014) (lf 1089541)) (node (lf 12416589991) (lf 963882476215304220) (lf 12416589991) (lf 12416589991)) (node (lf 7047028807) (lf 128657222615126) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 93463186325512) (lf 1908841) (lf 1908841))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 1116987273641754668) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1103469879031496716) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 7453178237092054122508) (lf 2007221) (lf 2007221))) (node (node (lf 47832446984211) (lf 119856096378970) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161190) (lf 1053942375477182518) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14899929298) (lf 1103489671985922086) (lf 14899929298) (lf 14899929298)) (node (lf 3162383) (lf 84667093172246) (lf 3162383) (lf 3162383))) (node (node (lf 87045020344130017658339344) (lf 105563317338136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744825) (lf 136352864600136) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195679) (lf 76970511663112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522881) (lf 999900282681540634) (lf 3522881) (lf 3522881)))) (node (node (node (lf 882795696851353733) (lf 954846692946640920) (lf 1044936280431722544) (lf 882795696851353733)) (node (lf 11745468587) (lf 119853479051292) (lf 11745468587) (lf 11745468587)) (node (lf 15570903236) (lf 136354072559706) (lf 15570903236) (lf 15570903236)) (node (lf 61030076604459) (lf 909831583300042760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 105559827677195) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 7822320306140008218676) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632368042000) (lf 1103473178103300116) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 8560054939110678544396) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 1106020) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614280857) (lf 9150503900445091135552) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120967253) (lf 1103486374122078256) (lf 8120967253) (lf 8120967253)) (node (lf 3195163) (lf 101166210138134) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 8634031073187070640152) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 91262015422472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342673) (lf 765699902281170976) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 229387) (lf 1044942878038360132) (lf 352267)) (node (lf 3020201997) (lf 7896017206044386557996) (lf 3020201997) (lf 3020201997)) (node (lf 129207314768067) (lf 15435874404) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 1044946171204288520) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 109959619084299) (lf 1204243) (lf 1204243)) (node (lf 169328347856932) (lf 119858847760436) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107603027) (lf 134705073340438) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 999876089399001100) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236557) (lf 16644104312) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366039781530) (lf 1116998268758032448) (lf 103366039781530) (lf 103366039781530)) (node (lf 1558297154224275482) (lf 1103489673596534846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 1044939574134423574) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338053) (lf 123155503644696) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 9150548947436481200212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 882790193923571720) (lf 15772475619) (lf 15772475619)) (node (lf 3514795) (lf 8560172043696106668064) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3424615) (lf 8560199065293870940192) (lf 90117)) (node (lf 11611185315) (lf 128653061865496) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853827) (lf 9150593983432754987092) (lf 117111478853827) (lf 117111478853827)) (node (lf 1053968771877191842) (lf 1071941381091704840) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1663115) (lf 819749693805658123) (lf 130854232637510) (lf 1663115)) (node (lf 103915460059277) (lf 8265006130714777223212) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058124478159274122) (lf 1032292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538449985582) (lf 666609712141336588) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10403094675) (lf 112156897542155) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 12080414772) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1103472079396962336) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 81368558256148) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1279038238836817932) (lf 900803493189877784) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559221) (lf 12885934144) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350171) (lf 1103512763341062206) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 127550328717334) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597573) (lf 3506547) (lf 999889283538534436) (lf 1597573)) (node (lf 11745419427) (lf 954863182198259740) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 1008923970986836054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777123) (lf 909817289648668680) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 954862086109429812) (lf 8560199081786545356862) (lf 253969)) (node (lf 7449468971) (lf 954857687458938924) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769924) (lf 134701985955848) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007251) (lf 720652908340887564) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190661) (lf 116557293273172) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503480342) (lf 954863183272247350) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269653364884) (lf 1103489671851704356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 936849887495585812) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 98966247473176) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 119860189937736) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1103512765488545886) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 7674593216869081333786) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 936839987327451174) (lf 1409392645)) (node (lf 15637880997) (lf 13690830876) (lf 15637880997) (lf 15637880997)) (node (lf 7047028805) (lf 1117010363788755030) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760200) (lf 936845484885409800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433739) (lf 100062269456395) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 136350985551916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448523) (lf 134702523580428) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7674566187574735667212) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 119855223881739) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 128655075131446) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 1103509463195516966) (lf 6510272597) (lf 6510272597)) (node (lf 3326223) (lf 765699900402040854) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 8265042148516679974936) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 9150539935839179931724) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708973774) (lf 720657306387382280) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162439) (lf 1044919782925189146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 1035911486239457304) (lf 1044931877553094704) (lf 581639)) (node (lf 15772016811) (lf 1117015860944044060) (lf 15772016811) (lf 15772016811)) (node (lf 99739700883462732043010058) (lf 1117015860944076896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 909834881834975240) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5435957257) (lf 105561572507659) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 8043699249423435006004) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 134700107087892) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 882806691430170636) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12349341849) (lf 8456536075) (lf 12349341849) (lf 12349341849)) (node (lf 9150449853405433594008) (lf 9150539929242110165056) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120967241) (lf 1103503966308384816) (lf 8120967241) (lf 8120967241)) (node (lf 3440925) (lf 909820588183601174) (lf 3440925) (lf 3440925))) (node (node (lf 11476967587) (lf 8265105198911463276568) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 126457528238156) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 4697800712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342681) (lf 882806692772347936) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286727) (lf 3228009) (lf 747687702794911780) (lf 286727)) (node (lf 11611185285) (lf 954857684640038940) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 1117009263874310228) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 855771894291628040) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 954857688062918700) (lf 1071967774337515594) (lf 80999653353768227677749252)) (node (lf 846773498580123812) (lf 109962706092076) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921869) (lf 15436071014) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877774) (lf 6124985642184786214924) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161240211) (lf 13690830859) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 1103486373048336416) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 7453178241490100633620) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214846487) (lf 83569594826776) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8265096218100487585864) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 134703730999366) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 6051252716781923729434) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3424633) (lf 828759099599880230) (lf 1204363)) (node (lf 15503581351) (lf 105559827677212) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 1008923972731666518) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 101166210138120) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 1035926879402246196) (lf 8191291225207982391364) (lf 385035)) (node (lf 11879702699) (lf 981879283478380588) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989720716) (lf 16442245128) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023603) (lf 101164465176588) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 117656804687958) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 8634040096878999814198) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1103503965503078436) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 999880487445512212) (lf 3260681) (lf 3260681))) (node (node (lf 35736342749213) (lf 8633895965198249279512) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 1008916276150272072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 693631310173929480) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 7453250302382673575962) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 774702707851493400) (lf 8560081977201117233194) (lf 4630814725)) (node (lf 127555161342116) (lf 1053958868151468060) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436416009) (lf 9150593986731289870426) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 111063023042568) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 100064618856502) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430800) (lf 819754094939258932) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714443) (lf 1103492968776024076) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 7453223273088327909388) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 15033171979) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622839) (lf 7896107289032050409536) (lf 16711622839) (lf 16711622839)) (node (lf 6510272585) (lf 134701583482922) (lf 6510272585) (lf 6510272585)) (node (lf 3162391) (lf 87965628104726) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454609) (lf 900803496814116888) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 9150548943038434689100) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 81368558239752) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293511) (lf 7231862355198526914592) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 83571944439832) (lf 909831590682116158) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 136347495727132) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 9150621011627589025888) (lf 120410416455883) (lf 120410416455883)) (node (lf 876621) (lf 1071964470836232200) (lf 876621) (lf 876621))) (node (node (lf 10805715085) (lf 1035937874518523976) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 8265096207105371308084) (lf 1499315) (lf 1499315)) (node (lf 8265082710607389065360) (lf 134700912082966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284712) (lf 1044936278015803404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259563) (lf 119859653066816) (lf 12819259563) (lf 12819259563)) (node (lf 12691900407449786155080) (lf 134703329247300) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3244321) (lf 107764488110102) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 9150548914451132366872) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064244931) (lf 136353133035596) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1013431976714698912) (lf 127550328324104) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490139) (lf 999900283084193824) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 792723699068698660) (lf 286739)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 1053958869493825620) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616135) (lf 936836688792256520) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 11543830572) (lf 1044957171689521246) (lf 112711552868493)) (node (lf 846773498580074636) (lf 8265060173910305767468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 16644030584) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004497941) (lf 963886877550231636) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 8633977046484216512566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 1103496268653133856) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 720657308937617428) (lf 3162371) (lf 3162371))) (node (node (lf 4228112411) (lf 7527046284777389129752) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 954873080621727816) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253801626) (lf 134706147213382) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375413) (lf 720660607472500762) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3187075) (lf 101166210400294) (lf 1597587)) (node (lf 11879637157) (lf 1053952271081603100) (lf 11879637157) (lf 11879637157)) (node (lf 5436416071) (lf 126458199326806) (lf 5436416071) (lf 5436416071)) (node (lf 1108013067185963174) (lf 936839987327189000) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 647215) (lf 1116991672695062580) (lf 1044949469739221062) (lf 647215)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 134705744510984) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 6272586616372495335436) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087049461892) (lf 117656804900950) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107989974287311026) (lf 1008906378800791606) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232641470487) (lf 1103478676869480486) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195149) (lf 765696601867108374) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732817) (lf 7896071238244798824472) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 126457259802696) (lf 106115691421857) (lf 106115691421857)) (node (lf 105784551419033653416149022) (lf 792710503452475400) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375425) (lf 855785094605422618) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 900803497418096664) (lf 909828291610361904) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 117654455762972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127557309112516) (lf 126458467762266) (lf 127557309112516) (lf 127557309112516)) (node (lf 1925227) (lf 130854232637448) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 954868683179196480) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 105565196386356) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 134700106694676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 747674508655378444) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 123154363039840) (lf 2214797333) (lf 2214797333)) (node (lf 136902151184565) (lf 918839883811356736) (lf 136902151184565) (lf 136902151184565)) (node (lf 5839069209) (lf 1103509463463952426) (lf 5839069209) (lf 5839069209)) (node (lf 3293463) (lf 765702099425329174) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079184) (lf 7896161310237346398232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595480224) (lf 1008918473428697164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510338081) (lf 84664140349448) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 828753601639006240) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 117656804573212) (lf 107764488126532) (lf 1138699)) (node (lf 26941055082509) (lf 16643981340) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 136354475212896) (lf 129207314784459) (lf 129207314784459)) (node (lf 630829) (lf 127550328717320) (lf 630829) (lf 630829))) (node (node (lf 14027071633) (lf 13422911560) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 963869283015376948) (lf 1466515) (lf 1466515)) (node (lf 1008921229187940496) (lf 134702925594646) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410180968632) (lf 882782497476739084) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111123) (lf 1117021359509012586) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563498) (lf 9150593972437638709312) (lf 104466222563498) (lf 104466222563498)) (node (lf 1794139) (lf 134705074077790) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 127555697704982) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 963886875201421396) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 765696601867108360) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 882793492593016864) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1044936279626416164) (lf 1106053)) (node (lf 10847144907794593103878) (lf 98962757812252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 981902373222563926) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 765702099425329160) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 819754097288069172) (lf 936853181466984510) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 7896161321232462676012) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 134700912082952) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 14227767303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 918834386253217846) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531270608053633044) (lf 1103475378200330276) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 7453250299084138692628) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 774702705502683160) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372703) (lf 117661166649416) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 1103503968455868496) (lf 14832853205) (lf 14832853205)) (node (lf 3506485) (lf 7453223280784909303834) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1044936279760633894) (lf 872488965)) (node (lf 15637815463) (lf 981896874993221660) (lf 15637815463) (lf 15637815463)) (node (lf 4899528713) (lf 9150639020528540401750) (lf 4899528713) (lf 4899528713)) (node (lf 66527500755045) (lf 855780690384781320) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 918834388602028086) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 94566456524844) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1103472078054785036) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674539165976971395084) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 14630469643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 12214632502) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830145746) (lf 134701315047462) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211535) (lf 909811792090447894) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 9150449835259330035736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 13422805064) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162959) (lf 909804095508938760) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 8191210137324945391642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 963853892201398296) (lf 855780690921766960) (lf 1105927)) (node (lf 129204361732267) (lf 14630469660) (lf 129204361732267) (lf 129204361732267)) (node (lf 15570960585) (lf 14630764634) (lf 15570960585) (lf 15570960585)) (node (lf 131407411962027) (lf 936853181466918920) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 12886007872) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 8265042163909842763828) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 1103478675661520916) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 792710504929165324) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165808427156) (lf 819211) (lf 101165808427156) (lf 101165808427156)) (node (lf 12953526425) (lf 7896161332227578953792) (lf 12953526425) (lf 12953526425)) (node (lf 6510256153) (lf 1103489672657010736) (lf 6510256153) (lf 6510256153)) (node (lf 3244315) (lf 91264163037206) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 116558433779736) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 1008918475173527628) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 96760244649992) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391829) (lf 8191120068630932701216) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 136348502523932) (lf 111063023042630) (lf 614411)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 15704342628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324271) (lf 999913472794427400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 954875276826345483) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856916) (lf 9150566944242804670516) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933443) (lf 134705744510998) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 1044912086343794700) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 16643981323) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551409306) (lf 105561572802624) (lf 104465551409306) (lf 104465551409306)) (node (lf 1558297154224209946) (lf 134702925660222) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 107756837699606) (lf 3227943) (lf 3227943))) (node (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 963886876946251860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 84667093172232) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 909815090625691680) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 8560226086891635212320) (lf 155653)) (node (lf 12148056227) (lf 136349643374616) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 1008922873220038740) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258211) (lf 738678302235164680) (lf 7047258211) (lf 7047258211))) (node (node (lf 1155085) (lf 864785695515344940) (lf 936859785516154954) (lf 1155085)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 136347898544228) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 5682263784414951669772) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 112159514984524) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1116991671688265780) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 1103473178908606496) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 909808493555531796) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1279039888305586188) (lf 954846689523630104) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 134703328313412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 130849266253846) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1044925280483328036) (lf 1204359)) (node (lf 12282290339) (lf 12214255644) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 8486511197877514797142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 999889283538255880) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385041) (lf 963869285364187188) (lf 936856480001867844) (lf 385041)) (node (lf 4228243495) (lf 117659287601196) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 16443179016) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 738667307118805004) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235077) (lf 116556688949259) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 8634031089679745056822) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 134701180829732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178761) (lf 1044936278552674324) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 7896026202248525037592) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 981894678385999944) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1103512766159634536) (lf 1826911) (lf 1826911)) (node (lf 3473719) (lf 8191102050933888303130) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 105562176487435) (lf 999890383050162214) (lf 2483134469)) (node (lf 15637881009) (lf 1117004865827602460) (lf 15637881009) (lf 15637881009)) (node (lf 4899512329) (lf 1008926170010091610) (lf 4899512329) (lf 4899512329)) (node (lf 1621361843598311496) (lf 104465953177608) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 11543756844) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 1103486371706159116) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 8191075021639542636556) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 123152013983755) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 136351656640566) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167561) (lf 1103512761730449446) (lf 5839167561) (lf 5839167561)) (node (lf 3178773) (lf 792721498568917014) (lf 3178773) (lf 3178773))) (node (node (lf 106113677861009) (lf 8633977029991542095896) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 954875279644983372) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265145767599913156766) (lf 738671705165299720) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211591) (lf 1071941381092065306) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 10200743943) (lf 8560199074089963962416) (lf 1368199)) (node (lf 15771984035) (lf 126450683117596) (lf 15771984035) (lf 15771984035)) (node (lf 99740291179273090748661770) (lf 123153758847072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 936856480001851400) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 1482931) (lf 112162266251316) (lf 1482931) (lf 1482931)) (node (lf 123709085556881) (lf 1103492969312894996) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956299961) (lf 909828289194442764) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 101165808427156) (lf 9329164388) (lf 101165808427156) (lf 101165808427156)) (node (lf 12819341483) (lf 963875880085143616) (lf 12819341483) (lf 12819341483)) (node (lf 6510157849) (lf 1103509463866605616) (lf 6510157849) (lf 6510157849)) (node (lf 3490077) (lf 96761721258006) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 963853889852588056) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 128656551526476) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 111055640641544) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359067) (lf 101165807747104) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 765702101304426532) (lf 155659)) (node (lf 12148056197) (lf 963864884028997660) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 116556689080404) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 882793492458504200) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 981879282806915083) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9150485875051465343020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 1117019159881777254) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 6272559594774731063308) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 945853788618653843) (lf 1117004866834595916) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424759972) (lf 12080627764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1103489671583268896) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 7674539170375017906196) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228128799) (lf 10200776728) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893667069982) (lf 8634031099575349706824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 134704133701702) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3449251) (lf 792724798580326438) (lf 1335435)) (node (lf 15503646887) (lf 12885426204) (lf 15503646887) (lf 15503646887)) (node (lf 4899528773) (lf 14362116182) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996386) (lf 882796790993436680) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 385031) (lf 12080021511) (lf 8560226106682844512324) (lf 385031)) (node (lf 11879702695) (lf 119858310889516) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 134703730999304) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 76970511745036) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 1035945571099918422) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 117659958689846) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376054855) (lf 1103509463061299236) (lf 6376054855) (lf 6376054855)) (node (lf 3293449) (lf 1044916484390305812) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293663) (lf 100065759117336) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 1035937872303915080) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451415) (lf 720652908340805640) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 828759098794573850) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 810731504870522904) (lf 909828291207708714) (lf 10000375941)) (node (lf 127555698213028) (lf 14227767324) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729796874249) (lf 14630551642) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 114361557975048) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433759) (lf 900825487650652224) (lf 1433759) (lf 1433759)) (node (lf 1369129474381414416) (lf 100067638165556) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040845519) (lf 1103503963892465676) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 8560027917512914272268) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797335) (lf 15033524320) (lf 2214797335) (lf 2214797335)) (node (lf 136901614297241) (lf 8633977051981774651456) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120967255) (lf 1103492970789290026) (lf 8120967255) (lf 8120967255)) (node (lf 3211543) (lf 999887084514967574) (lf 3211543) (lf 3211543))) (node (node (lf 864779649745617040) (lf 918817893578801176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7121298999747529801888) (lf 963882478899740748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1004422578034032798) (lf 936830091722391560) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342663) (lf 738678304516898848) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 83571339624459) (lf 999903583229689918) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 15435874332) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 1035951068054077536) (lf 129206509478091) (lf 129206509478091)) (node (lf 876589) (lf 111055641034760) (lf 876589) (lf 876589))) (node (node (lf 11879456909) (lf 13422362631) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 954862083760619572) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 134701314785302) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360888) (lf 1071957875780075532) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033136959498) (lf 15704580202) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259547) (lf 9150566950839874437184) (lf 12819259547) (lf 12819259547)) (node (lf 12691792315561036808216) (lf 16443179078) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3277089) (lf 12348604438) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 963853891597418520) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 13691240524) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 130849265860616) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3539291) (lf 1044936279357980704) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8560081973902582349860) (lf 548883)) (node (lf 56628540137507) (lf 1116987273641295900) (lf 56628540137507) (lf 56628540137507)) (node (lf 954873085387358340) (lf 136353669906516) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616103) (lf 999887084514967560) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552835717) (lf 11543085067) (lf 1071978769453793374) (lf 112711552835717)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 134699569741832) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 7231790286609372577804) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190542357) (lf 1008922873824018516) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1103503965234642976) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 7822194189957278826520) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 8043744296414825070664) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 1103496271471706186) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391797) (lf 7453205266386399789082) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3219847) (lf 909828290939273254) (lf 1597603)) (node (lf 12416508069) (lf 13422362652) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 9150621006130030886998) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365787996326) (lf 999890383049900040) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81605370723245044590002182) (lf 98965107228724) (lf 1044957166320730182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 134706147213320) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 828747003226963980) (lf 2040053) (lf 2040053))) (node (node (lf 954862087250813060) (lf 117656200593419) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986675685277862) (lf 123157516910646) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232641372183) (lf 134702523793446) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 101165404733462) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 8265006119719660945432) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 128656283091016) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 101164465094664) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408193) (lf 101165405093914) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 918817895927611416) (lf 936849889374634032) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1053959967663112220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13960290500) (lf 1035947769519194202) (lf 13960290500) (lf 13960290500)) (node (lf 7449960491) (lf 882809985133166600) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 963875882433953856) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150449850652492824628) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 1103469879568367636) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 828755799320117260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 126452897726564) (lf 1677893641) (lf 1677893641)) (node (lf 12416622745) (lf 8633995066380284166208) (lf 12416622745) (lf 12416622745)) (node (lf 8120885273) (lf 1103512761998884906) (lf 8120885273) (lf 8120885273)) (node (lf 3326231) (lf 792723697592205334) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624741008) (lf 8265096191712208519192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 8634085144969901506636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 87963077885960) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 747685503771656224) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 6711115787) (lf 909834889216999492) (lf 106507)) (node (lf 3288703013) (lf 1032220) (lf 3288703013) (lf 3288703013)) (node (lf 129206509461699) (lf 15033417824) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 130849266253832) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 1117002667811340360) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 16442245142) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 909804095509413900) (lf 2105589) (lf 2105589))) (node (node (lf 981871590588432522) (lf 128652189614186) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 104466222563482) (lf 1053947873035321408) (lf 104466222563482) (lf 104466222563482)) (node (lf 52232909840411) (lf 134705745166440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 104458302767126) (lf 3309861) (lf 3309861))) (node (node (lf 29140078338083) (lf 981868290106933272) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042054213) (lf 8634040113371674230868) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 792718200033984520) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 7674728328156437577760) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 855774093852000292) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1035926877187244060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 8486484176279750525014) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 792723697592205320) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401546) (lf 900818890580885556) (lf 999903577189695550) (lf 918828891648401546)) (node (lf 7449485359) (lf 954857685714108460) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 134701180551176) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 8191020978444014092300) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 8633995060882726027318) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 1103478676735262756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 855785094202769428) (lf 3260675) (lf 3260675))) (node (node (lf 10805829787) (lf 94568200896536) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 9150548940839411433544) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1103509466014089296) (lf 14832853197) (lf 14832853197)) (node (lf 3522869) (lf 6272640667264605274138) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1071957877524906022) (lf 1409359877)) (node (lf 15637880999) (lf 1008918473160097820) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1053959969005453398) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 882802288551657480) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 954863185621057590) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 126455380754476) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1103473177566429196) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 8781343810401557757964) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 14630871130) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 1116992771199893558) (lf 12416639157) (lf 12416639157)) (node (lf 16510542034) (lf 1103492970520854566) (lf 16510542034) (lf 16510542034)) (node (lf 3244303) (lf 999883785980035094) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 7527172385566955733016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 1117002667207360584) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162911) (lf 936825693675814920) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195205) (lf 882790194058133530) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73735) (lf 1008889888475185176) (lf 882802288686039088) (lf 73735)) (node (lf 11611234467) (lf 1117012562409111580) (lf 11611234467) (lf 11611234467)) (node (lf 127557309112516) (lf 1117012562812010586) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407411765419) (lf 999903577189629960) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 12885426187) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 134702523645972) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117028512710705334) (lf 7674638245168773726220) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10738671764) (lf 1138788) (lf 10738671764) (lf 10738671764)) (node (lf 16711688377) (lf 954868680830386240) (lf 16711688377) (lf 16711688377)) (node (lf 8120868937) (lf 134701986136112) (lf 8120868937) (lf 8120868937)) (node (lf 3326235) (lf 999890383049900054) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 13691027532) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 12348211208) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490133) (lf 792721500045443104) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155211) (lf 810742499986800684) (lf 114361557975110) (lf 1155211)) (node (lf 97318390292621) (lf 9150395803058917769260) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 1117021358502264932) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 1044949469739221000) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 963882479503720524) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 1008905279289163828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1103486372645683226) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 720657306387398676) (lf 2007229) (lf 2007229))) (node (node (lf 18143888187405) (lf 16644137080) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581245) (lf 126456722931776) (lf 1581245) (lf 1581245)) (node (lf 1558295504352788506) (lf 1103492972131467326) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 111055641034774) (lf 3260711) (lf 3260711))) (node (node (lf 55528894275589) (lf 1008889887871205400) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 119860995244116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 909811792090447880) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 936836688792567840) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3539303) (lf 8781695102167609573408) (lf 286725)) (node (lf 99517413499043) (lf 10201579544) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 1053958868151599188) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806309) (lf 792721498568917000) (lf 6778806309) (lf 6778806309))) (node (node (lf 24740957921293) (lf 918828887084204043) (lf 999910180299456586) (lf 24740957921293)) (node (lf 103915728511117) (lf 7822320301741961707564) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 128658296356966) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 5903624713299868942348) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161191059) (lf 1035940073541779532) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 126455917625396) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916739) (lf 1103478676466827296) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 1044916484389912596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 963853888912588824) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 1103509465208782916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244331) (lf 999913472794427414) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3375481) (lf 1071946878650204196) (lf 1335431)) (node (lf 15503515811) (lf 918839882200645660) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 123159664394326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777063) (lf 1071946878649925640) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 98965107015732) (lf 999906875724578884) (lf 647185)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769868) (lf 134702925594632) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023651) (lf 765688905285681164) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 981902375571374166) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 116560447045686) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1103492970386636836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 882786895523250196) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 8264961083723387158552) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 123158724870216) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 666609712007053320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 6494019610548032061466) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 112159246352395) (lf 1044926379994955814) (lf 4630618117)) (node (lf 101166882275492) (lf 981901273039798300) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259970569) (lf 8486511200076538052698) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598295112) (lf 107764488110088) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 7527091336166825705524) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730831) (lf 1103489670241091596) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 6272631652368769122316) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 123154631262304) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 12214845494) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120885333) (lf 134702523826218) (lf 8120885333) (lf 8120885333)) (node (lf 3195157) (lf 101165807435798) (lf 3195157) (lf 3195157))) (node (node (lf 123705863905425) (lf 109961363914776) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 8265105227498765598796) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008928926708973726) (lf 101165002031112) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227975) (lf 8781587012478017601562) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852209157) (lf 10201653272) (lf 882809992917844030) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 128649974808604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 8634112177562782056544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 999906875724562440) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 963880280480464968) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 9150503893848021368884) (lf 12148170915) (lf 12148170915)) (node (lf 123709085524113) (lf 1103496267847827476) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456441) (lf 936849886958714892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 15436144742) (lf 1269787) (lf 1269787)) (node (lf 12819341467) (lf 8634040102376557953088) (lf 12819341467) (lf 12819341467)) (node (lf 8120967193) (lf 1103512762401538096) (lf 8120967193) (lf 8120967193)) (node (lf 3522845) (lf 999895880608120854) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 8634040080386325397528) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9150639015030982262860) (lf 14161633475) (lf 14161633475)) (node (lf 141302345375905) (lf 114354578178056) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391835) (lf 909828290536620064) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 7453250307880231714852) (lf 286731)) (node (lf 99517413499013) (lf 1008900880973791260) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284611965122) (lf 126458065109076) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13134550210374361710628) (lf 87965628104712) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81000834017446539126980612) (lf 94564711235595) (lf 1044949475108126800) (lf 81000834017446539126980612)) (node (lf 846773498580123788) (lf 7822338316140471222316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388872717) (lf 136355146301546) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 6493920523659648335884) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 112159246762060) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 134700912394272) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 828750302298767380) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 1116976278524887064) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719620923834398) (lf 116561655005256) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253867210) (lf 134705073340486) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 6272613645666841002010) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3473785) (lf 855785095410728998) (lf 1597579)) (node (lf 127005875298467) (lf 1116998268757737500) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259987013) (lf 1117010363385938006) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 91264163037192) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 12080701492) (lf 1044946171204288582) (lf 385055)) (node (lf 12819243183) (lf 1008900881242652716) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 134704133701640) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813074) (lf 14362402902) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 855785096552530086) (lf 119858981978166) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6376054807) (lf 1103512761596231716) (lf 6376054807) (lf 6376054807)) (node (lf 3326217) (lf 8560226080294565445652) (lf 3326217) (lf 3326217))) (node (node (lf 35736342732825) (lf 7379562404179991855128) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421881) (lf 13422592072) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451407) (lf 738667307118723080) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326271) (lf 792718201510559770) (lf 3326271) (lf 3326271)))) (node (node (node (lf 11074117765) (lf 819738704125280280) (lf 882798990151155754) (lf 11074117765)) (node (lf 127555698294950) (lf 1117009263874179100) (lf 127555698294950) (lf 127555698294950)) (node (lf 7047028745) (lf 1117012562409193562) (lf 7047028745) (lf 7047028745)) (node (lf 16712016073) (lf 122058139484168) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695903) (lf 918839886160166976) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 7527136372163099492404) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1103509461450686476) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8781388846397831544844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910025) (lf 1117015861950873696) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 109964048269376) (lf 12953526453) (lf 12953526453)) (node (lf 6510272537) (lf 1103496269324222506) (lf 6510272537) (lf 6510272537)) (node (lf 3227927) (lf 1044923081459761174) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821472912) (lf 8633995044390051610648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9445602264933595545776) (lf 981896875664425036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 999880487445102600) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 7453223284083444187168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 98965106622492) (lf 1044939579503476798) (lf 9740205143286557491204)) (node (lf 3288703019) (lf 15704342556) (lf 3288703019) (lf 3288703019)) (node (lf 120410282221763) (lf 128657893703776) (lf 120410282221763) (lf 120410282221763)) (node (lf 827469) (lf 114354578571272) (lf 827469) (lf 827469))) (node (node (lf 14026940557) (lf 13422878792) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 116560312827956) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322190992) (lf 134701985955862) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315284664) (lf 855760899712466956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671579283) (lf 15704342539) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 1008911876358930496) (lf 12819194011) (lf 12819194011)) (node (lf 12691900401952093700120) (lf 134703731900490) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3326241) (lf 114361557975062) (lf 3326241) (lf 3326241))) (node (node (lf 15235113123) (lf 8265123213309972791320) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 1117004866230616140) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564843680) (lf 720660604922314760) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162463) (lf 1071957877122252832) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 936849888569327652) (lf 548899)) (node (lf 56628540203047) (lf 954862082686615580) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 14228111444) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 1044923081459761160) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774698310208405636) (lf 1116987274648551468) (lf 1071984267011932264) (lf 774698310208405636)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 134700106678280) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 666609715362562060) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 116557293060180) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 1103509462792863776) (lf 5704933397) (lf 5704933397)) (node (lf 3195139) (lf 8560009907512451268628) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 7895981166252251250712) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 8265105225299742343240) (lf 12953575583) (lf 12953575583)) (node (lf 999919527894007962) (lf 1103503968053215306) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424565) (lf 7674566195271317061658) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 936849888703545382) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 1117002666804314140) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453641) (lf 1035945570495938646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 792726996127137800) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187979) (lf 98964502642699) (lf 1071984262045827142) (lf 1187979)) (node (lf 16040452267) (lf 11543543852) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 693631313126834188) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 119853479051275) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974287311014) (lf 9150593966940080570422) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135254830145746) (lf 1103486373450989606) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326221) (lf 855768595756695574) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 864774698050256920) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 1053952272424058952) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 882782497342062600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440961) (lf 909828290133966874) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 918817891967762443) (lf 999900284157935664) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 14362001436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 127557309112516) (lf 128657491050586) (lf 127557309112516) (lf 127557309112516)) (node (lf 61030076801099) (lf 104458302767112) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1140957193) (lf 105562176782400) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 864790092957876276) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 1103472078591655956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 765688907164893196) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797321) (lf 819207) (lf 2214797321) (lf 2214797321)) (node (lf 16711622837) (lf 112163071557696) (lf 16711622837) (lf 16711622837)) (node (lf 6510256201) (lf 134702523875376) (lf 6510256201) (lf 6510256201)) (node (lf 3162395) (lf 90164651393046) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453030032) (lf 954846690597830680) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602263833815416992) (lf 123158993305676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510223393) (lf 90162369576968) (lf 6510223393) (lf 6510223393)) (node (lf 3244369) (lf 8560036935707285307424) (lf 3244369) (lf 3244369)))) (node (node (node (lf 221195) (lf 1105948) (lf 936856486981271620) (lf 221195)) (node (lf 3288702989) (lf 7822230229749414133804) (lf 3288702989) (lf 3288702989)) (node (lf 129207314800843) (lf 1117015861346893920) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 936859778536783880) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 936845490254913676) (lf 109960223506504) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 29140480991253) (lf 981883681524891700) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 134704133701654) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 936825693676290060) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236565) (lf 16643981319) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222497946) (lf 12885721152) (lf 104466222497946) (lf 104466222497946)) (node (lf 1558297154224275530) (lf 134706147819630) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 999903577189629974) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275619) (lf 1008889886126374936) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 101165404733448) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 8191237162221244547104) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 8191237164420267802660) (lf 1204357)) (node (lf 10847144912193109417990) (lf 12080021532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 119861129461846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 882795691481792520) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891447050372) (lf 918833289090400308) (lf 1044939574134489150) (lf 918828891447050372)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 134701314785288) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 8559955859918876213260) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235091) (lf 14227767307) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 134702523777060) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 9150359763266782461976) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 963880279876485192) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1103512764549021776) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 8191210143922015158310) (lf 2483101701)) (node (lf 12416589989) (lf 112156897542172) (lf 12416589989) (lf 12416589989)) (node (lf 5436416069) (lf 136353804124246) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755017) (lf 96761721257992) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695889) (lf 963870384875814966) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1035922480751755308) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1103475376589717516) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279848181766) (lf 1117012563415990362) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 126456051843126) (lf 101717107974297) (lf 101717107974297)) (node (lf 16510599383) (lf 1103496269055787046) (lf 16510599383) (lf 16510599383)) (node (lf 3260687) (lf 1071941381091704854) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910169) (lf 7822320290746845429784) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 954875277900152908) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245099727) (lf 81365337014280) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227973) (lf 936833390257684506) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 83571944226840) (lf 936845484885590064) (lf 188423)) (node (lf 129204227498147) (lf 123152013983772) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 1053965465221365856) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 1044939574134423560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 1116998269764829248) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 9150485879449511854132) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 1103486372243030036) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929))) (node (node (lf 101165808427156) (lf 136348502524004) (lf 101165808427156) (lf 101165808427156)) (node (lf 136902151184537) (lf 8634031095177303195712) (lf 136902151184537) (lf 136902151184537)) (node (lf 5704851481) (lf 1103492971191943216) (lf 5704851481) (lf 5704851481)) (node (lf 3375389) (lf 1044926379994693654) (lf 3375389) (lf 3375389))) (node (node (lf 3422871587) (lf 954846692342661144) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 1117004865827799116) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490641) (lf 104457765568520) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178841) (lf 8191147090228696973344) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1269899) (lf 810742494416699403) (lf 122058139484230) (lf 1269899)) (node (lf 103915460059301) (lf 7896026213243641315372) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478226456714) (lf 128651317035108) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291503) (lf 1044957166320730120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 169328347742228) (lf 123157382692916) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151171) (lf 1103503964831989786) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 738671705165316116) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635348) (lf 1106046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1548469) (lf 128655746220096) (lf 1548469) (lf 1548469)) (node (lf 12765570287405265141786) (lf 1103503967247908926) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 114354578571286) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 10201366552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 1008922871475208276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442819) (lf 936833390257324040) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 999887084515278880) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p36559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469a917c6d30dd50b2614d80e50591471e0c980610632471a879c5e121e50b261d282c8a45b1d3c3d5522b8b92172c2858594a45303cc27647ad8fe21eb21eac6f70dfe0f3a1e6c3d50df20f323e9c7b10fa51d5e4198756a44f01d406d8273008a022a912c0fb028a04ea911c033082d488603f81a52435487e0818036a43b00d420b51df856e1a5210dc06104351cfe06791de816b1cfc05a521b81ea486626280d294232844047521785a2034a90ac0792351484e3e18724a4231d643e2520f86920cc28e1d1c3037947ae1ef91eaa30b461405a5169853e45a2906c0f52315482e3e287d1906a1f428c5c0810556034a23fc08308fd1f1e07881ce8e7b02d48c5813c8e7302d439c873d1066209439287c700d6002420f5203816a1ce439e8833104a1c943e39203083d120e0418482a4131f5426b520780ca0ab406952058882134a038c071235a06f2901c00900d9480618c877ea3ff0c648d451fd8076023a8fdd1ab0f0d47e607084b723cd47d6257805d07be47d28fbc05d23eb10dc21051f3856e1a423a1c743016947c63818390a3df02d439c88330e4a01b28f6c05d029604f28f5c65908cd43762ea90dca3d346ac3eb51e7887a1c6e02e871aa3cb1ce405a51e384d20b1a8b5d16b043547860ac812ca3bf0334348481f906e207c34e51d580ba47528eed1ab0f19476e0a591d981be475e02e8070a3ab00fc03451d38296037c14c877ea3a30e9416551778baa135a3bfc05d23321fc43bf82190026001c8bb519980ba1cb43a99198a30b461410f51cf8e9e1d6a3dfc8250f7d1f363d887cc9423284405a473b8e7602d286ec0b509ae437439c51cda35a06e28e5c05d01ae022c03591c9a3561cd28e3c0ff027547162d38c6484a701e412951c38e9e1daa39bc7d90f621cda8bcc07d01da0a148bc51c1839217c28dfc82b0f6d46f635e86e0a37720f43f3c8370fcd20ae416882a8e831d0405a47db906e1f6a8dcc6c70b561c228dbc3d7236b03ac8c151b3898e1a4241cc83b1072457a3a3c747106a1c9a8d8c4c701a546be26685c8a2c702ec06091628f0720cc3c1477b904a1dea8d6c76b2357209439451a780c2469a8d4c05f016a462c0a05193a2b61b823c2c78523260b1a8d3c03d00d1467e8ae86e08e6720d43995189906a1e128c2d1890ef52996030919e943b01f4077809694231ce441987308eef036c13982c68e3f284450e81fb14c91c563bb877f0e2a1c7c39287cb2309469639e80b48e3702d439c873d0e2a1c6c39287c7230b461403651a3904a1f1a8d0c77f0fe21f2a8cfc1dd043546761ef8535084d466e05a87390e2a1e24163519980d2001409d519781160b148cac733232720d43c551918106463e26180d2a31b462c05a5187a30e02d23a7c8250e9d462e3a79189904a1cf28c3c73f220a04ea3c7c71f0f1d46160048420a30701f48b1474b90661d2a8c0c05f007e037c0a5917f80d2459605a91650e4945ce8b98776a2fb064409d517b90661dda3acc8350eb11f0e41987c2a2f3013c04b47518ea220543be5177827601a48bac74b22e720cc39251718ed245be41a8746a1f7020c87d516d8e3e1dfa8b5c77f016a1c7c3a0516983ba08628b3c2c5016a1e248b2c8330e71458e0268096a18f1af486347a78d6e101c2d185208e471c8c3d351618d6a1924375515f8d7a1c228aec2fb22b720a43cac8370f29455e35c91568e4320ac39087b7074d456615f83a6a2af0b8c1875155821e0bea8a9c6d50d6a1c341a386eea2a31a6c17d514fa1fa00da8a6c6c90e11452e0db83a8a2931ecc3cfc83b0f3d451e35a82e506b20c3a8a2c1b507511e5e3cb83a90e421eda8a1c83910761e4a8a0c2df05f544fe35b82e5024e0c3a89ec137063d44ee38686b506ba1bba410c8210d391f963f2883b0ebd44e641d87e4a26f1c843d1831ea26b44c435947638ec644ce4168796a26300c40198602a25f0acc133512d8d4e1a8438586ea8feb167423984a289e720ac41687f489d313a405f84f2a2571b241c5831ca253007c0198410a24f07940f18378a24b0dd41bc808103c60ad41335123860a4486082812aa23f1ae41a78383061944765ee911b97d618ec5f146f38e161bca88cd10b1cfa10e47375117800e000414c821b222b0b1c3bb88330f11444e1c08378a22302ec05f85c88f5320cc3d4510f870a1c02886c0bf019e073a885c449086639ca884c009000a000425884330a62107c09e91078f92441640a8750a2070dfc172830ca20306842e450ff818a032c01b50fd83ca079c35950fb8992120a87cc6d30b8543de26680d2a1eb168425350f3898a43c60d085c4a1df1c3437950ed8da21bc23f7c8330fdd43ae2d084aa83af02e406381d283a3075c05d81d0a1d31ad437950e78bc2439626284f0a1c703340e950e18786437e07882daa1bb20cc3ea50db823a081c01b50d985621a4a29fc53f0d5214e286bc5e70bca1c02869c5df0bb61c022e3c08307c2434a2e1c5c7019e170a86ac1a10bc213142e450d38926130c23d47fd906e1ff2868c6a30b421c02867c6b10d520d24866c22d0669432e26f84e701a5432635e86330c6e18e433a90c78dc21c1c41390c5907620e2861c10b02e943068608c010a8e309a860c54d0ab22fda85fc5070a1200da85ec69705f142ee0f482b3046142e62d384fd0aed) (ReplayFast.packedGroup 6 0xdca33cc5af0cf21c1298fc4cd21b14c360e4859f26194c7616983d6a1df0d74877531b84120c3298cc70d0e0104d62cf8520825f04d400f812ea62f14143d35315856a0e82989c5050a414c4607784eea61f1c341af86eea61b17c42f683d724f60f4220cc0f303a9103e207802308314c2e077809aa613014424c83e108214c1e2cd85050a454c1623992a6a6070b941bc53018a0a149a97fc35106294bf615d8694a5f71b6c2a052f98a06149297bc70f0bd14bd616f838b063d4bce2818522a5e30e0c38052ef87060c3a976c6db06654bae1309112a5d30e241ba52e78b3a11cc2c752e58b5215ea971c5050b1d4b861c08700a5bf46fc1d452dd8232060a96dc2610cc54b661308372a5af078c13352d585a60f3a969c07700ea4b460da8180a59f13e42be52cd80c21f2c8d1916d234a003c10d52cb80fa03ac06952c98b3a16527ddc05101313cf623f848307c243aa79bcf3703224b2279bcf3d1e6e06647dd4f3d832e064c0cd8f3ca47b03cc91e52c9832a064c7bb4edd81c6035c0708edca58f0f7c21e92c588424b0e909806ca43306840799218a583017c29a8833220e050295fc29b074a0e3295ec04101c2111c03652bb8bf2198295cc29b074a1d043d6838ca56f01042188421256b484c03552b38876111482e52b18b7e142c2c745898b12430a957c5f90d214ab630986808bdf17bc37b85eaa55743bc37981d2a553065c18c813aa54f142c2cc85b50b1d4a9606e8047091e023a3c2c26b0f094a8e392806ca54300fc03652358c0248d294fc0f103994a7606681cca5370abc16d51c78632471c3a88218a5330c6407d91690ea204ea1e1c3cb07861c0294bc5030a414a56297813ca52707648ea917304314a46171830ca51f12cc3fc528d81da460a945c5e103a94a2601d8441091e01ac8e4808ca50f1f6426b528585620b6a941c0d7007601a2940c5a30e0149fe1d082eb06f149f61cb80d2a4f70abc0d3921aa1ef069c87b52798d261a4493bc5f90ccd49d628187a6a4e70f6c20f5271a3d610528e6c03b02f24732937c4cd247d43de15e90f6a4db1d2439a526b8bf218ca934d1d723d2134a8d6d1ad0375499e247808ca4cb168c2915263a1ea1042930c2f90f2a1ed41d3525f8bae06ea00cc13d220a006292ec0ef093e026292dc1a902b90ee61dc8700a4b300d42094745827a1d2c3a252578a6a050292ac0310421494e28c811aa2430b948905251834e4742927c6670c020842926c1dd0f06095a925d0fd04214926036917322d13c160aa8f04a48f46ac0364f05829e3c12922c0e10896474a921c6b90d6a0d8a920c71d0f2548fe15e8692a47b17840e9523b820e1e9a144c04f01d60a2404b52398e9645f2917d1ab23ad48968d58068a40b03bc24e809aa3fb03cc0e751f9897a47de296841ea3db47ec0364785852e076c3c28254a3d70f941f186b2a3cb01a48ba917ca3a712d426a51d1857a0e828e5c19f039946863cf8792a30b036c0228273230946760a5917c866f435c278432f865e1aac19b5197a3421082038c05d00e1461603a9196942301d4508516b80c245aa8c0c061230945de03d91f88e2b018c38a51198316460286dc12321b5442e0719204907712cc8bb48378536474241ac07b23d520ce25c919c905b01d48e548258c724462411c18b244920860c591ec903b062c8e9481b896247da40cc07523f9205e225910a80db0174036406980ba01a2037c05d00dd01ae02e806a82d301dc0b4421980c20862047c075011d095603c825482d701dc0b5416d80ee05b2211c063084510860318420811701d4045446580f6119220fc063083d109e0318426884b018c212421d80c20872110c0610441087e030821e8283017c0a0413d80be04f209fc05f027d04ee02f813a88c701ec231408d80ea023212bc07904ad119e03d8466902b1ad49174811905a2082401c82d10051e8e41687a28ec320dc3b04719904a1c62405c82510151dce41287728e9320943a447f990664792389c8330e251f3e41988108f7720cc3e747b98f761ee23cec7bb0f391d9e3dd87668fef1fe43fb47eb8ff21faa3eec7f90fb91d963fc8764900b206c40247ff90361ffa38ec83b0e39200641d88008f631ec440c480f8f62203a3f9c7b10fe51f8e3d887e28fb31ec43ec47c18f621f023f8c7f1102d20363f8880c8eeb1fc43ba47e1902a1f823b6c8150ed91c5e41a87168f7b20d43de4771906a1dc234ec8230d391c7640e869c80331c7400c47198e32006238bc71700311c4e3898018a39b037c02e91cca2d301848b4517d81fe017c8be5237831248da8b0c6d122c1451e1bf9146a27f0dfc89f512f810244ba379c6b50de543b635a90eca247014c89150ef8d6a43ba873c0f321cd11ee041847a813f01f404f409b80fa026a188c6b906210c4e35c831288fb020c23e448181061202118c0650461099e04082668dd71ad437545238d6e148a04cc07d0131025e03e8096813b01f404e45298d6e14a2292c6b70a49148635b85208a4f1adc293430f8d720c3a18ac6b906290c3635c830c8ddb1ad437646f18d6a1bc2377c6b50ddd430e03f90c282eb01fc0ba51038d72440a85dc065217547368e68068a46f01dc07e817702d101c62eb844b00e148d62ff8036a467127427652318e221c02394c729104a1e3416551a781c2)) (q (ReplayFast.packedGroup 6 0x10cca13844b1c9149b60be926ca86350c47c9817b1d8150c60be81771d6d50be3a5813aa84f112ca13542d9e96051c789542b8d7a1c12a14c4730cc1463618c82a52319509e21984d1109e158c2ab85650bae152c4868931124221a470785a302b24bca231c3df08c550960c8936ca847031c0128174a843032406383af0741507e44b88b303f6257a6e0c79505f136b66d58dc31b4e05e46e04dab9b5636b40bd8dee9b5705f40bb8daaa83b031c05c814303aa501a936c08d24da046aa0dce351c91506632788eea58b005c00392c4a82f16749784e35886e110483946ed8e4a1f0c20f43478daa0d1c376484f909e133c71a8361282214fc2679415282e3d7422588eea82f239c219907e9c6b505471a86d31f0d5056327845aa4c30b7c93052b787b64adaa07c6d326f550060328433089638ba474c8e90a86155c47348e991d215144945241a4820be29f9d1dd058d213ea08884e9c6b4fcc7c3937b1c694fce42e8f8710a64dec2ab8858a07f032c06385cb281e17227c3cf87207e24a42b288e6a07f153c2a988e89f0f2174429854b10b538d671a855f0ab623a271ac9150aca2392427ce35282a213c7c3903f06c23d747c0843b018e02e40ea8f4d02ae4fcc42e854310b2032c05c864f08b2101c277503f86ba5052427d41506ba38d42988f5d029e505481f834b018e019482280c9109e0c641d0909ca07f0d84a0a4f5d9bd214c47384e358a7e505406480c7125238d47ae903f11aa505c42d834d0742500445f5417818e02e40a181b703aa385281fcde906be0d1c42d88bf029a50041db8e149ebb50541ae853f126624a4a0a80c9018e23547ae903f10b60d341d088bf07163dda81fc0c70172050c0db81d51e993d7629f941506c2053c42d4e358a7e24cc06480c700ca38d47ae814f10b60d7c1a688d5074222fc1c5903ea82b504472794110a7e019483f8f71207210ec29888e728261b4449686170c9e424aa09c64f0de1504606580c70b961724369940f8a1614f2a06ce09281705346ee5407a80e502c6e381451bb9502ea038e08a813009400d812ca80f501c0a581511e01501e78781471e8d501611087510281500e06380b9039d50066f483191cb94ffe83f861b21294abe06580c900ca1b4431992af0c694ff603286d505d60cd29fdc38b229a4fe61d393f78f72210a9fac2bf04954fce4748853036e23329dec6171e9521c643893bca7e33db4724814b1fc94fbe03282e306694fb606580b909e14fae39587c9086e107c004806aa7d3197432f862ca57f063495f47158e2a086a9f3c6ad0d6207c29f2c38106e94f8e1ed842d083d4f860ec93df854e086a9eec4210166086a923c4d3248e1f5a9edc0bf017a1a529ecc49927af0f8423d53d58aea05b28f8c19b055247c29e9c19101fe05029e8c05f03321d029e7c0eb012d4f361f486b2a79702e405b83e100aa00da9e4c29f04414f1e02a845b08254f160cb8140a787167423592b0a78303cc2f6532186fa4c824d0c9a11437286c4c581171491286e089811913ad26864d08a1b022a2bb29dfc1c902b94ef6424885902322132438d3bd10de045c43853bd822a044c45147e58fca06029ddc37d0e014ee628193b78db61aca887c70f221d4ed636a834b0ddd4ece0cf933aa7630d7437653af88e612a29d6c2e902420c4a9d5c5a90aed488e00f9222a7530e2c1d452778106020493b53a78da21bb638686eca74b020c04086a70ccd4e8e9d184a4a39b06248e653a3818a02dc2785389818a02dc041807d27114e860e483d68fbb13842f8469d8fba1a72482c67312094e7e33a87069123193422c4889911219bc448539d8ffe1e629cdc2df02260bea9ccc35b069e04aa9cbc6d70a794e562cf92f2920b19c44825391810601fc2cd9390a27b1b3c89e539380fa020414753918a0a16529c7c07d01020a42311c6230d654e361af9382a71700ec963c4b7258d25c64ae866912e144de89b883ea5e31ae4978538989e2129a9c3c03b00d6472440c53858cea19929c1c6d30ddd3aee0be81771d754c761c2931ca7031bfc1eb537f8da61c34377537da2ea04ea9bdc5030a794de63ca827905fd4dde37a81ef83da07bc35953758d6607bc1bc53738b9602ec2775371896e0f7c213920b08cd4dbe07a84ee8e2701840ec8712897712ec1ef861b084d4db607f873c897301ec25c87f8a6d70a940cd91a4a6d3174c2eb8e7aa6cf048c18a53658d8a1c1a9b1c0f1033e034a9b0c0f126bf0684069535d80664cac85f812ca6b719045d95359958a4d5e3388c82a6ab18fc31d8baea6a732043388ac2907320e44135351a176092a9a7d33b01a601fc1bc52b5a56a107a9a6c14f1d0546ee8dd8578a69703cc0758e9a9f0b3e0c7c286151eb50c8e25884372586109218dc31b0d2e0c8a9a4c26b04a54d1e0298130a68b1c2c3805343833e4cda9a0c19101fe05a299fd1e909a94cf69128734a4a70124929533b81020ad40694747888a14643a3806aa67303ec07f8e84a66f0abc1d047478e8e046a99ac7b507511cf602f873ca66703ec0bd819102d2473c09e51fba3f6094a998c26d265f0774129532d80ae00da995c5fb0db21aca994c0bf017a1a4216bc2d7070a024c1475327852e076c1358254a64b12fc3098420a31b062c8c6813e813703b404d5323a2661eda990c39305d6) (q (ReplayFast.packedGroup 6 0x5036296892ea6d31be4a3385eca08b176c2d2853f1b9641146df525b819602e4278870f0e020f042f643c7878e496c6e58dc7087209146e8525b878e10ec790844f048a3cb2870d0e10876496a870d44b1b950f1e2ed83c721c2211470f533d8ba6384a870c6f90b4a10a406580c9017213c42f6904f870243821e3c5db0b4a14fc21480cb01720f1c70f904f1c92377465284f121ae058c8c6d44f1c11413e70f85a50a7e10a406580b909e210ec7b68d6d0a5e053c42d90d702c5387e70f8ef38876112c83e43c7878e2112532c43b104a10cc73e43c78bb629941e384290196032405c824509e208fc16d870b0bce09a4779843b0bb6169429f9024a08b14d449750258bb614b421c89311266385c6f591bd289e20a41aa83490f2a22948a088be9de702e421480cb09da169429f8ef31ebb378c77dc52f125d3bce2428e33093a113c80090251f063bec06f814b007e47548e4808e9c67111422790a894cb169421480cb01721c04a2c945d02b2518c2f684f114c9373e2228d8494cb10ec6c684411b0922062d2853f1c1e4da46f1852f1251211615f8245102e21147198e6e908b10e421d8e7c8bb7211421d85da90a307748b5430b8036009c18582108bb7373ca20884510a210a42ed84450896429483e8d8d281a51aa43ec29f14c9176ea208dcf108a22042f085db02c64fc443345db908a113ca208dcf110217842ed885110fa40046c88ef30e023d74a10909e9ebb3e0c0c5814b01be0194a2190469de73644012801b0692519438048858db64dea43ec845089e1114a208dcf110217842ed88511eba3fcc43e8245256521f67bd80652082207418c90991b0a1c04012801b060e0e041b2812b110a21f4827826d1de53d7621494411b9e211444085db10a251747ae8700a01715442a289209ebb10a46e78307004a006c099812b28c20d84497855112f1396e070806520163b4c01f8273267a2062440c851085241fc6c784450896429c858945b28d217b2428c8510876220471985df20c2113c12290b49c673cac122844b20bd214621d80651102214482285df2801220683f844b0bbe41f2428c29911020384227814f089621440cb920090a31c2c38780c9018e21441d08e3310720d244344e33869221aa440cf810896177c7bf4851a136177c84e4845a882373c2148f5d1102209470f88451cde378c739843f1cc238cc387870b0bc609147078e3f029a214472d83a511b5396e06480c71c87395c1a483a09c675034655946a908b387c4128f5d085203240638065086610b47198de71cfa3994298946d0e1e1c2c2f182451c26390c0a68851231a211472d88dea31b032406388e11cb70e941a483a11cb52116072805b0d7a46f441390c50e0a1c2425f83a5108a4632428c85110d621a41d28839907246f2a36d40d195e51ae2f894698e02519e0ac802500365196183812aa81b00a400d851f1c7716842084e1f9c9210cc7264881a8823d7403285df0bc222047248e2b1bba38240b1940d0872513c9c1886b10d21af48de855d104e2164862943f0e0a186c43148818852032c05c888109d937d6739842d1cd122661c088858172006c04b48819b9e51047ae8df528c638ec2ef85db1102398422187011c420c1c1c08e73048a38fc05c8025003604ac04b8db904e621f2440c5e1085a10e46f08e0d1c3e39a40a682451c7a434c1c080b90036220413980971b6d2206425835b0692508444c888511020e2c72a5463995610b46544e3b848638ec65993f5887232aa71dd0d30612006c0138e3a9beb51046e78f5d0852006c013945d21a60c1c6fa8e3b870208426facdcf28823d74249849d08525174a3190d3060e178471d80c90172009400d838102560b6c0a18df49c7738ec03293f4a8c7177c2ed93ba9c77373c12186390852517424e849328823d742f08025003609148698307070204cc09581431bea21f4a30892f28c609cc71085311bad21f643e83610692225c4408e298d86464c8a04df580ca016c71f8e291c0e376c7208db3031614c403d84b701b2463471d836706ca37d471b829f26d9518e6dc85311b515186a1f940f0ca1517e012801b02655176014801b0d6e10527aec53f1eba24baa2dc0290036126c28f8410a8b3009400d86b90d6e04c27f4cfe9086e3f927facff3086e3fd2a20d4411291515e06380b902b2073aa2ac7952281500603294012085514e22590209e57112c22790b29b9f373c6e58f2b24b7112c7944f2b9b9e372c7958f030852032c05c94370bc205740a784451e4e514c42d854510b24c1ca1192331e12496c78954539b963c0c0a785e102ba3c4c014801b272a16d42089423093a3c2492dd25b1d2d373e21d8dcea89b032c05c84eca4b705e44244dcfa4b6373c427842d28a637226e7d4411b9e496ca2a944d08524fb4a25544da89a0572a2ac42d1b92514c42e8569129d514e2149451a72a50d292dcdcf0852496c7c38dbf289a370ca27c14d0a62216aa26c5e1289710cc6e6525b9b9e36fca20925b1b8610cc2988dcd0bc224a2a20c5cf288151263e491a3220a4694006813ca88f1ab4353853ca88b21ec0da88dea8870a949005441909e158c4bc543f8dae4dea31ac79505fd18c631a86a70c6150f62d192f2a87700ec8bf5439886241daa1bc42927d950d6014801b082950ce0088426a84f) (ReplayFast.packedGroup 6 0x91421480c91e56413c06580b9066d1d16795849d1c650e46214945d1b22111c6c2436984a60da47f283911fba113c122900087df065ca21439186160da47a580fb00ca3f547f2810f04a650b48d382990e4a1e0c3a592a91fe20e441f78ec128620dbc9988fd887df0c2c1298369021e50b40328fd5234e1cb43c7829901c202e400d91e3012d0e467a580fb021e50b40328fd5234e1c94393916f0e66038401e8429023614541c88ffd0e8a3fcc22383f107de40040468ec104863f34389807b108e12547fd47458052006c2088485093a02347604391885200a400d84cf088210547fa436984a60da467a83910e8a062c2258f7e8e8b094c185815101be00f4032874520863dfc82f80fb234e1c9477d874b0b9e3df4410474584a60c2c0a880df007a1d146e4439199ea094c06f830b007a21143a28e6d07223db2736c8450e8a094c2268cf50616037c01e83911cd91d162e787449cdb09147c1484586d2211483e4cf586d2094c185815101be02e4032801b02fa05dc67a90431efe3bdc7df818b012e09a4736917904fa408482891d503b20a7c8fd4e6d9efe0194821905f1132469c900872521361e0c1b7932f20a138e62ce84a699eb112c129489985320a9414f905b06de41221c8c18b1df50da61b4818b0312063479c8f7506ce0da40c5818f1f0233d4869943686d310a406580b909e2094c185815101be00f41b492250ed50da62e782530616054406f8065037605f41c88ed328623ab444c836706d23bbc94c8ed691330c2c129839102fa05440878ead1992434c77c815d0a7e38ba1c8c17702a2043c06380b9004a006c04c849d092a22641c88175254e11146c28f7b21a6429c0ae8e2f8a5e216a1c8c4451f79094e1858e4904a60e423a2c5d5284d127e0be80d901190e466f18429018e02e4014801b0292127c28a85570a32157473084110e8a0e442d081d3039e0d7c4a747459bc6052408780c7004a0574805885b10ba37ec29f85b502e90e4665583910e020f240eb85e30e1614fc49843919bc603ec0328e2f019603248f0813d0e9a1d4c8c487ad22da1d146fd836706d2395c71c82a506320e440ee8257044219dc32986110d2a39d23a2cde30052006c20880651c5e02e403b93331b724c2424e80971cda39bc1418287095e38fc79180e926d9127e08780c7004a388424f81751bf5127e6f18149021e38843a28db901f632ac06580b90036064409e874d0eb2026404b900b093e4094489852927b239b41c093d50e0239c42f190f0a04b14fc1c087010792178c0eb449f893e1284737843f1cc1402e6f18149021e383c0ae817710911d166f180fb284637ec0c887452679388698389130a7e16942da884f051324542b1892084a70c2c6f18e49021e10a405c80290036402c8128e6f0292205c29785510a8a10fc7388e611c7646b42f890e124da395c1298dfb28464c1c2c58381012e498a129cde301f6019471792a90e9a45bc8c482a50172006c99e8db90512025c1418e2104d238e40ec8252a67b010c0bd811aa4db0d9c6fd8de301f602e400d8381012e36e4021817b2682046c3a4875aa3c3378c0cb81911cae0d9c6fd50e19c7643828d6c6e90bc605744344e3b8052006c2cf8e3aa1c332ac38050258616378c80590251c1e051407d810f0852032c05c84ed090a16840ae854510b214a424e8db9208b010c06c926ca04b378c2f0852f1ce1402e6f18f7d8a5e152c2a8884f129d3d762d185030a4d3d6e0328f278dae18ca791c299053e38da781c31910393bee0a58dc9a35a01a2532c72500d123a6139808e910316cc3f987548bb7076410c43c79b8e3c8421b8f22861710a406580b90052006c18583c70bb617ac24d84110b3e13aa2f5c5e71c92111483945e7887610b472345db8616176c2d2853f085200a400d85e70b42167c2088025003617ac099812d06b2402c489855d126117ae2f58dcb088a3c9a2f5c43b085a37222f3c3c70616176c2d2853f0852032c05c84eb0b4617ac7c385e702ba0d7c0eb45eb861610a41e380cb017213ac2d185db0b4a14fc012801b281204cc1ac85e7885223a48058912878f0c2c2ed85a50a7e387c87083c728ae179c440842911d2111422590a51efe147c29789128bcf16941e3853f085223a421d84330a5a10b4489851f1cc90f1e012801b0bde167c8f0430b8bb60c2c70f90e1078e17ac53285a50a7e10a4219852d0bce3e1c49481592679179e29f85e68bd720942d2853f1cde378c73985d10a5e24a42f3c5e90bd61ba40ac89310ad2216a1e3ce1f0b4a14fc21d844b1efe053c297885b06c2056449885ef0ac624a2185c5e70876176c2d2853f00ca0c2c77d8f5a8617176c1e385e7061650dc2d28429019602e402d8f5d19ea3c0c7b28445089e4da407082991ef63e0c12190d709da3d5c7a58493007e055c0c78f7d00d212e43924f5d8bb6169429f8efa9c87038414c87f90e7a1c940028068861710a406580b909e2179c1e385db0b4a14fc032843b1e423db46b6814f0a5e216c123816321ae0e0418545e78bb6169429f85e7281a39222f3d4370bb616948229369078e14fc21485e71bea51747ae870121ae1c2c8124df59bea10e42218e608bcf16949b4853f284232ac71f8de30a5e1c0406480c70dd21c3c2f3893111aa383c2b483a51c86216aa10c5a50a7e)))) (q (q (ReplayFast.packedGroup 6 0x25b64b6866912b1416e2ab855915bd4146581904f8cd22c22824c0e3248d01c6071807099eb039467a504381c64faa820c0e9059540b6030936aa04b13149b9432381c60c8a810c1992581407625f92aca0270a948e34847899e211a474c04511d138ce21d8e32a01b06549ea500b8b3a4eba7fac6b727713fc631d935a9fab03749334fcd855e4d8a7dfc0dd251120ee073883a906f039441b4835896e20d2419c063106520b601d882c9b9f06946e74fbd834a212248ac0ed122910469ca8410893f010c24f4f99871645327c3c0ef01313e060d0923c9047017c411481981ae206277ac2e51de93dfe385938286bf0d7c9bf4589834a16227bec04d24b93dee02782109eaf186c38a4f2b817a02fc133803508f93c8e26682b701a53bee17583309df3193c8774ef586fe0dca39cc7390006004495a4ef3a58a0872777c6af0c653b6e0a594429daf038438a4ed38d620cd2756c2e506fe0dd2211c3db084539de077809c9ceb09ac1644e6d89960adc32e868e8e2b4b1438a4e6b899a069c2e44e6383ba4f2272dc053026538be7178c7b0cde2f92717c66b0cd22f72646c59f0a451b2e36586c10d8e3232423c437108d209671788249c770de413d9124902f38bc40b8e7c9c5f10ec7954bad97624d545d64e2d83b20a9410c4e218a0a16426ffc6b323d637e62fe80369bd30e841be83789bc307a48974dcf8992162c2e44dc98bfe11c4330468d83c208c2345c68b01a21a326dbc261051536a633984d49253473c0b6491584fa21760288096908b15242a7855518050e461c889150a9a244a1c8c5590a8e24a2185c4ef08a90a2642e85430ab2216c43494110a7d094e30d93de80b70c2c02d8253051210ec0878429018e02e464c8433085a379c6f08e5b072237946d494371c76211429f925b1bd214b46db89310e1617b41b081cc9b6f031c012855d1c42249c2ba81751ba5211608785e102ba37540a9884499eb05f467a4db58b46149a6d5c6a30d3e15024a7c42b1cf522662b985c49093162c0ba441b8316039439e428980b610ec14444118a7e032c063894e8513016c185810f086610b4298841b1cca212414489290ac62262144c4290196031c014801b0a7e0a24208894fa60e172244cc253085222647c3484980b610b4219841b1cca0c2c0a4853104a6043c2148849129e51441b0885a929f38ec657810f10d224c40ae853f272a178c43d89210e0204641bf88b2909310a402d842d0866106c7328e3b06160524298810f0aba3884a28810f0196031c05c80250036216c489892702ba148c0ba8dff266636f49ec8097013239dc1c0857521a2178c73d441b8616052402d84390a62094c0878065083606a4424894f0bca17849df853f11aa0d84498855d1226148c35486b11b560ea41c48339117e0e2c4994dab8f6e20ac8de8932929f10a406580b909d60a24494856311330d8449842898a7e50f42d2884f0512155c2ae894e9093216c29f85a50bc236aa20dc1490a6210b407d810f0852057442d853f0b4a36ac2da88491c1a062c09e874d0eaa1d3c39987cd0ed6106c44c48498722508c4244dab90ba213c2b18868909336ac4244899885a10a406580c900ca38b444c88630c361a4c7354899819602e4308842709da00241ef8485093e398c24a8db6883714fc2168429018e00a400d80a70836218ca1f86d710b214f42ab81bb02ee162420a8df8908b05f442447458d521ac419c45e7818e02e40e642538616094c0a4805b08763772129ce1f00b6179c21480cb017213c444c84850616094c21483911b6a010c6ee80fb108a38243a2818b093e14ac39a874f02792116129805b0616043c2f081610a7e211244cc25300b60c2c0878429019602e4014801b09d610449ca87450bc20584422ce4f0a5a216a3a2c2531bba016c185810f02b646321c8c0cb017248ca1b4c199066f14d409e42538876016e129830b00b63db40a38369021e10a4779816127da178429f8e2f20fd016e1b48253061610a406580b9066e0e4402d81550896113c82f906309da372476d80d7007a12143a2872700d11d1606b8f6500ca40b401e8733011a023c121817b20263ebc138889920924a4c1b7831920b5016e214839106d20c2c12980e11b9e051c02d87451b92500414c91a70e4a1cb48bd878f0486514c0ec821b0c22031c05c801b012e09a416283a3039a0d8432847458172006c3a2809880b7373c07d814701c2043c21480c700ca016c4228f2b1cb6113c82390af0532469c392874b2552427c1db923d1cda42d272dc0290036124c2e39307082121166e7814701c200f42148e5b2802469c39287270e961ccc121884508963bda422c0290036211424284129cb7032c05c84ed092612140a380e1007a01a439287270e961ccc1218e5b053221148738e74908b0234047817b11d209b44228f9906de403273ac05b1df23bd4736c1990971373e070803d0852112c0aa844f1efe01a47c187270e663724756944d090a023c13982431ead372605c801b093a026267ac273011521167ab901d01f64aa21c8c36904a60c2c42283372566373c21480cb017201940aa84451ef6410407d91a70e4a1d2c2788f7b00ca4104954909921ae17841b390a71f7a065494a4337866e09141c84847908e110422390b2908f429422690a8908b112c22290a4866f) (ReplayFast.packedGroup 6 0x18f4644446188c22f2aaa3c70f25e155162d28f98aa875494186554187160e9aa9fc0df00d954de1fb9536aa7b2b0c0fd8b0aaa7708dc19a51bb8d8e16b427e91bb0e0954e605f85ccaa6f0fd45c355358ce2225aa99c4f909fa2fe2611c4e509ba034a4fbc9f70aaa308aa98c54d0ace2792a97c54d17e52a463378a9095c719bc5714a998cde2a62a96c6d70d6637e62fd8df8a9db17f4a76552b8a8e30aa974c5ad25d154a62028526aa4f13e4974c829104e1f9c86292e90af15496102820d006d548e36c822d0bf618caa90c64d0c6553ae36d94eaaa3f19c43348ac0aa3b03a4a8dc29d233554663348c70aa2f15842a389e2a48311848434bdb85be49025e3cbc70b5a2f6aa8ac5ad178d4ace9598c74aa270b7c08b82faaa23014c92a550f86ba52f233dc67b233552d6a5a866d0cd22adaa86c5a90b56307aa85cf99228651a24f0c5a90b5627829bad37529590d361a686eea647452c99182faa6c7136c9b155098c9e2052a7cd4f91712153c4df54fba9f62e5c2a489c2aa0f02fc2e555058aca2e42a81c0f303aa540606784eea9ff016c47754fd8a1a1aca23fc4c308fd53ee2a2855f13c553e62a5856513a50d4e386835321d14e3638685430aae156c5cd938d138d53de1a586f0a62b0de498a8374a9eb045c17f54f385560dcaa78c4c908f953be41788050c3d53b61138632a9d70d2419a54d183c65342a74c34525d9539616f831ea0b71b643194aeb95d65382578c5590aba15844e14aeb8ab6157c5d44adf980a159c4ef4adb85be1b0c18e4ad995b22b7c580855715e12b6656d905b0ac62b6256dcadb0aba2baaa70c9fb1392155c4ee446b898a11ac251529980b6214a8d3d4e5234e4a64a7054e7a9aa0dcaa72d4e929ce5392a74cbf1180615445c554e78a8e15745cb54e59752151461454e386b6058aa70cbf90a962e425a0c6bd0d861afc5a0422b8c6618b41158690a9bf0dd41bb808129a9537603f808106ed536e2b3854d0ac62702a6cd4d90aaa15a45cb54d9938615444f154d7817e1712a6ac2f105e600daa00d4010951534e25480ef09e153461558266a99f03442e25171823645c40dd54cd87c211f2a65cc910cda2b12a64c36121d9531e62b866d15595316647866d158552fe27a869b297d530e35486eaa7f34fe438354c18b5a50aaa5fd1550a4d52f632593a6a977192c87654b98f6a0eb2a5bc27528d137fe01b82f11bfd51b6990839328d94c4e2cd931289030f8424053198a064c62a5acc7b0ce22b02855d0ab216210c473d54b38a9a158c5cc4c1b8b52306aa58c113035e31f2a57c5ad0b5230a2a41c2eb2906040c1bc54ad86f20dd415a8266a9570bac7fa44498892110c21c90a4a95316b461154a78d5e0dcaa52c5511845200e401861ca9470f84a50c0550825527e36b86b2a93b0bac1ce8372a93719ac58d5499836a4ea2a4bc59b0a0a015ca4ac0530a4d4ba68af816725d1524e35a82eb0daa1aca390c7210dc152461d08372a91f0bac1bd526187164982a46c0570829522e3348be0a91319dc3628704a90f06d463e54858ab22ccaa41c2eb06f2512c0ba54818da61acaa3fc0891dd151f634f86a10c5949fe0ba927f06ed51ee41481130c6951e62d58704a8ef2004413525b85be1b3438e45f78bee19dc92d515987124562a3ad46904ea0e9aa39c2eb0db20cd2a38c6d9265d51be2c686b2a8db378477d4a7f83f629faa29c6bf28a551ae33a9340a8d30b7c17c53cd87ce4f32a33c5470ab2308aa32c6691491518626580d2a8bb0df4175839306e92ac63388ab0a8b7013c04c4b758cde2dd2997c22d0c6531f61c5932e87571d9c3dc81b50702444c1b9816707124b441d58085057e0a3a5eacc7d18be19bc5ea4c7d8cd619a45e94be797ce31f2a2cc66b0cd22f7a567c66f159d2d4e3348b52a8af144c0b98590a8a718ec3705151a2a2146a5f3c66f17cd30be6318543185d514636b862ca89f19a43358a3ea89b18e441c527f82ea49faa25c2eb073e0dcaa20c373034605d2a1bc7610f6925be4b7866912b550b62d184930986148428385050905509e26184f0a84702fc2415421836a06bc4fb54118dae18da923c385248d50363208adca813190451a54018906130c25549b7936e28aa9f5c0cf0741487e04185210a460f8490f4c1b8b56306a9efc343065d4f561c2925ca793040c09553b9a47a323a9d7c05b11e94dce5dd8c8b0c7a320a9b6c033004604c29b5c66919054da61c4831c85fb0b7c17e536389c6034a9adc1a907514d1635a9344a6ab143401b53418d920e2c3835233a46620fa99ec50f006d4cc607984f0a65f1e5c8a053198da614da984c39f06654b06127827b04992ece33b8bb2a56719dc63452ad8cee303a8c6c55b23194aa633b8b06a53315342b18b88a52b18d44145289806e0bcc412c50f0d65205e4128816984b16b4612526d8a1e4bea933c5a91071498e8a0932307592d763348b5c95fb19a457e525d8d6a4c6292dc41d0c39491e1698292a47b19a46405233905646f2912ca73023230528fdc19d01a5227602d889ca3c7155c2ac8bb0936f06c44db51e180b623928e7c1b502fd471e3268630a35b19a461651a78aae15642a18b9ca31b155c2a189c0a25f15344e950f1833a074a877c4c11421438616a8292a15319a4534509b8cd2318282fc6691811)) (q (ReplayFast.packedGroup 6 0x15342a7898110d6213c0ac852f0a5a174c7a547f78cae24cc1e089490a9a153c4c0886b261e075e0eb81628caf009400d81330196031c2e583c1129201944378927109e195c45289310fee22fc46a88cf215a40e246ac10f22be515441e48cf8fee56942b3835b10b51fde03288cf0fee0e24439c2eb06711fde02d88e722be20e42b388410c72216c3fb845b068a133c43988d5036a1762467c06520fe40e41979599071220e486486171259195e4378927109e233c469893f109e252432b854f10d1195e06580c70b96457427e89490d8e213c08788d711920b7c8a08793218a44e438e8705217217cc32b867508be19844b948d7909e25240ac8345288a241a469c54d1291233e42788d3129121be43788cf125d234e2a688b2919f14144a4854d109e4ebc466c7a711d521be4a485ab0a0a016c47e959c878321bc06480c707821b541d086d3109e249c4a485d303ae23340ae93072b3e5584438854f2b4a3c42466c3c103ae21bc012801b02560d840b1486f8782252446f854d0ab2158c43788d511a6233493a88cf0cde235a437c94911be15344b083c103ae252446f85670ac61564012801b0db621bc095841110b121be29f85a5004a006c0ae813311c221bc45c92751175238647b9275121d21be032838b1f324fec41c8843057e18e43dc824b10de07cca8548df87822524a2288b30782237c43d81d711c2241e49889490196031c4aa85cb1e9a14c47ff48e18db623244c08c7d120e046449048df9292237c42786d311aa16ac470486fa28a21baad2c8d5071622fa838d0710c3641a28cbc4bf03b2465aa2fc45f0cc10f061e095a528bd569e32e847cab4b25242a68960ab4704648a0496180b6239c354839111fb1e9c47e485f8cde217a495c40711fb23f4337892a921f243c3378960ab43194c34750ad86323dc24a0c4312159249e4a489410b5616a4493559f90d616ac42d545f8782252402d945f109e3be4acec8e70b5623daa2fc3c128be0d6c43489310a9e2522a2fc3c11262252406580c70b9625548aed07f0a623dc24aac9810b5624c2460c8bf0b56232a1e0c3c11182241e36993af24ea23ae486866f12bd23061e086d700b623044759275120e19bc4aa49018b461482460c3c128be016c47786db24ea104408788bb05be2304480915d28a523063378958917722ec33788c0a8bf227444fd275113e19bc45343c192920f04a2f80250036567c099959d02c1567e2ac8858ab3b15641ad8858a8bf25242b383c18196031c29f85c90da62524490945f0782156c43443c18a7e1a7c355815d02c20edc1e083c906ea160c380559b828e051470b559980ca4a8e35786a706691c4e01f871325454b661c092d8a7df1b649f75597a5b60984a535595870e0b8c19f830e99eb010c67a50438962410a820c29d2081548e32695229b6f0e046db48e981b623a2610c37f18414d7601a935ca30f017c8c3530d8e1e4c3295cc18d2571493614f924ca893017ca2451978c36465c12955938882010403555918efa1cac034800704354ad60a59043086e44144108015000a4ad2a12c077284952e613b93792971563e2cf85f0a6370e1c98d558d81e646c296fd2df0dc1562e1589360ab13516464755878b524532ac2c07d010612a2ac1d4e12ac5560635486ab021955fe11281f0aafb1d643934c358d7a30d2abdc62b0d65146e27c851a989716942f64aeba95e2bac62554fd85d627ba5adc6db29f91b2e3658b5aaaf3067c98a48258dae2092abbc07f01020de23d7c0830f5d55d62e48dcf2ae7069c1ba5571898a172a7eac2ab0562198a61dc0471fa93086172830e88c330842308c3a8f5f0f8401b46838d061ec43d7556f81f604f2ab6c3e708f51e5e3cb82f8aa7302eca9c4c358d9630d2ab5c2bd0d294bd636492f4aad314d4a1253b785c64eda7f4cfe91c114686a3491a125e9559e36c94e10d65536e156862ea9b3536ca6c5565886a113472455638db62092174c2e705d200daa70c2ed29c148160289204aa0b2a3455a85571541538617780369c87131427549c3938626fc2b38b8a938715842ac89c2980701847214aeb8b5630824a9caeb29c25414601494192a625042d38932aac3248c2a18932aabf1b6c28782ef0d6553e62d28b4a93df1b6c19a49e193c227bc2d689e2a31b4634a7c49f593ea55762d389ecaab730046138545174d1ce6031873896db2db42d48b72a4fb1e8c41f5233820a041c3594b5b8d7e30da5a5d23328552d261ca927c936326c4aad855f0a8a27b24d8cbfb13be154c5c949af936226bc2af8545136526c65ad8b490aa626c24d7c9af0a922d2aaadcb9f0a92272aaacc01b0052105c22c4f3d95ea154456e4bf58692058a4ecc55513b527164e289d893bb2774aac855f0a922e72234c46921e92e3660a8a050a9230fa234cf3d08d243ea543ca870aba15844c84a87950e15a44ca49d38aba15a44e94a89971a2a242b48996971b15442aa899095372a6c2a38561132d2a6e54d85551329279e17b851a938b2e344f3854513892e6636b862e971b157c2a48b9893b32fd44ec8553171927765fc89dd0aa62e42aacc9c90a8a27aa553caa1154e15244cf55578d823102aaac1fb1501554e35e86c3168d554631d8b06aa9f1aa4290554d8e164ed261ac6c51869552e05e80bb0741552624390489797) (q (ReplayFast.packedGroup 6 0x196e357865b1bd139a6a9283108b0310dc2158e68892f125c2c095c4acef008401a8414acdf140ca4f4bdb8d862f6a96ac22d049d25ae041808100fe0ddc1bd86ff0d6216524aed66f12ba4b5431d896aa7834f047cc5675810601f4253567380fa020437c8290ace30df4abb566fa4ee25c2b34c6ab0d5e18b293cd2790cc953de7f0814b1ed150c636a94f69e130bacabb4e1d810201fc17591129b67030c05b82da9b6350c47844daf9b6238746d7826b1b65387613682711c394b56b3492d512f93bbe3558eeeacdb04dc77f566b8b9616642ca52d5a5aa4e944b852d58186030431c93b107424b52b34c97d2ccf1b5431c94f6accb020c0408666a60705e40dd52d5810201fc1bb86f90dd548461c292d49c6f020403f837f2605386e4199211201936c66d88e1b04e638dab31c38104fa0abc1bc81a301a5598601b817329bd597e13083811b6e597614880ed01310b861b886b282230b8408882faacb71a8434f86b50ca208ec31b5651996659446ce5659a3922062b2bc6b50d6e1ae4b01cb0b2c063052b2ac6370ca14cbe350869f265d594e31d8a00aca310dc6c8564faaa22c0a6e0c7fd1b821a64307564d81c603846b0564ba40e18ba0efc1d903be0be210ec1d9043959262668660ac8f1b0c8c99468ac8b1f0c3ef5643a426235aadfc49501de56fab20c261264116ee2dd80d2ac7f0a9c14c8d66ac7b0764b1dc299043558e6659963784863292b1ac10f02b958ce909806eac6331843378bd6ac5f126420b560188b2116cb00962d893a3eea582c6b50d722c12ac9c0e32b2558ae2459048ac5316f42f656278df61bd40e09505834e17b28f1c6c325bd2b6635c86b50d6e2b64a8281fb1816478c63156258c12542ab11c561138d588635a86b71829587e34f86a3034214ea2ddc5bb0a7d5876b08856113fe584431d9618ac3715642b089f8ac3315845005617823229b2590c66f1641585614594b4ac270d240b05607ac12581ab08c6b72c1f302431d8c0eac1b1a7c3518537098a116a582cb05023229aab05c6a50dfa55dab04c69f0d4614f2b03d6070d722bd408c8a56ac0f1adc5fb56058ac22792b01c11714095806077845a93eb1bec37a84e7038e17c2467c049119d27864f089f513f957fe36c8338abfb40ec7b9831920dd1f1e0ce87c6abf70d7496a55f982063ef22c3c28b22b23bd21f3c3e70b0e120aafbc64d28a157d612e9112a4b3008492c55f381c2475204fc04d013d560eac18036ab171334ac55573834a55caaf8c50b2ad957be02e805f00c6378aaf6c19103123752ad8c0e12b6102d602e80e1052e02d28c2c3a5053646128eed1dd23a957ae36d853ca85716a4a15517181f6062c8b855e98b3205d2af3d3950b3e579602a8520a8df51bc1bc511584e6036c88a55e38f1a0b1a985c04d26154a4619e9290abc3020415b958c843f0a9410f55df88de0faa7abc4bf1ead577606b806cabb7168c29453c1a7ee4ea2935d3c10bd13c267848e969e271a4493586929e133c4c0bc8f08abb30e0c18483d6abaf00fc035540b82ae502a6edc157029a376aaeac70f2775375e0ab814d1bad574e018812aaba300ec04555cf81fe04f2ae6d2330255572e978812aab9313242c593d6ab8f3cbc21b8f2cab8b13249eb55c38b3e17b2ae0c57302e947768ee82c4ab7f130c27655bd8a6215b2addc3df096e1082adcc03b00d556de05d80cf09d9533626194ccab6b007cada4eb380f201dc75955b58066104a8e1c18b238604eaad9c1451d2156c614b82caab531c3cad455af86fa0f42ad6c4c509d956ae24984ecab531adc9dd559da0660c6483454138daa0d2ca09557d8e1617c292fc0e724bd4f8630a93e10f02203c3215561a59a1084514c0111367005c8b54987936606dc0da8986936726cc0d88a288cdb19b4340545980be018419044ff8e9e1c6427f956ea59311cc964545581c24fcc036544580ae4874108541d80ae0842988c70b10294c3e36986f0a4af0ba401b811d061d47be1bf831287d31ab42c8859507d253c28d0c4c908f5463e35886ab0a752a9e54d8aa6a2bb168c2555137857e093a864c6ff0a4542e60df839b07993d361c18f4ca15b0b4c6db4fdf88f2163a7eec50f0a79200e401883e86770cec8ab4f4d86764a42788c0570f5d3b5e24a93109c431c2c3754be78d9246824b9c2991dad2586364913722992556a2c866117cd24fe0ce807f01e6463a496c0e909a924ae02e91ee924f03a416384d5121f1f643c84907807a03f40bb80df02d655f403548eb833214bcab748e1897a4f8a46fc0810566034a46bc4b707be107a3a3c4c3092a39dc04c8023009e36dc23e43bf807a1d1a1d9c3bf07661c0246ac19924ad233e1ed842d0a320fea437c65d23e5217e07784c3092a0264011847a90ab3f7c7ee85351e891fde2cd8e208caf038403645d990be2152279c1f30c7209321c8c5f925b50a261e089490cae0a240b0839109e6153c434959f109d13ce0b0893110b61bbc386941c872305842a6856710b50a263fb82890d7a252402d86570a9a0e442b388e7260e216c493815d035224ac22c84550c72133c37084f30bb10a264a487f7051216ac42789788513252432b8931109e249c98389130ab60d8414447f78fee21bc1b0898090df234c49947f7926625242a7886a8caf195c3fb89331292) (ReplayFast.packedGroup 6 0x3a641ef84cd1d3a131c74d80ab016603e4019801f004a00ac65b86110c4e3a7c21a84210f8a1d64a6a900d0c52042c742469180560a5401280ab0066007c65b94d50d221a3c314c6292af51a46019829501f20cdc289810b0a1e3a0c2418e851d321a543088e971c36173474e40ada7ca37841bd40ab852a3a2c1538ea101561a44745829f1d1a0a94749836f006600ac012801f29aa02ac1538ea1066e02b474e84670a1e0432233d66b0a261732056ce8b053e3a341538ea10cba3a6432982a51d260dbc74280b301f215d4806875d0fa6119c1ef8e9681573a2c1538ea109963a6474b83df099a3a74012829f1d1a0a6474782a51d2602cc05680ab01f200cc00f802b29aa0dbc1b28e850aea40343ad875d0fa6119c3298e3b1d12076438c803f1b4d48361538ea1066e131c90651e9a3d25a7a86ec18f21b95b7e0cb805f2ac21c9400687f9054a0a6cb648e8aadbb184440d8e96adb700fcb6cc2331d115b5e41d8e9ca3630ac48d856d58f0245ec3e68725084200240375449a892107a731d16d1cc557ce39787d9107555860718da6a52739b474c517d885649ca809c5311d0538b618c8e2c9db7185c74b43379b4e3a5c76d8e9303463a1403b819f1d0e037c0d38e9d1d064ce4b6b83371d3e57cc7458187097a14d41b48c03220a3a3c39591d52ac13b6e741934d2be63a2c18c82a5066e3a7c809917d1d0e037c78192931db555861208e88a0271d4c8b695f31d160c6419b8e9f030e510c71680e11db73a241208e8e866f57cc745833701be3a1c0ce819f1d063a147498319269a45f48099105000e1cacb6a43379db657cc74581871d2e185c21e9561054a3a4cb6b833722ea475ab6bc19f2da75afc7434edb814e3b6c74e84bd1d2d3b6eaf98e8b030e069c0d08e831d263b6c74356cba69a369aaf9cda7269a57cab56c0e11b4d57ce74196cb2da63a74af9874b2d5a3a1c0ce933906d23a5ab65d5f30e963a5c19bc1870346069c7419339066e3a72af9c7251b4e5b2c74f823b046e3a3caf98e88ad975b2407096cb23ad5b56b65806ea2fb0674741917d1d095a6eb4d8e92ada7069c0d096ad1d0d5b462118e94ad9f08f474556cd8a6a1092b65c43d1d2d5b26aeb8e8ead8f270c74f56c59b4e3a4c1d2829b01be5a5c744803f23ba09a41358e8d03d242ec1338e970c2219749638e98ad5b369c06f8e932bae3a3c41b878d2d2e46ac8ea8e88abaf08e4748540581c624aa151c2a31d420a5c74796ad2bad1a3621e80b3014a0a54032895d07be501430890bb0d1a3a347448297007e3a3c03687250f86107c74185352bae43dc74e5405814a4b1c01f96b69de710f430b8ef2844309147484013832e017c18c9405234a46a43bd801304415016006800f28094f4e15c94cd1d151d4614a82ad055e3a2c74981dd063208843a893d2ad875afc0de56ad9b4e3a5c3138e9f01aa00fc21e806d0e4a1cb4b56878f1d1e5a7614b969cad5b03d474d96ad01e23a1c07a8e9b01aa02fc05d874b0f8600fc30880791d2e10dc191881b2d4214ac00a872b0eda5b0c05782a105463a4c7508e83029614d409d8e9d062e49442e583a30b9e06f2b61d1191d0545ce8b9806cabaf03d474d96ad1d2e03c47438da70296062c03c805d01ea3a6c06a8437256a14d4aeb8e9d0e4a46ac3fc96af05463a4c9378ea0ad830ed492856bf82963a0a9a4c29726915af629a8e82ad535aa46d35563857232dc01881092d7a1accab186d704615af601882b90c525a6c11856bb8f865a6c85d8e970c22189c212843d1d3d437625990dcad73055c8eb566b834e1974b3585ccad6f3a4411a8e88ad6b005400b813d0ea2086ab59c7c90f9644148b6813d0026086ab58c18d05361fe2b57c07905424692906c299053e3a3c9068e8cad5b12c474b56ab843245cc8eb532da3d64cb2b54c4331d1e03a401f806d0e4a1f0c5788ea1099a132c74e8e990a5a235ab53c26b1d195a969a58da72d4710cc01f96a181c601b2b4fc0e909ad5a7613582c687cf13241f3569b864e3a42428c07910a15a66746836f1d0953366d3920181d20a9c21b8f56a03b3a54409c49329991f3e741934d24011e269378e930d0b065c741466d853a03a434282c70c2612c43c488130cd91e2614e80e90d0a0b1c3098435101619c432146858c2610d414e80e909621e343c4879123461f3c3ec9325084a4074342892d09ae0f641ef85ab0ca6121474c94f11d392bc6747829d01d210dc7ab8e8b15e25a5e11a8e9095e33a3c5788e9f086e0a7425880e91d1200fc03687250e5e1f3c3ec901d0cd624b2578c29d01d210dc7ab8e8b138708f4748465b857a196cab546258c360f6c25f84268c471894311495392a6270c57885690ac627524e6c30d22ae014c09649939326266c33989cc953319c454c49938ce219bc4c956958ac2159c5ff56798d1a09427aace09029e3d1a77ec14f02aa055c77e4ea9870259e2752cea504e209ac7544ea59d4a09b47aa569399460e946534a978cde2a5ab48c14b027d5a3e6d2968d9b22186c6a1568b80ae105a9c3c0d7270d5a260268132ac5f014435b962ead0f0154099562f87c258ba90ec6b700424872b42d6850c2a185c6c956859a8a184c69d47378e6e1352b41d651086a5a062268caaacff05c4756567d8e7a5124b3dc015083d59e688981a306e5))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2401f806d0e5e5ba449587cd0c2250ca428c23d1d3e10f46d347518ea23a1c74b88511d42186c74180ab1452037c6d34a29833214d432d475190a23a843a88e8f1d2e3a0c07c8a29055e3a4c18c91f1245a2352514c7511d1e03c474b88511d42186c74181990a6a119c74280ab004a0cdc514956120423a6c18c893f1d263a4474c83b5106607340a196b294533a5c4288ea10c363a0c0cc85350156196a428c7511d1e3a0c0cc8e970a6a02ac07c8337056226cc241873d235221440a183191d0e3a4c1dd929e8907119c7428033090521463a88e8f056226cc74181991d2e14d405580f90e7a052c6d347518ea2369a3e9c61b0cb51d7691692be8ea35ab474181991d2e14d42338e85015600cc32d861b1d421d44241c07900f63a3474c84cb0cba05cc24147519d0602ac0cc8e970a6a1cee07c934d0e79196e9668a29084d119e74b8e8300be02ac03b8191201a3a2c3ae8e8f08ce5ab4308865b1d3a14d425e87430f9a1f4a32dce1b1d2600ac3ae8e8f10a2009419b96ad0cb6034c3a88ea1201a3a2c0b38e971d0600cc00f873b096e12c474c934b1b4e3a1c40e831710de37a239dc02b0eba3a3c4288025066e5ab432d80d31d06064403b816700be02ac07c8033003e1cec3ac94d502da04342b9919c9c371d74747900d1d163a0c18c8e1a8ebb1d44750900d1d163a0c0c880771d2e02ac07c802500560cdc15889b30cb6034c07880f51b4e3a1c74d814b09623a44ab491871d3a0c5c18c96c11d25196e3a88ea11d06064403b8e9700be02ac25684cb099a131c3a18e991d3a3a6c3e6865a88cf1d447508e83032201dc74b805f01563a3cb5696690e861f3423384cb099a131c74c8e9d1d36196e1ef85350866107a233ce8f1d064034745958d06323a4c18b885102ce00cc00f802500560cdc6f48e83196e0cdc0b395810ea23a8474788512b1a0c5c8068e8b06323a4c74884671d3a00ac01280d32d5a0644055807700be59a439d875901f24f6c32e875c88cf00ac01280d30066007c01893db24a2196c1d794d52512119c1bc56699d064034745958d06323a4c18b8e8f10a21d4475081671d2e00cc00f802500560cdc25684b701a63a649ed865d1bd353546f4558d9d1e21448068e8b1d2e3a0c012802b066e563425684b101a64d2c6d3881d1d0d56367478e1b1d265ab43a88ea11d06064403b8e97015603e48d4853523cf49bc74e4e1b90a25ab48068e8b2de23a5c741802500560cdc25684b101a64d2c6d38f031d0d2146b5687511d42403474581672b023a0c0c88e97015603e419b80d1057a0adc7498e8d06325b84b78816d097a15cc74e8fdd0b991d468068e8b1d06064474b80ab0c3612fc70d87511d1e5ab48f3831910a23a4a3a8ce1b1d2e4034745861b1d060aac74685310ea1386e74b900d1d16186c74180f9004a00ac19b958d01aa55840698e9b098a130c74e8e1b1d31563674b84bf201a3a2c30d8e83032201dc02f80ab0e821d0c8b687cd23ce094c6d38017000e109c09b917ea3cf3a5c25f8e83032202ac03b900d1d16186c8c050219d2e3a0c07c802500560cdc06a956101a63a6c26284c31d3a408474c500d9d2e3a0c07c8025005600c419b900d23ce0354ab096ad1d363a3c15692072362486c11884c31d423a7418b823b1d323a7c3099020a3cf059c806958d1d06064403b8e97015659a47508e91047a3a7c6d3861323cd59a603b8e83032202ac0b3900d2b1a3a5c07c8031057608c418b96eeab1b3a5c012802b00620cdc25684bf097a3a8474e82bb0462034c177810d0a2646762879538a01b059c80689c32cd14036b798e9b02ce467415c96c71d06064474b80f9004a00ac19b8627098e563474f80d31d0e40343928da70e96052cb4d56f3845a575c7478167233a0ae4b6386111d06064403b8e9700be02ac25886910e821d0c750878f0f9a189c74f84352d9a0b2c74e83a324a15b1eb5689b31d1e08ecb34519da33a5b1ab78ce971d0601dc0c880f901565bbe29891a8a33b059c74b8e83004a00ac19b86392cd20aec4d996ef095a12c40698e9b2696403407a8e870e4a3a3c6d3874b233a052c18b96c4addf059c31c9669057626cc3088e83032201dc74b80ab23ce369ab34d5812cd218b4356810c90a30abc15a8e8f1d1a5ab442856ed9d060094015833724f603d4749920706323a2ab75c36f1d195ba605590bb1d1a01e449556e78cae001c10c56e5abae3a2ab71d34d23ad5b863ad877b03ba59ae18c8218aaf710ec7ab4e3b88663d5c6d349b3804a00ac19b80d52ac2034c2638e9a8fa726cc213471ba7ca099a348c4bf1b4e2bc421b823b0e36184c74f4425846e3a22055ce8300560a5401283370d221f4c7508031015638ec118868701a6189c74f86111d2e02cc05780f92af659ac6d3843d2d3604dc0a584251d223a1c3e682350e5e5a94744569b8a6204f2b35c531028155ee0158295004a0cdc34887d31d4200c40558e3b04621a1c06986271d3e184474b80b3014a1d5488287cd0e56403421a8531084940369a58e871b4e052c21e91d69c7702acaeb8e8f05365a6a3e9c7d301551a4605586911d421f4e14e96c88ebb403474c46958eba0502348c0ab052a03e40188691098e13342658e9b1d2e3a7474c869504620c5c2198e830a6a23543aed10711ad1a563488e970996) (ReplayFast.packedGroup 6 0x3a5c74c8e9d23ea01ec3e591a30f9a45b439792c7007e3a241198e8b1b4e0cdc8168ef323ae3a4c18b96bf07420eec743477f8962062c0a684330a621dfc008967c8eff0534219818b0a6251223a9ce971d160a640319561095a533475084cb099a3a6474e807b07be10cc12991a523465af420f4751857e0784b548e8884a706647414017a2f61f0c129801726491ceeb5691ab2dc51a4674181970f9d196e01f829d2d5a3d5c0368e8b0e4a01943c18337053a4c9c7ab8e8d11be3a2a313ce6d00f63a6225dce911d3e5b3c74f82211d1e3a4425d8e872d5a018414c82431b4e3a240ec815723aa1c94396878322f61e3c10d88370c223a4c93793491d3a3a342419292897703ccb5684c70c4e1a4474687250f06196c74582bb09751a466d396e308763a5a32dd17b10fa45a43088e8306323a4c15e868f0ca64932313cda7066e578402d8e831d2e4d3429891d72426235c74c8e6d0cba184440996d089770cdc032862711be08dc3478e8d1d12194c993422184423a7a053c4ed0b4213c2052ce971d0614c49a68e8312ba5ab474795611d360cdc3128e97087a029c05180a509763a7490d80651d16185cb5a96b3084112ee9a68e830c4a3a5c21e80a70cb612ecb6680650c2e3a2a32dc43d0f921f34882872f06d2001403746259b4e5ab474780a705620ab41558ea11d163a3430a887d1d2e10f49a696d489770cdc06a95611d362574b568e8f23623a840698e97098612ec1ef8e98897710f49924483831e12e2233c0f5236102ae7438da70296029c05880b3015601942338e8b1d1e3a442418e932d820c5c3bf4483814e02c40328141a8863a2a055c141066e02ac158921a8283020c0a044678296029c0588013066e01947458e97103a3c0c25b805b062e3a4c74c91d724a21cac1d18fbd0eda4ce474296c30b9e120a055ce871b4e3a3c0a580a70162119c74584bb1d260e9405583170c4a173c8e181bd000a1dac8d58e97087654fa312c3171d0e369c05884ad066e172c2e4865b0a5615cc99c8e8512525a42055ce93074a369c055814b014e02ccb6296971d3e3a2431391dd21765a9a25dce871b4e119c74580ab0976189432dcdcf0281189619b933909063a1225dce871b4e052c25683371846432c0ae926f0c563a5c21d84b70a62270474c95f10a79119e0a580a7016202cc19b881d1e060c5c74992510746119c99c8e850906173cb61926f0eda1844ac84483816212b42e58e6b0a5615cc494882088cf004c7de81419d3212dc74b40ab85760af47458f031d25004e19b802b004a00cc7418e9708ce3a1400984ad097e12f425b84b11d423a7474c8e9b0b1611ec86a8dcf1d0e308c15d82b1057a3a2c7478e931e06369a009c4671d0a3a0c05580f9004a00ac19b86911d3a214400981411d42120c26680d309763a6c9a592211d0e3a3c6d3814b083512ee00986911d3a1d444288e971d0612ec74392b51b4d12ee74b873b1d1610cc015802502823a843488e9d2b163a3c6d389730c223a0c055805f10a2004c3a884830f12480a0a0c0130d223a7401284671d0a050474792211d363a5c39d8e8b0ea202ac71d41419d2e1cec745861b0d223a74009875110a23a0c05580250056196c0c58e872432369c9008e9a8027214439d8e8b1d2e3a0c0558833028220d4750861b00263a4c15782b51d1e3a349e9887d1d361e043e684bb0c4a3a642e38e9482830344428873b1d161a4474e8e971d0603e405195612d5a3a6c74796ed05620aac0a08ea11d1a1d4c30d8e62906b214439d8e8b1d0602ac07c82bd056e3a4c746819706324852419c8510e763a2c3488e9d08ce3a1474180ab01f2162c74c807b106620d475082bd1d26065c8ff48359066119c74286911d3a162c74c857310a21cec7458e971d0602ac30d801326e23a4c32c82b51d1920ce06888510d223a7474180f901465584b568e9b1d1e5bb415882ab02823a84746874d0fa2119c7428e970ae6162c41a8e988e773a0c74b85311b4e20cc1568e8f2d5a3a0c15c8e93032e0acc746807901561cea419c6911d3a119c742810b02123a0c05580f9004a00ac0188337196e1d4442888331d4218a424184cd0462034c18b91a9032e3a4cab181732a7120ce4198da71d2e575c5784851a0263a5a419c6911d3a1d4474b8e83004a00ac74d92191d0e062c6d3814b0a621a4474e84671d0a3a5c74180ab01f21cf439c807b08623a6474a858b0b8d1d46012802b066e0354ab080d3098a3a6a348c7511d161a44b5696c88d23119c74288d513660c5c01887511d160ae41188cb702160424314836f1d1a01e475086111d06066474b853500be02ac07c80250e7a1d0c34887cd1d365b3441988511d3256cc49f8e8693671d4474588d505723a0c0cc8e970a6a119c74280ab01f226cc8d480792dd526ce74b96ad136640847478de91d4123563a88e8b1d2e009401583371452235406a95612d5a3a6c74791b1055a3a848108de98c2608ec74f48d59d2637a474b80f91d0628a446a87550f9a1d3c3a88e8b033214d42338e850212017c055803123525abc0088e8d084e0acc308848304623a849768703126937a65148e9701f23a0c46a87550f9a1d4474581990a6a02ac11c88511d1e107cb568011235128a63a88e8b1d06066474b853501560c5caeb8e8f1d225ab411a88511b4e)) (q (ReplayFast.packedGroup 6 0x3a5a055c005053208fc7474067800a005c0788e8f05363a4c14b8e8d053a3a8414c8e8b0166369c74b80670e4a404cb5d4067802e03c47478e97000a0a6474596a52d6d00160028e971d06005c25884bf097a3a6c9a58ea101563a72007c2e523dd0016b65800504a61c943c18e8303223a14007821f1d1605040338e8f06de3a34b5b801383b64d22002c00f043e3a2c0a080671d1e3a0c00b80d51b4e01748bf8039000a010401f91871d2a3a2418b8012843f369c9a6801701aa087c747825707461ca400b80d51b4e01a412980030441095e10f8e8f001e3a0c00b8da7028208840c8819903163a1474e8e872696094c392917b1d2e48047509251062e45a4b754253802e3a0c0c58e87269603546d3844b23ad088610f8e8f1d06005c06a8da700ba1fe48d2917f18061c943bd800723ae086c20e8e96843f003c033814180f201dcb4c40679d06005c0788e87031603d474d80d51b4e01743fc8725043d003e741801701aa369c7498197001e3a3c0788e8702960504b64800f802e03546d3805d1d063a4c0cb800f234a1dec3fc872504423a2c18c94432dce0c94033821d1d2d08861108e831d26065c6d3805d002e035400787f90e4a094c74a8257007200fc744801383c2005c05e80b91b4e004c11886110f5e3a6411b8e9722ee3a7a12bce831d26065c6d3805d002e035400787f90e4a45fcb5f8e871d2208d412b8e8884a7369c0208336801f3a4c74180170172004c03c807b0006003c7468e9904a63a240f18f111d2a0cdc392917b2cd65a5c7454337802e03546d380b100d24d2cb6942539d26005c06a8da704a61a447454253802e3a4c11082531d0e4d2c6d380791d1a004400180d521763a4411e8e9f089a01b439287c32db9094e6d380771d0a01ec74c800d1d06065c00b80d50026052c1d291d50e4a1cac7de87a90e961db474e88212d8616ac1c742219d2608847458253066e3a5400980791d1a07a403d8e99002e02e47888e89001a0c5c741819701aa369c9a6813a84af095c00b413b827645d48ea433784a6003400183171d06065c00b80d51b4e0cdc74780f501e23a6c743844102964df4035433784a6003418b8e83032e005c6d3833726963a1c0a5875d02750cde15f83171d06005c06a8da7099e110407b83370e9604ec0a186250e5a1cbc3c787d92d3e0b2c2e783a303a118960588da6866f369c39280b084a70c5c7418197002e03546d3805d0ff21c94192825301623a52192c01701aa369c02e8e9b269603d474392b91d1d094e74181971b4e017400b80d50ff21c9405c80b7002632dc26795d701ee3a44192832b04a63a2412bd6a51d2d094e0f0932c84433a0c7498197002e03546d396cb2885087e22596b8802f005c74b40b180821104b504017802e02c410f401784423a2c1298e9b04ae005c14c8da72d5a10ec38a42578c36185c25d8ea0843f094c74d801704423a2c14c8da72d5a0cdc74182570c22189475084bb098e18e44ae843d106612f474e80ab0bc214c410f8e9321ee172ca238f5a843f0c6410f877d22f6441439293c5000a195a312cda7002e088474582992d5a55ea12bce83002e088474582991b4e5ab402e82571d42186c25f87d312d245ac8c087f9000e04dc532425784a63a6c00b82211d160a646d396ad0976185c21e91771d3239b4746887d22f61c94b714253802e088474582991b4e5ab4900843709623a8438a861104a63a3474182570c4e01743fc91a51256480c392877b000e475c09b821884af065c3128e9284a708847458da7002e0a6425896ad086e1c5430892011d421d4c0ee82531d2655ac39d86530f0e095a312c19923cd10962c1817484a7088474581dd00f212c46d3801705325ab402e8685234a1dec10c83191d05088600b82bf1b4e088415d8ea104a63a6c5788e96876b1e3cb4e425384420acc74682bb1d42005cb568da713863a7cb4b8e890f0a5a7432986590f1a3a648d58813257a3a52110c065066e088474d91911d323a5c1108e9b00ca0cdc1298e9d098a237c0698e8d12ba12ec750865912ba12ec7508e9f098a005c6d3843b0cb61092129cda7087612dc03d82211d36019400b96ad1b4e0ed474f84bb1d420a74129892b007e10921dac0171b4e0cdc4ae80d3098e3a84309829d04a645da110c065002e369c19b89c31d3e257422680d304423a5c3368ea10ea2133426582311d3a3a6418b82531d0614d434a88d7000a1f34397821c84433a7c74b8611095a369c22680172d5a0cdc3368ea1099a132c3438e9d1d3247d43e591a30f9a1e3c3eb872f2d3e20ec8eb85cf1d0e050c0ea83a32b620b3474682691bc1005e00b8e8e843b10dcb504017802e0882052c7750e59005eb728edb1b4e18940328e83014a3a2c74b843d076a087446283191d263a4411f8e8903b200fc03687250f8645ec00b821b1d4202ccb6096cd1d3908763128da71d2e10f40328e8b014a0c5c10e8e89047e3a421dacda70c4a3a5c21e80651d16029431c8eef076a0c5c36c8335047e3a2410ec21d007e45ca1dace910c4a1e240648337076a0e823c4cda700ca3a2c0528e93054a1a42312d6e50f123a844ae8da7066e0a9c3e780d30c4a3a5c25f88328f9f0a9c6d384ad0f9e3a5c419c43d0e291f3e0528da68f1325746d3833708ce0ac474d80d32ac2113425684cb099a) (q (ReplayFast.packedGroup 6 0xcda8eac0f52509471e2d1952883cf079ca0e51c3ac2258828d8c0d72b7142e601d95dc9daf130c76b486f899621ba475c14911d5238629688e0868b0d1485c46cb8dbe1b2a8d4c59b25c53ace03a8eb2a33b140caf3518d81de58b28c3c02f26b946162cf8528a3031324aba517f85de0cd25d2c4b52a392e8607092c680e3055c03849dd8d724eda365c6bd0d951df63be89dc8fbb16843ee446b8b3a11aa5cacb95174a16ac5d04881910255ba8bbd679049d45d60758fbaa29f014c8a7517381b24c0a8b6c3611efd45ae095812f00aa4c4a8b4c1912b9d452613695d0a287014c09550fb80a20f8424c8412a14b130cad5442583464cea1dec1a5020610921d8c3b1077a1c02737c58b21f50ade15b865d25ad39963548ed29cc3398421d8433085a3992730ce61088a10fc7374e61a14a112c730512fa83641f2894c59f0e1617a2876d2ab02c543ae3d1831ca1ab16ac8254f5586c23d52324c649274d433e33a8b4aa09706d49e05021824a102c292501d845e07c280ac70b0ddd404e2018520a02308b49ef500d8b424b827f8c3610de53e1e989881325c53d862cf85e88c3b17d431e861c9eab19248764ea7a4d613b42f44ea59d9a42ec1b94bf1991219dc6474b8ba9ee3912213c07500ba035ca1d4217898e13c209fc0d7007601a4392874b0f8601d402e8199097a0da429a917f002a04fc10b84269713199c33089d3856e1a4a3bec77d0aa2274a3bec77d0aaa15845c449d5a31a53ec5c589d50aa62fc2742ce851d4a3a9a7a9c349067a04ba780c5b50a7d0c8609b83209de709940f84edf9fa63d640a58e2a9db7091c766c2b904613a860d183a09d3f167c9a24e9da2920c7274dc1c51d253a6628592e693cf1f6c4f3881e9d2f210c384462f84ae18ba74ad2350ccd3a4e16c83d69d2312c495a4e8f831606ea746c15324bd3a2e0a99252920f05444834e899066180c898802102553a1e02a936d08293a160428ea51ea609cc7b04e83804200c40964e69817a4a72731c05524e138ee18493469c3703ac04e4de980a249c26e3c4bd0ba614b420f96450ad90efe07e83be8ddb10c46d3421d843a12c43764da7a586235a65bc22513dd311e083935495570d245554c1da19e14f2601c3550b3e049c29186b10a0e14247344bf9a3be55ac1b94bd1809a3e1a3aec1030eb92f2e0758bad809a0262578c6b905d21aca555c6d7045a0cd4358853c94cb19cc3378aaa9453199c14884cb27b118fe5758c76815f02bc4e186410c7e31e24e1cbcb190127061308381052126fea349143268126ce175930892e710346da493f87064bfa494c6f709550cee1c18f4d00a60cea188c2e3067e048c18848dfa73a183a46ac22d238d21460298160908b0e1c1049290906b071c2f748338066008c09541159066045408b8a1e906729340898aee8f9721143e585610ace2fc2410c08300ca0aeca3047d3810613249af421f843e3b7c766826b1db11f2e42287cb18511f3e27090ea8f9721142ad8bf88ebb06740ba46958eba1d4c34a47a997a219bc62647898b52309a3c2c5a718811dd660e85ab188d1d76081869502ea067434847299892543462d46958d2a040c197873b02ea06741be83cd07a21bdc1198f4d0256579409746958d2a0d1c19780650e761dd439485250eba1c3c1be932107a20acc49f8459102e27243bec9c10a8e26fa3aec73b0e5214943ba8695068e1d42394c7750d2a1d74394477585d64bb23aec5c7065e019439d870f191a1d742d092f70be2069426481cb11be4c823aec5c727ae571422d80cf25ee44a4af447298b8e1a541a3845b102e53644e44695865e019434a82eb25da0ccc36a8729033a08a411d893f07aa05d4019810306fa0f3c38781cf221a03ac23d84ab080e1d4c3a8c75114091d4e3a98f0102aa37723a9c14f0292371a3a8c7512a2e27523a8c559225d1a5617586948e771aa435883328e530cbc11d83cc8d2b0ccc19786a904760f541e6819d02ea0df408183cf0e1e148c19986d512a51a46a058f548d1b101caed468589fa4ba2336c31f0a5e453232dc1a70b95196613086668c4f402c2028625806e1804132838e897704a4a4b800e871f11cc3334337841e04a418943258dee128c50e84a8854706741298c2084af1abc353833084a7040c0ba422182fa461210fc21f209609c480a421f84e609b4808414181ce4a3a07bc383067502be5d68ff1177102ae34586930996199a033c4950139005e23692ba800b00140558e8b002e3a4c14d96c8802f02ac74595d7015e0c5c0558e8b1d06369c0338e8702960014059801701aa3a3c07b829d052e3a847468e97097642ec34686390c2218ac74c92b727d24072057ce831b4e019c743814b000a005c06a80af1d1e03dc14e829705363a847468e931d2e12ec21e91d706de1c9491c8e84815f02ac74580051d06005c0578e8d05465b62057c0af1d2602ac7458e831b4e019c743814b002e03541b78e852db64792057c01701ea3a6c0558e8b1d06369c0338e870296001405980af01aa5b6c03487252dbe50ba055ce91000a0a9474982a71d42005c05c920d1d360a647478e831b4e019c743814b01aa02ac74491d50e5e1f641228e9f089a0504b6096d68283001414c8e8f048a3a7c7418da700ce3a1c0a5801701aa02ac74491d50e4a45ec05983171de6) (ReplayFast.packedGroup 6 0x1b0c43586390dc220a43ca9141115d21ae28a801b004a04cc0ae845b1f0214fc435489b90ee046445740a3814601aa427c97906c204fa2f3c127251513ce4458671122d075e1048246827f179c43381d7113a0194279813f109e399444288fc909f213c279813f113622740b181610352043c46d889f117e31f4499489fa4ea4dec29f86bb1f0222ec22d489b913a0584093889f114904fe279884f1196244cac8813e89e713cc44e81630352236c42788cb00ca226c45189230d72230445e832f07120dfc8df863911ed226e27981630352058446d884f00ca049c45a88c111360cbc1c49473237e22ac31d88a689e7213c360889d02c606a40b0810f00ca0bd495f84f3065e234c4668f6d0a5a3dc2469c6c10a56032c0638f810b9a116c98b88bb8c72467c16f88ba919b233403285e70a6214bc724903320fe3e0483e80e307dd2336a7d8f6889e7236c032838909e5213e465884f1242234c498884f1196248444e89811182233446448d382c605844278127116606a408788db2b22260463e88c89197213c4bc85e710ce15644a4851511a6151c09fc161257e058c09f88cb0a7e2772465c8cb13bb569449948cb871216d43ae8eac827f06a42f3889d11b601944ee8f6920d240bc72288cb0c72580422d8ee11f0204fc83648cba37e478c46549dd8192031c1d048f7a1ae116a469d59110d7151c49748638a9a216a098c53f0b4a511c17a8515257e0194012801b026221ac7908f191eb6218c30d8617169523360328e651199230646d80c9018e0c5c1c583a11181179e34881430bcd22e62b085551225227646d884f275e016c03288b9065e39941c488f71eea277444288e70d82234c0d48065191a043c093889d09e70ea43da87b70f2a20ac17f84f30dc127767ba884f117227749d74f758bce23da4eed1e1257e56640328e6500b627742a388e6917322e447bc1630d224a6245cc0c70172073402d88b90352058489b884f275e236c7ba853f0b4a23da89bc10f109e4ebc36188db00ca049c44e82df233e498c31c9136a1db056ca039298918323042988f689eeb3dd42ae855112253dd6473854711c9213e9fe884e9717016ca0c48c180ca3dd2427d4ff0c9e236c06480c7017201941d086f3261e252442788c121da567c0ea81b71dbe2e2c18c8f46a1db031c05c90ec9eeb56747ba559180ca53f2a08c389282153be2fa94eea8230194afe50cfa8521ab49734f5b80ca3d6ca088639219d56361328378ab07098497583770d5e0bac0d391d125b5560628290c2aa6b0d6c0b0495faa6a257a74dcab70ce62f724a0c35b1d3516062c08e7d128242caabfc351227d55ee11b9654908f19bc5ec4581908e160473955758cea26fa1a6c6d506993c5624588189d873b0c0bd81791e293b0e00281771d8547ee03f91faaad71bd437e83d6a8930e041494eb9acfa0044a24497580ea01ec75c496592ca19a44ba556987020dcaab1c6db0a7a511c3588b5aaac342fc2934b5b96b6560a3a8c7cb0ea14186298852f20c155162978531213954a691c852487ff146402483feaa3b1acca8bc5132a2d4cf69cb850d2679545e2888036a9f714c483454f7833e074aa66c3510799401e25a84d69faf401c800861b1fad52a62f881a10bd151e632c84cb25b551868608c73187e150c60a429f8ab2305a0eec1dd053e09526e9d5ed1bde062c6e954438c02097c331543ba176198aa19c38104c20a3a213c17506f5051e0a3842693b3151c4ec542f8996569a086c1730a260432791c0811e454fce2979168a57b03849f992bca837035c7ab540d8176033c2785409a95231925cfc5a90b4e2e7a9edc5ff0c0248e29e9c6b725014f16285853aa76f04544c6811913454e9ea6a9314a20f441c8b4536b88624daa9cec079052e46929bec0f509e14dc629594d91752153c4e44bf197e2324a9b5d273008258ca905c4632416235a5ced4d913d62e742b28c28a6bf14b42978f749573129c42e84a2952f2a5c5ef867315712a5e3388a96952b19c43378a94a6bb097c300957ea6ab14240954a718cd229c29a6c2ef02194d2e12f860103e14d262d487089d3b3a741d4534786924bb28cac8e9232a1dda99cd2751c5d4cbea7080370c023fd2984ca2d15a6044c4dc5303899611ea97fcc7d228206a43c985ed218a551247bc05b11724f0447b4dbf829a36fa8dfc3a9237e46f297bc02b02554ba6019802302654afe00d8025257d4b8e5c48e2e8e9f1d3c3b552cd812a10243e752bf8266058295cc203041600da3a7c74f22d13e9e28181349f3b140c29c4c4b8352312a7c7c4c1053a063c0d9919a9e6750345854f179e2e566c7a74df39f4e3e3c7ce8f33103a37ca95acc730ab63052648d36b19214aae59d866916854a7e3348a02a53b280c949c66913fd4a4604a812a85430a941509028a51f0a640ec911524594a2e1e0937aa51327e44dc81b513194a16355853ca4a719bc641524da81229a28d6d1ad187131765758c5ca473047c0928036a2e706248b94f878b363e1a483c189120d48b6152966a8eff039c3bf522183165a4290ac6c728f1160621a8580a41b1adcb3752018c9a4cba8ffc3852bf502d603c80b4a3df03848eb51e783424a2a3a3c0ef0e8d24b625a892c88c712dc231421781ea085a41ac4e7106945f6258917ca3bf0d84a5d4337870e)))) (q (q (ReplayFast.packedGroup 6 0x6ca8b8fdf006d0a2600d8413259205cc31241d78d6604fe00d923482770474065c01b2a8503269b88b9c818f06740e640b9803601f4b448037217e0196202890080b72f2c095923b025d00a6070813a804f006ca1982610cb219943578ea908cd006ea7f801b1df204fa012c3c30d21006e1448867027e009c1a786910512009400d8027027e0d3c3a9812d018e02e427981ce804f009c3388958804f006c01282890256009c014813f05a6225c42585610822222a013c58700360094144805b025600a409f82d310d221ec49888b30226009c03283431192507cb36406585121d4c4344027805204fc169801b004e084202dc979005204fc1a7838300b60c54120806525de3bbc07b81d701920eec8379411118d0326144940710cd016e09f834f0052032c06485e71e9a4fbc120869312f2075c84b85e7027e01949ef834f00523d3412083bb27de075c00d80b9005204fc16980970512219c42c805b27e23bac4268e5090b3019476f484d854e506a2f3c289004a006c0968515027e0d3c05c802905a6025c02d858710d2225c43d893111924ebc09b8f6d1bba3aac01d90b901121c9c48687bd080e3dac2ecc3db07f5161e144858687830f6c8cb42898782179c2ec8029027e09044268859123a049c144484d8782213242cc93f05110f061e088bc8bcf04fc2f388538392538a2f3c5e7123a21364a4855912f117664bc8029027e213435c83512afe22f40b189490bb204fc22d84592ab2126c1e1484d805204fc032801b004e0b4c1ad82110499075e4ac863b12cd04c638781c907a100a60988029027e01941ad824e805325e4098884d03ae00a442c80b90512582422c80650496032c27780270936214a42cc8591126219a42cc45900ca092c01386b70b3e214e43b941c909b04c40eb8065004a006c12793af11a6214c095841087830d6c09f413192f218e40eb813f00ca04c40f983c1109a21c412388d3068622fc45781f300ca091c09f83430dc220a43ca9141118d213609f835b257d0f0609881f303ae00a41e0884d00ca23bc12343c1804a006c42c413183ae00a4012801b02620f0442cc12b08220a242cf88f508a214a21e0c1d7109a23bc45e83c0909b54d409f413183ae006c0128133027e04c41ad824310e2371477f814f10cd04c600d802502664afc3a98871109a216409888b883af00a40eb813f07060d3c38783d70d72435a0ebc13f069e00a406580c7017225240eb93ed227e13bc0e7927510c5075e09f834f03ae23144af45d98ac62392014c0290bb204fc1a7886b119a3082465c5a12a8d21ae09f84f38e1e167c97840298bb225e4014845510d604fc1a781d71292156427948c59292156448e48bf8d861afc32688c48bb322bc2ec813f00ca239c46345d992f217640144877827e443c1e045d98d86232c414879510ee0b7c17c939b2b4645040f9810f11ee1a342ec88bf078123de09f806510b20d6c12348cb8dc2216e31c845a8053232c014885b275e23d69ca813f277e214a473c39327bd216e46580290b3e04fc3878025003617c40e495ca90a7214c2b4855110b5214e429855511cd23be09f802500364e62014c94900524ebc09f835b0ace4a62014c8cb11de00a42f3940321d900a647788cb027e00a400d816105121d4c1c1830f10a61ac473085230b46104a477d3af119623bc02d85e71292159c42948ef9196016c14480c70172049c0e7869110a5233609f802500361c3c099812d07064e82465d3af11a62334012801b119622f409648cba75e252446588e58ab2239246dc6b12509234e09f91e106b6158494c48cd82c21d4c42988cba86a39822f3c5e70821218e348886310d123063588522917f4efc09f41d7827e019416981d6917b04fc45dc1c902c522e645c885b0a8e216245ac59b260122ae703814f1e89229e6d7814f1d09229671086a91919228e8bd87250cad227e258841e913b15cc23d484f8ae605aa0eac07b00ee3cea09fc05b027e0754477864d12cd07560ea80650c62213c02d88db0196032406380b91e264abc36c86d70742227447a886913022324498845b071604dc6ef935f02ae3ddc8f38f48913b213c06480650c62032c78986d70b0f219c2aa892e83ab259c09fc587027e075444e413f869604fa0eac8a51146161c064861101961a4c09f81d506ae227a0eac84f018e02e40328fd703aa4c4445388ab1ebe186c7c448ab8192031c1d0814f0a62277472f48a780ca39cc0a78f84913f032406383a10c22032c34988db12fe22bc46386c505be0e2c74e8615113d229645180c90c22032c3498065113a05347c281571bd6185c6ec45878b0e25e2451c587171625e244fc6172141161e2c389589127158448e4587827e016c44e889f0b0e23bc22c8245048619c44b68db71125227e337945310521f6c3ca889f07da53fc45788a31212101c48e48a3822e454244fc05b11de115448484e10781161e31d85f528a620a43fe83ed0c1e19c40f988310f72236c4b68893070e09842c3489d90ce213e09f834900b6213c477489baa8a3dda435c40710d5213e435889b027e0d54427863902ba009400d8133080e1162427c13f06aa0d84463884f021e22bc7148978913704fc0ac884f909e1a34435484f909e2472435c9590cde24221e0c3c1051240fc29f484f827e0d54463884f1136) (q (ReplayFast.packedGroup 6 0x18bc32083e917362da441a89e9022606bc439838907521ed4304863487d318bc0f386411dfe0fa42aa89c687d318bc32081e71dfe0bd436c89d90aaa0fa44f98a0705d613f42d688d50fce19c42bc899d10ee4a7246ac83d298219d446a4eff845a1b644ae8639069245fc41a8547171e3bfc6468125171651c290dd0e314ae486c2aa898ca437079c41a924c83cf18bc31d81e7243331a42a68c32a42f19bc88d50f7880611622ccc6711579079e317864103ce2e9c2a68b9a83cf079c8f0445d95ea21143388aa484af0bac1c9833283cf1b644ae8639045a548c1a4917f25aa09342cc8c4703ce437c16d80f521821adc0ae845d0a3a37120f3d52312ba1b641a4822d22fe18e41268c47122e4b5487b825703ce0e6c46a846708ad47868f08c270aaa27e28f0c5670a9a27a2865c561140d42fe3388a129f9b19c4562462f8dbe2574865862f23c202bc8b891fb0b3e49d494b92f3233a44742018921217e00c408194ab0c064bac7e650bf8256376485f51fb981215844ff51718692058c0e09171045253f28b8c95d0c7245c28f0c62f237f18e4a2394708c5f30b4317855513fd462e081945c8c5f432c36f918b015e46fc3178c83230e2ddc6268c2d0b5a0d244ae86390a8e302477d86a90d4e323409a87a708064474611866b044a31ec127824d1faa080c16d51bf985a46fc2a38c08a37f462c36f80af0692257431c9317260e4c4c88e84031846089412682031f99462e8c5919793fe15546165191824200da8c5d18b230e432a8c5cc2d231615445d7518b906a432a8c3c343117545c644b845a9df70d244ae863913663bec1148225112e1174205840322d7224c6118c8c9df7093c77d82bf07120e9c9fb915ea29f0e4cad749d78aaa151c4eb51378db208b41a1917f0392257431c952321ee1ab4350824d1b8a059241ad137106944fe2018c22906b548c11686d912ba18e41a4917f25aa0934623859905b618bea9c88348b331b6431743e98b321adc98b930722d6040c91985f907d144dea91822d0db2257431c834925aa093489b917f122e311c72d816521be18be15782b10c5d44de35b8505260e047c6e2511f8d6e525c92550f78c7251c2876c5f91c5d432e8658c60a1c70e4c80850db8a9a30b2865c8af0a9a2214616505b9716416a85fc84529690c461068310a143159c4ff50858f4e44727e6c673156d22be2ac8c08867f0e1c1719595067e22bc1864b498702565a466c8ed06fa2ebc466895d015e218c434886b05a63f3208ec34f18420b9488f8205041a23c435c8b91210a2d242fc8121023a40fa842cb91293d41d62868b48a0d3072c749503f85ca0df488f834f041a44946108fdf820604b2466c8cd10d12c6623c8658919b2ebc4358b1517762c64414879511da218c4668add05be3f5c17c48cd84c20b5c1be82e51dea3aa41c48395119a431c23693849faf07cc8564fcd84c236dc1c885f90cce0b5c105868708e224bc4a44f6986b63daa478c2e5069e4c6a463c35b118d23b658a8f69177623b40578baf169e3ccc3388a8b10d61824aba839091db46f44138831218a1e7c3dc8baf11e223b45a78add146a0e2c9a08f990ce24bd49d483a7098206640d9951a9ed32d3c7e680af1ed221a471b82e506fe0cdc4458209138e4eb45c5920d0aaa2e6a7b4cf69111621a27e6cb1517762ebc1c591bd218e20e441884c10f7228d49d481ab0366550447688f1053a19c48cd4f89828a45c27c2c67503e626fa7bbc5b527893dd62d085f0972f2e542d485ad172d3db62cf910e9ed71c3c9d04f69ac462e3a58cc6e1237a1b0c58c4f5f8d0e1a2406947e58fca15f27adc35b24213d1615f8db69e83140c5a44f3b9126148a791c2cf05aa034a790c0bd21c53c4607192c69dcb02fc06781cc9baf375c772814f1e813b966eb8e049dc73c44772848b090e3b8a772d075091e3b92788cee7210a123483b4eff8d5a51c2741ce830625257e16c895e9dc303b404e401b80365582755c01b1e453a5600d91fa9d0b006cab14e4580365472703c01b2a2d2d6e00d8b5a9bff006ca944df980364cf26eec01b27b5376600d932e9b8b006c8a74c4780364ae2611c01b2471300e00d93a6884b006c2124bb180363a525cec01b18051f4e00d87d29723006c6234b8b803637e25a4c01b2a592bc600d8af093bb006c8c8498180364cb24bfc01b1e21119e00d846692f3006cb3145bb803616ea4b6c01b2acd259e00d966092bf006c90b4959803657824a4c01b29cd24ce00d92569263006cac547af80361eba497c01b16910ba600d82e89247006c61149218036538248ec01b26c5245e00d95249227006ca6a490d8036537a484c01b1bfd23f600d921e91ef006c9d948f58036462a477c01b230d239600d936091a7006c99d48cd80364d3a464c01b1f99231e00d930c918b006c96548bf8036486245ec01b21ed22e600d927a9167006c90d48af8036436a069c01b01a5225e00d90ca806f006c01b4893803642fa445c2e506aa4c6a43dc13f25b521de0b392ea90e31684431486b8cd22ed2434cbaf10cf19c45454863970a19bc5d748598702560a425c405081a0a223a9c261294e1962313c01b0c4e1034805462581da0b6a2f3c5e706de4b222f3c473071e19942fc926e8b0f4b9c356859d08e60e3c1b7859289e72e44a9b8bb08823) (ReplayFast.packedGroup 6 0x2d4e2b4867b0cd62d9493a8b5296cb15545b24be991261ac49f3825d04264da4ab44afd821e450457e4a41835e26da4e7c9cf14822fa29dbd3b7022a276a588c6691621500e73488c4a7fb0ab4118471b8e360dea9f3c89304ba4f9a5b2c66916c92dbe27a8522945b0a2c85d8246935319a44d449b7945a06dc530498b931650844db8b6e85cf1ac4173413b85ca04ea0b7c02b02dd047671b811ca4071934a38500781d2401a8a4c0d722913a4606f8e90a27f4e4489f475387021d4a8ffc70d23fd479e07991e692eb01dc4ba51c78a0e471a336c6c70cd94776031920289ff040427f511585324452514ca290cc5273617189cc92f301f44bc421d886e0872376c0410dd90efe0aa83be92d70394b584141831e0502313d3910c4d259e4b589669eaf03848ee4a2b854e3d5a4a4d4dd1291262e515898b036e297a9fbc08100560304061939124fd4fc683c90810856423a9edc38127b5438604990e0a7df019477d4a4194822c749f6c1af27514f6e7549490a78b015420b529da53a04d24efc55d0ad2277a9dfc205041a0c2479d53b39c6e0b9461081211e814ebe36f94d9191a1df29d3c2e30db20cf48664315841a015418a53a19df6245c18a4e6385ca1ae49388e63041a003a173c2e71df625cc174467986aa0ba433c5371869e0e0c35885090a0e032a94ec40b08063bec4fbc893191924ce11393708bf754c44fb44538bf6100428895de845708ac9c284528cf324cc01880ca850b320c31d8c8a81370a1404d4453a53a19e431c93a11c5e13842038452a7434a7433c933923c14e66b2989fea53b4a742b09398a6c74d8c5935399a0be304209dc35506fe04ec610493f86aa22ea091c20d024624fa9c2c88b29694dc612e81f0a6c715844d6533b8cd2321a8e0c70f2381216e2a38a52845708ac42d8678a4831c3c0e487dc93b327645fb856113d13da67b48b34a1b729b431d8a68a10b079c59d863b167d3e1e0e481649ed31564593422ba96a19e499d822a9bf32ca42aa89a888ff0e141698f68845719e486d933921b608ac33c91e11bf242148f090251f0e11fc5ea854d18722f246208c1f06b6543492050db9c5e430433c92990c760fa4204c6d7081137e690c863b21b63182204c95d0c721164a7684091bf14d86604854718594d3e57f933d8ab22bba115c22b1c5e19e4270933d080e18e422c533d87d218ec94c5291979219ac61c422b845619e47179085080e168c3d3868d262e141c28492912801421626d895d0d1a1e9c08f8507188e42128f9c95d0c721aa4a768892a10b2574611822727ce47cc842422b8cf208ac99dc4e11c5d08ae33c86df0c721c4471784db21820e0436b822b0d421c0424d8458a65f0a64a2a51d183464742996c40709554c36205930180a614a2809c893188a04ac01b84030035311629190131845306e60d8c4497f72fec2ac952a9c0f05c4703425982e216520b7c3810066007c4a4890d04b205bc06952f1aae614fa5ffd46717fd3096603855918bd1dd63ba85a918494a2e4098458821b0bcc086524d834e15028bfc50d0a7944960d3853e9d430b941bf91031dea3a848924ef585ca0dfc88192d706e53a0e066826711992e761738e82919b0e5c77a48c7a2fe0a2a1f4c3e9181d19e633c81e70cf71b7c4664679a516190497894b50aa215a413481e72aa6257463d8b3b12b6255c61689ff07024e545ce88c71906043c9268f0116062ddc1c5914118fa31343c98795035606cc86287b5268219e433d83a6918f231c4ff52f18c82158c6304f418d6e3d02965d5651c9a10f483e4bd38a06168c0328c2325e52abe5e98aaea57f1af438352b9825e0012945c1e70dbe4a2c93d88cca55f079c59d5299915e3182945c1e70dbe190446652858cd21a0293dc55d1811498e06694cea4af02fc16d523b85aa094291cc251064e092a287c50f2bd548d64498520a43f19cc572521b8a8e310290bd61b1802159c4ed51bf83923dac45cc3d10bda22e42f843b9817a034427743af875e0ee28c8c43d086a37328c3c34904a130161cf832e95c30be4570867314f12fee602854d17f545fea2d828e88d711ac2e54bf3817e033c0e94be1957619cc5f049d793ae58145f94bbf953a19cc5df5131a262557a89fd307227e4c4a5e9c67317a5381e7038596a2e32a742ac8aae988b50246224e899d12573289bc6ad0b1d447e05d9506a10b18e4318505b8d6e224c4b64f338b1e1bec3594bffaa5e2ffa77fc39d073e034a477c02311dd23f631788fc9df704a48c84de98b4623542918521080a308a46ac5a30a0e224c611840d0a5121de2e581a50b2921ce1758332906b128c6f484a68c5f5794291445d8a0a447a188c1a701a5079e36f862f03ce0c44057845d0c761b7c41a863b22e2586222ec3110c5e079c36f80af0c761b7c22e8835981e49d490b445d8c760fa62ac8c68862346fc0f3c62f0c76079c1888c3307d2461c31d845c87d318bc188863b18660fa422ec55514010fa631783110c762df461986df015e079c1f48c0f08ba314c64585ad1df61aa4337908488bb4c5c90b43e9862218bc31d854718650c4631783e908ba155418883e90c5e268c422867113390c461f481e70c5e190436f8311226e3ccc422886686230d2411686d922fe257431c88351e660c4482d43e9a1c6486c11686d903ce))) (q (ReplayFast.packedGroup 6 0x3ddc42284e9102e21a27bbc34f1eee4dfc0124f779dce13a478bc651102e2332783cea5049d3b9e08e80248c6f1b5c5c586369dbb17c42f680f52b593a0e4ff83f513b5150636b8b910a8139e62ba8e789c673c5c0a8814b1e0d37d67198df496cb17e4412c82520ea00da543d3d7171127e62fc920c933f098c74a4991950e2a842af899e91df00cc20a48cd8cf62ee2012c34f004918a6acd8dea8c470c541c186b903de4dd44668252862b0b941c194ad1d06094a173c1f11d5618da100c6b10a0e3bec1894025a20638dc31183830402264410289f9004a093c18a82e72afe1ae49b882e911de2d941728629257523be2ff803307061ae407b82e311de260419683cd079e1c3c8868b8893f30c5404183e105d1009616c8233040a0e0c4c8831513f2188c10086b91db638dc1748033080a00941728b398dba2602012d57f07061ae47778b39061e147c40b802513912d961278b5522ee3b343878b649db708cc5dac393065d188e8818c210706264418a820105ce27e471b820505d20f849b886510d720c1431192ba93f30e0c4c882010e1a1bbc355830f0a3e49724decedd13f126468818201041238dc9b880cb026a13a476d41cb83963d7a4c1c991137a51fc4c14b87970e38aa478d179236d0b9e47894b481930b9c0644b6586a20f325afcb5f17690ba61748b649dbb13444e842e7a9b20b9a49fc5a309510d4e04184710cf108061a98201069e0e0c76e8ee71e9a2e74128893f0ca13b9e1a78201041a08247738f7710d140fe0a78f589eef0d3c2f54ee7882a00cc0968c209dbb0804a87877c86a70d3c1a99102972f501449580d71dcd0d4e10083530ef9272633d89c886a709041a9493f8e1a543c606420198fe08141a78383040224fc7b591a70e1a0d1ca878b54967313b42638630927f082449f8868938b038c8eb493f938a24fc1c18123040238dc33c8941069e1e124a0c4e9042e3722100c209024627141c189410ca22ce410081c5037e38dc33c8f5f1b92103c76d4b3987060d3c1208f6b1282194409189c509d250340b19277038a19e47af8dc892830e0c1a782411ed608240918143138a194c3868b392a1e250471b80970cf20f642ff913b1db6103c5cb8485282e2e2487c84ad1c3e2e5476e87250f7611948434edd9c9e3b748eb4edb9cc221a2749cc150aae31ca5c3d033086e40da546c67b170e19cc5464e678156198a4a7ce67129e39c2722c6630cca020c09f4e3580aa10526fcd0d723f92d4e8048ed104e240a24e2d38516a6271263fc34f22052d4e5a986df270a1df261ec0f706763f7ca2e4c298066008c0964351817a03340e7420186a2058a052c0a50401304e35c8e3705ca39125d5c27b29a12e7e2338636972f0f8420a4b95972e2e545cf8baa96ab093c76683ce96731c341c1893f024613a459c86ef018a130c35486a70cf22d541f5458181be06f2224c4490b01303676d83ce97d313142f64bb78e1e41a23c2d2cb0f092cae8da8e93012d27ae8978b2b28723932173c2e70aca152c4f542e793f6154c61440cb8b460e0c9b889010a46101409082e701952ece0ec91152c752dd640b93d309d11e16728908f086e4202394c7850e512dbe2d5907e96cf1abc1f54b659df60c3a5a9cb5311e240fa2fbc6c70bed2d7e5d98bba96a724fc5a9923c96bb13445f54b5396a6556a5aac49b24b92d4e5a9938d171d2d4e2ab854b17ed2d36087914696734df499883d68e53309c63a85ad0e511e16a8687850e512cae71a842b1c8d2c9632786f296471b6c7bb4b1da8ee1b8254ed5390bdd266e54e8561133527962b4855113c92c4e2708454962346d404b84e50be1216e42d92aa93535214591485ba96a26a4445885b16120b7c71786c30456467c5888a6f02323042588cb0918f608acb2385a305be1b0c8cf810f0dc220a43038b6f103d2bf6a598c6e90b752d44d4885b11161b0c11586e110521e5485495a320a1216e4d4888b1c5e216c11589a915fa417c2d083810a06148c3178fa727ee1014780891313552bf636186e110521e5482f85030b46148c57e92750ac619ea579c5031201299e5eb8a43228a0e2c5f64a55a2ea0592525c66926c1216e4d4938510b528ce071806a92e313f492d485b845625c442d866915e6151c576485b8d861b8441487950cd2417cad1885a92e352d451990510b3e1b0c11586e1104e1e7c414879505be591c8a081f3021e32342948e2f12e210345f449ab870255dc4d58c2294674144361822b0dc220a43ca9141021e38bc346867b0ac6426a4e7c38113570bc412e83791d52094a4d4c9a9139e26ac2aa85690ac22cac5898b2524ea2c743378b38939f26a450189a9045615844e78b5f149606bc8f1838b1825273e52a856913521b0c1158b110dc220c43dc89cf14664fb45db49cf8d8608ac37088310f7249d44e7866f14ce4fb463f4b1193522d3493a8b7516a929562aa89a90d8608ac5b386e110621ee452a81af275230f24d4cb5313522d4c9b1856916a62d7458892750cd2526a5aec6691bf12d4e949822b16ba1b0c37088310f722d4c2b09465035e4ea43348c0c96bb2d4c2b08b5c96a715a433d86c304562d4c37088310f722d940d7866b27524da493a948aa6d32d945a986c304561b8441887b9035e4ea42aa866918612d962aa8b6524ea513a5b2c66914a5) (q (ReplayFast.packedGroup 6 0x2f32575c03305ca0a8c2ce85110b1e172c06884cd1b923a823bac77515d52efe2fa860e972304740968889111638dc09d8bdf184200d45c8846f00660b9497882a30b3a163c0b193cf1f0238e2237cbdf1c6e04b409d803311160b94444811d06a611bc75080cd05452a3e5df866f0ce22a3a5efd05102592f3661b819f02c5265e3378bea86175974145425984b20c2c6054905ac1e3052444c20d26cd14e612893fd04990fce04080c317990fc6482888886170fc41fa8bde84b30fcc1fa8bc282471c44091412d823a0964185812d05ca440c610820d1fbe14e41ba9573033e0b9498d8c12932b19c42b08a9e92b30cec4ce4285850a324a096c30b04b2440c632812d0412193c987833b132904b6632825922060834104811d06160b9429c95730c9e4c3c610812d023a43a437b945703a2265c4c589591fd5265e3388a9f0a922a924cac9951332150c4cb4c658616485c7564b73836206bc5b94c3da7322812185c25922060814106830b1c6e2722609cef50bdd2726449929c93071ab4b32889292b3306c618854f18c90c2e881820d040a096408e82e5061e048471b8efb112601942019313054602ec067830a9283019433c459793f606d44dd453985ca30847ef931484b3096408e82e52206308410685390e163a7c0968103262a0dd405d80cf2ae6067c2f780a70bd914e61728c212206083408e8539025a040c98a95730a7e1df229cd103041a38dc102889318423bec03282e5263619e2229c9d10cde27fa1d8c5a126890e5e3378b1e869f10c47f242599c6e0d3c12c94b48707034492b425984b20d3e172931a84b3440c10682e5061e09640968103006604741ba89d5224a300a192c8ed177109668818205041a0ba42ff8893023a1ae419282e518421acc01985ff11260d3c2cd847904b21044b2485ca869f00cc0e885c3054603340679163281a032434886d113c21a4c6e48e1f13050c9608e9103040a083417293b30d72224c17485ff0d661b4c32880af1d4a07441278bb71282205c4e442b5819a02ec16d42a382ea4c52091d3d30cf1047663f83b1111652d41d88123004a0e0c1a786b91c6e0b94445813b2206308401a80330bfe04741c9932128ba2d6c61e8263054611e4b3f83251e9a1bdc22d90250821047671b83b1027617fc01a8123004a0d3c77c811d056a304c23c86dd0c9a114c22d90251c0e058c333895925750ad61d88025069e440c71b813b1842222c0918383186e058c1cb8395038a24bc23a83250cf1047671b83b1027617fc01a834f1842048c012811d17220ad423c85391eee0dbc2cb926f0cc10c962008324986f0b941ba82a38546058a29cc2e5070638dc09d92f1006a0474752834f1842440c1b9837504c614e412094cd07aa071474d8e948a73048c01a8b91069e093c7b58538856b0ec41728025070638dc09d92f100660d3c61091031116048c0ba837906ea0ad461b840106a60c92828c88b0cf131468e28c509eef17fc47886671cce0f841dc84549ed7009416882411166116a7a6c3cf04660cba1d8c3b118ff31fc10488cb0cf13c1e0cc8fb89deb138433c4edd8ce22cea1d8c34f07623082722c6af0d56548261ec237065d2f362ff8e4521fe1a4a1d8c3b1179a30f207bc6a701ed0d1e3278346979b0d3c1d88c7f060a009461b84070f4e1aa419a823708b123c623886668c93132433246238ac227f21d8cbcd0c920ec43118edd0ea10c96192891d11e2129276ecc7f040a0d3c01283830e1a193c5aa46498c462f34012834f0c921d42311cbcd1c6e31fc182820504120d3c01283830d724dc409093a108063b7477c93130dba1acc2ff86229dbb04841c18e3718fe08141a793a1004a193487b4bcd876231fc1048025179a3be490b93529d5b4ad45024e9b88ee4ac2636cbeb0cde320262ec66f17dd31561fb8c14979b31fc71b8205069e00941c181212742100c5e693130dee576488691010a7d30de63f82090cf12f361a78025070604849d08403252d2ede7288fed02963dca33cca951d350ec663f8e370cf2245c081834f0706081410682e90482009435c845908b6105c24d83b11d591dd63ba8c550b4e30da575c77518d92a3623389dd0cc127363388c808cf331fc120820d004a00cc87b812c8c7f2bac31f8c5d0b4e310a19dc67113fd0c562d38bcc81ef399ca5a40cb96821b82012c0cb004a1b6c1a780f7062a0e0c7b5937b0a1e273218ac0cb069e009436d82e31e9a08cc19a40cb98fe08241a780250706032c46d830e819703dc0658e3718fe014c1c1834f0e1e00947bf820517224e5c3288b54819738dc07b834f062a0eec065833b1196103a19dcc7f1c6e0c541dd8241070603dc1a7870f004a3dfc45c85a11bea2a3218ac2d1070603dc1a78bb70e1e00941e881c30b75032e38780cb0b3e3b7207bc34f004a4dfc18a8845062a009436d82e3067603dc7a68f770d72081433c92711dea01f404193a29deb1b6c5c8853c9dcf2d6c35695ea8cf30c5401282e3067603dc7bb85a31fea0484a5a9389027d0c568288e371dce3ddc1a7838305ca0c3410286511e0e00941c1834f05ca0c34187805312a619e4102931b05a20b6418a894120d10c5677a8315278624ba834c6510f0a21a2828cf77069e38dc0654f77869e00947bb8f4d05c61b6c828953b068d41467bb93a70ca2) (ReplayFast.packedGroup 6 0x293e05d94d6945f386c73b85f093af3aa40ba409b809e026a4e4c8970be121166178c0a86af19bc5e0413b98c629ac0da8b78801f04ec00783571392440a09dc00f108a04ea279c261040104ee09d935284b3096427949c98daa0b8c19a8237286126f662a8bea930718f4635494195422f0c0448a4e827704ec422800e8803597c02689c086ff26f44e3433d95322f82106c03708f22ec2102c671141104eea5a837f041a0814007833d0276260c2008e371306250477d4401a192455a1bfc33d220504ee00782e3067a04ec1a9c6d9219904eea5a800f05c60cf435c8e3722060814106813b1dce276209dc6b9067a003c1718e3706fe440c102820d0dbe04ec2ff8b5b0cf20d4c6e48b890e0e131c04b90f5094a10048d349bb899a2e22251ca1d094526763388a80933738e433889958ab22a7a499c98b1266048a19ec33d001d263e4eb8671153524ce85f81b51c71245e0a683a88dbb19bc5ac44bb8bf251421bcc66f0ce22a4a1aac671156904b65b9812d036e298a19dcc63167a32145bc8a6b189e16a48254301ab8e3742104ca65179d08061bc830704a504b64dd8b73145d0476203915c801f0474007885b025a0d5c9dc4123950a19c45bb41218ce218ec55e410d8b4a19d4867400f801e0b9408e820904c22e746db400f8602080419d81231c6e048400788b5021a100c48b41218a0a12ec2cd82e506fe38dc0968357023a1ae41848121027e1acc36e929716723bcc13282230935048e19d811d025a0dfc71b830104020d5c1aa800f040a08344e4812286ab0b941bf8e370d72048409482a3027e55cc183826511261acc29f86dc86770474096835506020d5c9a99359168224cc370833b273218ec2b08c0e8677266c5e6833a926720c43dc91fb217e19c45428a8127da2672412c055009a1f3a3d7c671132a2672189d573077a4c52180c11d025a0d5c180885b27710c0e1818157029a377a181ce0b029e3d22180c30304120804326812d060208e4b00893286030c0c1048301070e0c4c72282008607080418083030cf204b41ab811d0d72101c8c2871106fe4a0224dc37307420c1e1b981a306f10c0e09683550d7217e41728301001e083471b8205104a0d5c1924301825a0c1c181830904020d541ab811d0d7238dc18080550f5e2ce4614898f082e138424d92309673100c77d47af8bf21eba4c7c2010c9a116a466c671153d0c964ec8b8c86032244100c12d06ae08040578651023a0c0442d868b17e23a0408e8201025a0d5c180885b17722fc434580af0ca210ec85b4301825a0d5c100898f119a003c78b812d06020814100832506ae1ae471b8b8b081e56d49ca8b38971738dc2d084dd09262e249df86a71cc511263288448919b04b41ab88cd025a0d5c1008b8a931f04b4183830306120d5c1008355131e42ec32888cd1bea3a7c02a93ad102e2f7c92c8ea497bf124c1f98666931f04b4181830906ae0804328811d0496263c946827d173b0b3c9ed498f825a0d5c10086510612092c1838355023a27044c74b8b8ca237d24c7c651119a37d474f8055275a0fcc63f80f5102d24ce1c382928c6309cc561462b899a17322a0c0f5253653cc16d42018c5608240078541025204b4181862b04120e1c9d686311c6e2e2c49982011c5d23b61c58c848c6318c431547af844e3bca318c2e51c6e17e41048db725b6098416a8ea91ebd18ae09683570c564d4a2a0c12d06ae18ac2a0800f04124d4a2a0c12d06ae0d542a0862b173a2ee2315c3250c5618c42cf812d1c6e4efc007463197be18ac09683551cc61aa436b93ae8c572f7c2a0812d06ae0474476885b102e463418489c10c5608e48ea86308c5704b4184811d10b62f7c2a0898f0d720c0c094851d024217e4359824b044e18ac3d7866097bf04b408e835711da15046fa4b9d9d3e37d24c7c11d025a0d542a08e9f06ae37d447645df812a00da2a0c12d0486003c08e812d06ae0d541928245048608f42a083070606263c2ef8c6c96eb06bc9e0498f823a04b41ab8355064a0914121823d06060c1c2a085df02524eb471b8b8b040224cc77994c4840308049f745df82524eb471b8b8b0b3e216c6db8ef31df6319420286788a830c1c5ce86b91c6e263c636898f17723a7c2d08e6116ea531497085df052601342a0877c96eb36dc9a9498f90b636dc47689910ad20cea2cbc597131d18a671986291ba10c961bf8bdf064a04b41ab811d0e222dd44664e938e224f4a5efc12d06ae0d544a94325825a0d5c08e8355064a254c388837f27a50c960968243048a04741ab8bdf064a3a4c42d8db70cf12f7e5ef8679025a090c274824506ae047438886b91b6e003c42d8bb91cc2147c3804e9f985238d2096c37f02593a6e6308e398ce22aca703d4a9039a17c21f9c60107e531fe7ea82da98cb04a491a4c378f5e43d2610cbf32661304ea1384a887e70fcc09f4bdf870e19e21a7ce09069e3f8a5e6c5612c1d2e4606893ea96cf1434a404aeb982e4ab4608488b8d622d9a444c03f1e211c1e05e80bf0d2511be364870721d620fa096c46f17be38dc096813b00660b9408e888b0b42222415185110b1e2bac5c88dc927092e469288eab06e52bae0e38162911304b41728e37027611bc01a88891799222e2378bdf1c6e04b409d803511160b94444811d17222bac5e6d5731c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ce0e584bb0d0a1b0c0e586e1104e1e7c16f94590ce220c43dc90c510b60794b2381f30fea42fc54288950be51fd61c082611b6e2704478807d012a244c4a48b9112f11a1650f8b0d0d861b8441887b9104e4314465826915a622c445685f39f3255049a08f8f275112ee5a381e503962b345128b0f10b646f441488310f2a1ee44ce85f302320e048de8b270b0e259c25d8b2e8be70bec17f82dd03e62a3a25dc10f272a2cb43428c8c894b27045478095122504369a0810d1f3111ae130849a87d3141442587f48397003c0f284a50c8208ac0e5895d0cf611ac1f486b70b46101c93a826111e212ec2fc86070d621aac17989130a4e02546e289c0897718ec90c43e983ca1294320822b0396257433d846b07d217e4130860711e20bcc4898095188e27021f4c63b07d111ae1c28269074612142e785a10e1e313c92084e10e0204bc9db8ce705a6336c07482cd121e13620e5c1cb094a0794320822b097619ec235927512ba0df48f080650f4e1a3461186b10b33099410044bb894a19040f2867b21821024090429f853e31d20e5c1e50b4256a40f284a50b425754320867b2482079425286410cf6138438785a10456257431c89d92c3a17c4a5481cb09751296007859887cf13842d084071ec204d48c285f107ce46d425245998b3232444e88599161a17cc5a349d18b323f32465c67114f51666334800f03ca16648de88290f2a2c244e888cb2556568c8a0810f1822168c637868d25e652ca465c5991612232c8de88290f2a11fc71949d18b3229ba465c5992a3d189ea158beb2755161e23986590ea61ab42c3460784c24b64a3c82d7125d1666007859888d711cc2829275080e46a496481a508d516664e886270b32232c8de8827218a181c2f98af915fe50ac60595868c0f46f4414867103ca168c3ca86bd14f62ab4b2382df2282181c087881f25e613f455249d18b32232c4ce8967a37a209c86286bd165e2cd4a1585a90cea1c241c48b488c4f232c7b489d1269e17ce7eb96468b3316640f284730be61ab432c45f3a37a209c86286bd25ce16943848c0b169516660f285990bf2299c2828b1e8b3307942ce91bd104e431435e8a990d5a17cc2ff860125924b9c2d2870907122c7c4ce91bd104e167441487950ce2166453d925b06fa05cc4b3862700a252fa58fc99d13a346f441487950ce22e4c53d48cb83ca27442d0910f189e232c169847f025e4edc66e8ce9048636da533d42925ce19d4a7c49d183ca232c33881e50b4246f44148795150229ecad48b928d1309841c8868909350796007841b03e619bc73181e513a22c7ca3487950f6a299c5ab49d183ca19bc36f8f110456190488d8bd70cf6159c4e8854d06b63bd45e441e59cc619bc20d81f30dbe3c4431c895d0456190478b911b163e290c5ab867b05be51a475687931782167c98681e5112631145f694b113a1079601881e51e822f2459c8bec9e2f19bc54a8c4f08fe2f042b084529e23398c20d81f32c8e0e5a77ac6390976116c26384ef01e6058a779c05324aa04aa5eec45f2755106e20d8a0917b937461788dd096730e2c513d0c50f3e19b2504c00f1c5e289c7178ef3141219cc59c4ef388364a6259cc41b1de618e477a8c090aba19ec59c84589deb106c55b4ef388363bcc7318ef5023238a459d4ef588363022779c41b14d129ae5359394883738bc20d8a27880219e220dc00f1c5e19bc20d8bec94130bac33c89c12cbe4bac96c8db712f2007c0d181752bd251e42db8477226d106e337841b03ce1af48de867110521d843ca87db05d6289c5044a8fa5b245646db4a279cc6289c5478ee782320bfc3069150944f2704975808502ce4b745e04a099c16289c50492d91b6e0e2415f872092db17e44b64ea18bf2480a572c7a10f2a1824a34441b801e19bc7508ae51c162d5c58f8a431216275c16f838b2962182430289bf24c2542c5f3879717b614bc14e84c10202106a756d5a30a8e1e4c5e490c5097651ac5f64ea18cde0e5c36186e110621ee44eb86791c16216c1cb8b571e8a550274fd37903091f463e8878a9d03003c731ca91160538ce5018a6f27362d0a705c679215a38ba6efc5230c5e1484ada812a96cf1ad45b34dd18c023bca5e1c5fd178523c62ff88f080cb141c03244ff80be13fa2f3c00f249502e602680b88b27039c86e405b809a016a208c5930821161e2f3858692f303b44bc4c65830e17124ebc66f17d91006130965f1672100400f8023116a315435789d725d5315632c947908f5313e35b8f6c985f55cc2e54c2984c24b6c7548f5f1ccd302e1c4867516912a463378ae48d0b1ac4342459380fe020c2c94209841219c45484be997d217c25f5c67528bd2f861128ef297bf167c387837d072651741e981c32b02323431793c8979f1c3c1a1839324212f361c993211bc20cba5e1c2ed203905fe0bf8a8f02322e725d8c4510bd12e7690f8a7a97272a7cad18a1297172bfc2b18adc945328a45b9c4730cb128a61c0826114512d6eb2c928296831bfc1494b39acbe01444e04ab3834a034a54dcab30ac62a2a54cc47328522e2438384c71571277e6078bf7083a2e3a311c5590c45272e4ef8b930ac2272a440c19911012a4e05d950088331064348499ba6a63a6c4cd88ae94d70b8c7fa86011df5247648e845a94cb168c34693891125) (ReplayFast.packedGroup 6 0x4bac357865892a30d6c98e435592a201946318983134e311c1aa49a798c60d544c1895118c654642d185030c5e240409f8a289307003c580850312020fb4a1e8c630b4618bc93a86b70062047c08289fb134e298c59b939b0f321ffc4c181fb136a2ad24c1c9510cd231c45b28c6b13062efa4dad43d02060414631866925d631c24d3c50f0a06318c2d1862f00ca25446ec9518931f036c9ce494f8db61732243c4af090e442a490d43d1f7523be01e92c691371d2c3e18535097a59ec1b4488b983631423bed0611ece14b47b241539dfa1df40a481531ba91df677e8dbf1b851cee4fe89a7071626d2302d35f1135180e4c389e28833174c4f143e980662faa1e3cff3087a38321bfd57927c90cd600f88ee85df3b9491440c99b5a253c21b8db080b3016417780c900b204bc36a86ef0dee2f84419892106690bbe06486d518161bbc37b852313a908062d1867880b30804064943100b20d1c11b823b045a0bbc097883329420dfc41994a1262604ba1bfc4e913d610045af42ef83a20dfc1e34059819250c411680c90daa1ad4112823b046e01640979449009a224c0958db705dd01664ea8237044a168c1f48a2500b10fa6112840d112649921e3d407138d08060649431040227521bfc4e9078e0c5c7f4940706fe393482a90171ede03ec0c58028840308041a38679044a224c01c85050b8608b432886d5062e168c20683e9009a1bbc37c84ab10e6520ca068c1308320dbc06a89e11c9e3dc48f28fb887d31034aed42018cf208b432886d5292608dc11d8225068e0744719860307d24994100865f0c0a24fc02684a28c0b170c18b840d111603e408186910c0a27847279057203200a47b8420185d61b5410086f90ddd0e66263869285df0bbc89a405980b2006a1a3c3990e761df41c9870f068648444c7834717190e661a1873b0e1e1df42cf8bb5179a3994317812b00620cbc1cc839b1dea0eec1238c4f161d2f7e8c982fe979b1cec3be8343176a2f7c11d84590816462c0954bb58b3e32348c286a90a12102c4e890128e771df41a1873b0db208b472283348e770d0c5da877d068e1d446fc873b06860e4c43986a706860b4c5e6839328ba372406781710d2a2e226e4c95f04a611dc6e44df98efa0d1c3a8873b04661df41a38343072621cc354945d0f8e453ca0386f70a4e101c20d8a048e770e4c39d4aa18dee4e0239dc343065e1df41a3875106860f34550877d0e760e141a18229079a3c3435b8df908b5051e83790591ca242048498eeb1ee63c9414d84bd0336051a786c237248e4434462473b86860f3439d8aa1833a517239dc343079a0f5439d822515420944114910d118a073c079932d068e08dc75dc41b18d91df61c98ebb0e1e0d0c8a790111d760d0c8a98f0d0ca202bc3be8d750b3e0f0a786c70f068648441ea832f06860894328877d04a20844a0e93009d8740cc25e90389d77454c0644b9583ce431a5afc5c30d162d7c5ca9094929f3b0c7cb8ec31d763c32220d0ab129e10dc22090a686174c5c89f8505004243f41854f178b3a4f52146cc4705193c462638b8887cf13842d08f6107ce52a465b85cc9e0f56041298c8c9deb167c4e44ed38daa405204fce1b013d2c6602793ce94a306bc5284aa184225074a4a41658bfe2c64279409f813e059250ac26125b20eac1c4884323711d8e3b18184869b2a8408c8a14861f0b8c1a681270df20c3a609cc1309d13ab61ef821c9c6720cc8e34c35986a1c2259cc2ed167111d6169935287d711d420183ea9b9323548d44cb7817e11b426e8ab899231a3441287a698171b547694bef8c9e4c3a1f4c50525ce447c87283e897d74994209852497c33b4c3174bdb8a862e6a5ebc2eb25b12e4e5f783f718312d766398b5d17710c2e0f7830a96970e042794b3984064d72251c5a3094624fa58fd2e728520e3c964911f034a3aaa4c1c98317512c3e029821095bf0bb465b4a6789c611524ecc2eb17c10ba69548b08840f081c1c389d905d1289604a801a882b007401784152b09049604a8125081a0162445c8930d6e00dc0eb840508e2222a4ecc5a311e21014238828109512746176822506691e9e3d393550d1926ee4498c4492f3101c58949678bf23d7ca28490f8422078c92748d593761982456c471006d1a168e490b88cf739445ad8eea8c47188c56f464183c6091a302c6051e0e3cd2302c191032a3dc22f9cdc90cc6099401b44bb88da24ba204c4510a410a7e38791be8243003c09041e587da183a0e5c5a311aa3112090c4bb0c8219ec0e5863b12ba216c0f286df2aa6243c14f85f30d0a0b7c090838104c21fd447881f328d21e4c3cf945908120a1462382f30d11102613482df071649845f389bf2a161e5c0c58675053a1304072839112d2466a090c1210ce22ab42048aa50c0a18244564685839612ec4ae885b03ca5544338868514f517ce25d81cb12ba216c0f290850ce21a14540429f921e12ec320867b0396216c0f284730b0e4c5c4b385f312f20a7c60b9305243525e609092bb0cea4d044df883d03f61e545c9496783ca072c42d85871339243e25d863b12ba072c42d81e516fa19c45428685870209843fa868911e21a12456c4fd17b5212e8e38505116a25cc144468585e6311a2f9c6710b0e29ea25dc1cb10b6079425d86850be6591c0f987f51f99)) (q (ReplayFast.packedGroup 6 0x1214a17903c80d703b4815808b206e12cc424806b2d3d0a0e424808b206e03b48159007207a38ac40d80b18c221c1a035c0eb1fa638ac0459037109203543eb91a301623b7c03540b181da40ac715808b206e02fc14e8297207a40a432e80b108fa3cac1ec8283103618445fc40b19c56022c81b84990161218e8d590b8828305e47cf40b1816240c2035c05d0fae1f548d58141000601aa426ce2b0076022c81b84b32c5621260458b868f8f10cc81947ad9e3206e64249034811703bc7688e2b109a4a0c715808b087640ca045c0f31fa61eb4395876d0e4e1ccc3928757109a38ac0798fd301de3b4407a902b01aa022c78c817d037245241d29029205e0dbc91b8f9e81171c9c39987250f861f1c81e8e2b01de3b4401d80f31fa603d481580d50176218c819810d10e2114481888e1207221240459227229209a4433484982f23e7c081884890e31c9c39991ab1c56017422c928b0b8e1974814939d22923b0c0bc858b1f3d21ae7de8f9e90d34e1c474826904da219e80482b72051218e81a90330e4a1f0c3e3903d1c5601740778ed100ea03cc7e980f5205612dc46b95bb12d614b4308902f24de40e2426ce2b01e6055c7e947c781ea40ac14e8e2b00ba03bc768803b00ea03cc7e980d5206612fc21d953f0e4a1fe43d6c18b1eb11eae67487008f0b079c41c47638f264502382c9b725111a5670f810c8d074894585458382862d6a279ce6b230219921eac2eb268d0f3638390d9118d08360b9820c8363044c9cd81b10ec50f2e24985c7214a496420795b527964c1a1c9c9a10242580a1c6c68b057642ec73343118b164682111c4c5062107ae11181eb09350e1e766837a86bf1afca77945286b30084ae9434d83ce04821a0c341087610cc70943419ffa112c7074337968a0c3e0908b3a839f15cc2e1417f92be091a0a3c651015e3c92098c2eb06fa0e4cb38800f0686051c09883470db6095a0a3c2eb028e0d0c871932104c60994b20945d07260cdc1ea8341069a0c3c70581e706860f3470d819d0352003c33a83990e0e3aac0e794e90d961b8441390c506b20e1c37088290ec2059c19e835f02fd0e1ea0e8ee282ff05fc51e85ab14710d7e8d4872886b342348438ee90e0a122c5f6434d87260d0c19b964107aa0d048a98a968683051c1a190e32642098cb208341061f0c3c330434187321c1c55c4337ac82454c9a9833705b2051c1a1837d05d659c4871932104c65904a2e839303ce0d04ab9931f11660d342c18ab91dc2382c119824120761e14728909721022134775434da5da170a1a0c1e706860e4c849823b065d0cde1a18edb06865904a2e8393066e06743e38143069a079c20d8485068205d49ef801f04764f3c80d8eeb04f219ea1a0c34321c60d021a6c2eb072651743e394e90686438cb2091530c7e2a5c1a0c30f134d0cfe1a68a7c866f0b640a3834306fa438c99082632c820e4c1e886f7061e19841cc8ab91c150c3e3538256828f0d0c87193212c8251741c99153074621bc187870f1b9e051c19b83cb067e239c18b823b26a6079c84b906f1fda39440cd91f101be1eb45db91991ee50cfe18b906d212a40647f5818d05520e343d591ab0ef6176c81c823b2126393c0f389c3007e54fa19bc14728ba0bacb388343001e4c841318393079a4bb41a381c51d2a11b47054147a8ba0bacb38830f0e1e373c1a1800f2642098cb20839322a60cdc1e68b1927be4bb411b8347038a3a5423684770eba051c0f38a96866f0d0c76d430f87260df41a183d128ba0f3c1759671033a257c23b875d02c21a52186c2a9098247c4381868281f703ec014420795324992086ca35156a218c5d7810d177204840f38bbb237a19c4414882715162abc8628b8f040e2e9c18692bf22be19d42d2886b219e2e8c2d68b9b07020bac2799394861b04345dc81210ce22a2c171886a840f04345dc81211776079c8de8827218a19c4545886b040e0b8e1c48bd6840f04345dc92bf22be19d42d285a9219e2e8a086cbbb175e2c044388ba7061e271c4318359169e28d40868add2296044c43487b3264621ac2c390c50d2e4d245d1410d946a0d645a7833f10c62ebc479810d162a21ac43482e306820e1c19b820706190d66431833f0b464f54434433f861e271c4388b37174d0c3e51a8871174e2ebc479835f15ba00941ac8b4f021a2c5418782e3171e21ac4348543067e2e6c2ff8b66821b21c45d381b5175e2eec82593a90b521ecc435866f174643140868b8486bf21c45d38b01175e219c5c78bdb06be2d3c0da8aaf2669219e4388ba7175e2eec4338b1522a62d3c442886b10d22e6c1758a1490cf21c45d38bbb10ce2d3ca4381b5021e4f0498385a91745219e5d7870d10ce19bc1c293d3170921c6438870b0d6a4b844344961826e44f44b087a30b4a1edc9ad85ec960321a45dd8b65162a0e2c5804b6587122ebc4338bd710d52d7e364831d24fa453259bc55b171d2c061c491ff169d2ad60078adc955f1f6c3ca8ee69533142435695db081a17ca531c64b1c412906075945a9453018c03d84b72349289614c85da8a1714f429f850b222126de4db81b114822dc24fdc057136927ae7258e4f0aea37da445c63f0242222c60d8c3093ab05340a78e1686f30de455743c7878e10bc2238e0e936b078c0078210934f16745b98a989307) (q (ReplayFast.packedGroup 6 0x16cc7cf85e78ae61d722eac0e30e4a475a058c0ff016206a40b1414181fe121c7ef81411311123eac9872f0fb2123c88545c587da115414145c19c56121c917456da20e45f2247c06b090a123c2b64305860a396a141c283206238ac1cac44502190a86243849d09263b442ea903485070a8402a80ff05050a8619a80ffa0660e54150852b01fe40dc7ac8e2b0b7f121c82185e7220a3f4c8b4875d1f3d0e56150852b01fe40dc21984b1090e01ac9c88f590a7e17042df80d3052a1dfc7e98e2b01c61ce4a1281971f3e40bc1ca90f0854303fc81b8433054203fc22a842901fe40dc28a806b080e100c7159033062215b65d68ed0862307b424390430baa44143f090350ada174481c83111f3e45a47ac43f993fe18ec502436ba36238aa170c06b06d503fe07f806b05c20dae26184ee85c30b84715842901fe01ac8198515206a0dac81c84c509dd0dae1ef84870a5a371c2ea8fd3065f2f2c76842e5ac8a15ba170c4e901ff40cc2428515090e0dac7e983f920622404989842d07b6140c6e382e12072136c2e28187034e06941978f9f1eb203fc298813d0e9a1d543de87e305c9175621d836c87f3124c81a836b1fa6121428a8f5907f2160621d8e2a87f314c41ef84871b8e235c90590390f9215cc26285c9220a06948b48f9e86d7121c1b5849d09263b441ecd0351c563d641b8c43b0a620db6b2191b086d7121c81889012626140c879875d20723e7c7ac852f220e2382172c3f9024215ba170d033085a0a865cd81ed8a623d620ddc7270f7a176206ec12f0256041c290408d81ba1cdc046408b8f82022a0b4c3db206502d625a84b3207a24c481c40b1801e04ba045c72f217101ae0358edf1c5607b481c806b1fa6022c81b88492be64762035c1ed207202fc05d80bd118a03c4768902b00d63c6405a875b01620b847cf819502f603f40b440b1816a1cd405d80bd017e23147688e2b007602c4045903701aa4a9478a808f206240d424293d6816b01ac78c80bb017a02fc4628ed11c5621248d58155236101ae05881ed20721d747cf819500d602ec05e80bf118a3b4403a8e2b007603c4815808b206e07b481c84b310922e5c14d8297205e0dac81440b18ae602c405a8f9f03763b440bc817b1fa63c6407882a100a6091a150c06b0ae602c405a8f9f03763b440bd8f19020a07b43fb8282837707b40358573016a1fdc7cf80b101d63f4c0bb8f19020a0b94b4440b5811640dc0f69039096601ac1b6902f06e2066c81481bb1da203b40758e2b20563f4c05a85d5074a1db476f8580837701ac1b8902900f20db481782a103da40e40cd8e2b011640dc0f690390966212401d94048163022c81b81ed207217440dd8fd307b23b440f69039109a40cc05890348377022c81b81ed207212cc06a85d5031e3d643b585b30fe61dbc0a681ba8ed707b4297903887b3022c81b81ed207203ac7e985d501aa3d6476f8e8f0ed646ac1ec41ed9c5607b47e9808b206e3d6481985e78a623a420f6ce2b207e1eb481880b7017e02f4472902b017623147688e2b00d61aac3588849011640dc69a91b10e4a1e0c2f38485091640d41f0831129e23e7c32987d5105a05ec78c810500aa00dc6e281ed20124c9c81447d580d602dc139900900ae244a2f3c84923621c9c399806b0d561ac469a938711d209a480480570bcd1eb605b80bf017a239481580bb118a3b44715806b0d561ac4424808b206e34d424787ad1f3e121c7df938702f609a41398f192012014c2f347ad817602f405f88c51da2022c81b848f016e23948158e2b10920b8481f938685c301ac35786ab0d6234d413682e120510f66715884923b10a0e0078132837312c4819406b80d63b4471580eb1fa6055c42491d9011640dc81984b100d63b440758fd30bae03b4815884923d101ae1ec80b7017e01ac05e81b91fa623948158e2b1092022c81b848723624e1c397826904e609b43ec90092052491496b903d0cba0a0c24fc4af2069121e81f8e2a87b3022c2489036837338ac01d806b1092022c81b85d72a7e055c393872b0e5e1ccc3b687d922e63e7c24390310372121424583d883732124045903701aa02ec24f808d09a63c6425781b8890f38ac01d88492a7e1cbc3ec87270e66022c81b85d700d602ec2478c3b090e127c3d643d9ab9240d2035c08b206e40e42e8806a85072124045903701aa4cfc85c406ba07240cc0358ed107b23f4c058884d206902c6715803b0506022c81b84b310924124078902b1c56022c81b84b310921f54814806310c602c44c743d987b238aa3eac485091e50bc1f0903087b3022c81b84b3109203541ec87d70922134a1ecc03b109246aca9f4283a07a0a0c8158e2b01e23f4c424808b206e20ec3eb91ab1dbe46c2141c07500c6022c81b84b31092035414e90070faa1fe4058c1991eb101ae819806320722124045903701da03ac8158fd300d640d403d80b1207a0a742c940b1a06a38ac04590372072212414180b120610a0e25980412a9102c681a83df01d63f4c0c780ed2056018c04590370966212406a80b120524e748d191f68163014481a8e2b011640dc0588283050226d2141ce2b2d464022058c08b206e1c943e180b123e901ae0758fd3031e03b48158063011640dc259884901aa01ac392872f23561f0c3ec939d0506134c803902907b2) (ReplayFast.packedGroup 6 0x14fcaf585a50d622c34a9391bc82d30d3458141418262048209ed33d020f2c0c54881071606048444284071e79041e5818121020e2bfc4428b131e790426a0080972846128a083c5cf0a9a2e2c93a8af481ff01349e440fd825e339a073c6bf163a187a058c03500460842051d64f161502760709327007e47b204dc38b27f1023601580311d09010e05e82b12c9500567ac9033008640d400a8f19090e38ac01e809b0322023446b409b81ce3d62046c7c90f9a441439780a32add01ae02e844501be4594023406990ee170a024c42b09620da429a87550f9a49ca021c0492072010c7688e2b00d202c407090372056125404d9033087614b400a8f19090e463420d90310a320b944704049802a3c640218ed1090e01242428495093240dc8188e2b2b261c9c3de88cf206501260218ed100d6027400a8f1901fe40c402484c9011a3e7c07e807700863b440358269020e008c027847b29e238ac80485730ca6017422289071fa61f4c14a825b2052076c12a878702d21c62083c0431da201ac04c40ff808604f476840d9803e0bcc9758096811b010c768808300d6023481b80d9207213242c581a501a64f6414a9031087e3ef400f80330212026404b8e6f25b2121413488bd055e40f481584b5124d03660469037016338ac0718068811b010c768806b1a6a125404690390162161473b8e2b00d2038406f902b1fa60f0c14390d721e102c6021885f1da102362c5885e8087005478c804301623f4c06c817d0282023481c80ff1f3e162c2e390310a323d647c485cf1b9d03fe0588fd3002a3c640be808d01fa062408387491d1603fc81887690b8e1d6442740b18106005478c84871c56035c819843b236205ac7cf817b077e02c404680b5206105ae7158487206610ec8d8872b0fc21c9c3de87250f86050481c80151e32162c0b585c721e640c4295851907b64f8c211856f07fe12fc31d835e82d7050481c858b1c5640cc21d84c901ae40dc8808f590a6212c4243806b1a6a173c0b590390fa6178c2ee82951d72065c3808367205d05ae258889b2411050671580d700d3005478c8e2b007a121c03487250e9623ac7ac408da06e124481b903309621f1c00a8f190086023209ec06b1f7502c600a8f1902f603f439287270eae1ccc0b580151e3205ec0358195032640e481784c911ee232405840ff802a3c640bb80ff1c55041e00a8f190eb648da07fc0151e320624746903701be0efc81885c7206615cc21d8906816b15cc2e34015802a40ca023c0412a7d005605a9031002a173c243842d008e14542cf8521020e3d6429895bd0fbe1f0c3a5889b11ae45a481c886b2069011e7ac8047002a02d4818842d0a6203fc5898b9a81ff14c403580ff1da2460c05a9031002a121c69a853f0b6a16f41c0825321a63e7c2b6903681ff011c05a9031085a00542e7848701fe40dc2708f590a622e6c29f85b50b7a17841298fd302823e7a023cf59027a40d425b806b175a3b4405a9031091a011c1ed842d002a173c243853124e6482c3e287c90ae61ef488287e107fa45a42b88f9f02423014129413d80d62eb476880ff206e00542e784871eb214c409e8ec30bc23f4c0a095f91f3d05063a79172827b02d4818842d002a173c243853124e61f2488287e122d215c47cf841b0206050207fc0b5206212c409e8e2a816b121c81980b5206e463476880ff07b106462c0903281ff40cc715843b016a40dc71583e109264634768903300aa121c8d8872b0fc203fc28a841681ff00542e784872b7a3d6205ad033090e01ac21980b50fae46ac07f903503220dac768419189322eb205ad033016a064421984b100aa00542e78e2b01c6134c24284168323003c97440ff8866468c0f688d6816b01ac07f803307c2019481a8fbb1da2122c05a8e2a81ff145481984331c56038c0c880e3086612c400a85cf01fe134c7688485062102d6243844b23621cbc3ec872b0eda1c9c39980d7002a173c26984b3096a12bc81c903d206a3ef404188691f3e40ac8b980b51fa503fe8c6903700d62eb400a85cf01c6112c07f41918b821f5a09ec0150b9e121c24740ff890a126424f84d2816340a48a4902a802b04f400a806b016212545d640b19c5602c48188283002a40cc2148ed1090e46c439287c311c240e43938733027a130c07f806b032240242778485270e23a41348b53205623d415a81a1001e538c097419185060054243813d098603fc03580530852003c09984ef006212141088269270d05060078e5a827b40d40589031050610a4243806b1eb240cc715853100820db446b8ed10f921f345d691050e5e12148b4953f24163e7c2f38fd2816300541418429090e38ac8198f590a6202c481a836d231a3b42058ce2b20663d6429882a105c100567ac9037002a175c7e980b120720a0c2148487206614c471585bf208615cc88291691f3e162c81a920b06da12141974015a06e3d640dc801501cf14c4819401581ce02c481c806b1a6a40cc00a8197032240bc7cf90f1077a0eca00ad037050610a42439109002a1c945198e2a802b1f0c3a5841f002a04f2073d0371fa617148188055050610a471580e71da2058c0a040e781ce121c0358bad090a126481a84af24d102c681b84b30ba20a0c0588fd31eb214bc7158429090e1752297c52f0332121c3a587ef27e6)))) (q (q (ReplayFast.packedGroup 6 0x4169ca800f06160c4c205812b020604149754453910a0f34090940f07d749d463643cda81e0c2c93a8c6d21423182189d2f906160f341f58885252e448c189853e87d7003c1f592f9079a027c0f9810f08a50fae1e6879d07d6090c22c43eb9062027c97c830b079a014c095810306b20fac89192970dee2214a1f838126f62d5435d92eb0c721b849dc43eb85a60faa229c2ff07ad0fae18592970dee22147d3927503a254241b1869108a50f3694b86f72a1249d475d430ba6720c2c03f808313050c2e185931324ea140c1e684771bfd0f361858fa724ea4be46ee83eb252e11547be936f28650c2e1e6830b0b3e166c28f853f02ba2fcc88045c18d26198223bc6010bc50f3618583cd267249d437b895122ea0eeca1943cd8bce0c2e99c84030a06408493a92f3023e0dc4185913f006e02042e0430ba672100c93a83810d6e097ca2186670b8211dc18586d70799179e37b8f5a8bc7097c2e045dd806e244cafa45d5848a0cc22e8c0831159170633193030ccd16fe0a984528b6b580c787459782a62562096c12d0b2d0d764ea835c85cf1b5c01082e7265218da2c4c3930a8b3374380452f8dae45fa220c5890c5e4f24291436b9e96055c6f1435d9bd6055c7a7409f86ba027a172c66f1675027e007809f1606413c04f82e5001e2c0a172c00f0e1a1bbc9d2809f0d4e1aac54886071195027e38693830dde027c2da84410b7e0b94874864f021a2fdc61683f50bea0b7c35d836b0ce2307c3378aa51e2e2f22172c44105ca1c34874864f021a14bc2a2854b180211fc46645bf88821c34874938322a62cb4593864f09431514086444189421c3437786a92706110477c810c888304d498985c30e52240421484e908810b96250870d0dde1aa487493830c9e0434172813512024c4c27487290b861102172c70d21d2193c25082f5013e4e0c0978f1f021a0b9474183f50aa62fda250c4a10e1a43a4327810d0a5f1c349c18c2d0a96151463085bf181112868a985c1133a1c349c185c122a62cb45a385b50bea0fb487486390dde1aec35394bd0c9e128408681f30a5e183c3fd88010bee18745a1867525b512862e893d50942491a2e8c2d30e1a0e14874864f297a454c92c8c0c8b830b7c2da85f507da027c38690e90c721bbc35d86a7297a4e0c8a9867105f61e643c987ff0c1e07cc38e85c1070a0b4c51645c18cf252d455289a709fa2ab2248c4912b6916d63869383297a43a42da864f18d2171461945b58b6a16fe2cf86b52ba916d6a5e8c0f0e1a52f49c18c330a9222ec500409f8b6a1c3437786ab021e4bbca5e8b070b6a52f4b0b94bd0b6a303c2da94bd021e1c3437786ab25de2c1c2da94bd013e29b40898a00813f16d4a5e8a6d021e1c3437786a90a4a16d4a5e8c8d27064c1c3ba85c324ca1a9c5f1866b190e2a1ca3c8abd013e51fa2dac70d270616fc77c8b9b0b6a1bbc08786a917ee323493284e91c3d16fe38690e90c9e16d408786ef0d5216fc2e092650b8f30042e2c54b02191706087870d270616d4874864f0b7e05842e09307021a10742e1907f0aa627822e0cbc10cde30222dfc70d0dde1aac08792ef0d5232342df45b58b6a145438686ef0d56043c97785bf9f0e4eda2dac70d0dde1aac08792ef0b6a16fc386938315e916d62da85bf82321c34874864f021a155c53045b58e1a1bbc355810f25de150c57f45b39bea04322ccc8170219160631e810c887f544421f456fa35a15442aa856f021a25e4717456f8ade151c60886690ade151c5258c068adf292c61c4555a182003c2aa822b0ade043c2c085b3161230e42a686c10b32467c0f982dd0836317c032931713562ac22d9c669185a153484d45998a9a1b045ef8afe8b032bf433485708adf16045ea868d0add16062b1854d17361a34948456f95fa19a42b74571821a158c2b74555a32e19a494f8555187115bea52810c8adb30f400780a30226436c539452f967e1074596451b9c32053c7a844d38372215413684a39fb23f6c29a8f42893f4acc6334491806200ac6f4833487d34c1cac083e902e9123e0df94e2883f3b9420f4059a8260d2c02c4363801e0d8a243c69708f7079c37040dd81ba14a2235c3911f0a36da21fc30922850f1e41994a0852b0f1c14a442b8d86539220fc19d2805023600f808c87d7141c1f543ff8b4232da1f9c60113b10f9e098946c80cf03bc0334047888a011a182c10506090f661a48ade87af04f458540178d0e005a173c5fd05cd0f0e5329264877f22e41eb43bd809a2caa1d9c04d16210c4e37f831286e317e41f9436d885226421b5c4f90d3a146a1b4c03f114628921b3c1e723790d7ea19824113810cbe77f8bd686230e04235416b880e49d4270813502d624a42829183236a2a72172c9ff0abe3022170ccb3056336442188d868543079c05182a11912045c1fc42a183ce305214ad0011ff210c470b42878a4214a435885070b32308a141d4b9030909562428a0884231b4453141eda016141445a80ff2591076e8518f791cbe3bc41b8909e83733b1476085351d45065683190471f06400484f8f031ce5064e77f948e83231c04352837283132f4c719417d801e2b320bdcf5f072105deb0192b882d74c5c1f341698b1a430a09ec13d15ea041c2a38aee827b2c0c09e8aff02d204845918af90ce229ec1c0810715de) (ReplayFast.packedGroup 6 0x60c0018795030221fca3482f9090e220a001c33b0006051400686710cde221a006c88f0ce6240a001c14503020bd427c879512de01d403c800303e651a4006840d080e243c4da85c121f6079c76c82431da9003627c8795000607cc17f810f05f21a6c0a288b50019000e27c85a312de05143ca8003081a52fc0088473001b1f9c03b807b001900462d18795081a52fc3f3807700f624fc02688b5001b178c338857d1119000e27c806500e61e5427c81810546168c0a2882f100a1f9c3b087fd12de194c03b807b00ea114c34c869b05be039c13288930006006c2e083ed080e079c144800d000a0bdc3078ecb1d5e24dc32e836f0afe3b3c1868ec8801b168c039896f01ce099400d889300ee01ec13184991e160bdc7cd400380e625bc15180e704ca00dc44982df001a02a403b807b021e040c17f92c9064e46d450e8097251a458c05f80031f2a07546fe8fb1029600a2001c1030d6e25bc0c08011000601dc32e865f093248cc2e086d9129e079c4b4832b08ee01242348fc71e7e3f1470185350439012634b869900921882195c56b00ee0cac1968f911f660e947d64049801a01dc23b8f311f4237c47d18f8d02960122234c61b1bf63e4c79c881d1f5d0c9e039896f04ca00dc0818c230d6e15ac1d181810dbe01dc03a89751d6a197432f83631d7a416c9198969065611a475840e785be1a6403984a50bce0c9c7598103006e039c2e045e792de01cc03b807b00f23eac3338103027d0c9e4b7807308da170407380370206025c8b1837b017a0c9a2e0c5e70301129616f86990b46060403984a50b82126400d80e70bcf048446145c180f601e480782f71e35129603a80791d8e0bdc00240e78302079c4b78073006237443008bc30be6084c4b4867501cd114e27c896f00e6114c44983f309030604090895a88a713e43ca82fb079b043c932426380e625bc132849908a6098c35b856b030201ec9e7836f10ba24541e681e712da12043538339047a419485183a52005120605f85c112dd114e2b5807700f63edc9e7836f122a12021e6c56b0746060436f807302420d8c43a916b25a62512151c6b105ba0bec08791c712e6244a0a2c56b09f220c43dc879512de01cc13083cd11e212944b783810b4615ac0c08261074601ec03c81f305fe0be408782dd25d64b64183838907520e9c15f94332b02149c24c8665209a3d8c1518675069205145ca886c879b25bc3ca84f90302209c8628073079a106c0f9949705f20b7497592d902e60e2443d8675257e114a1e6c181079a07cc20d43cd8f2a1f9c17c869b079a178e03b807b0afa24da27cc91f001e01dc3b0807509f222c22c2c41b030115ae2b588dc8af7230ca3488a88ad706044ad814112dd13e696e887887d722141a34341825e1adcae641818306060444a41838ce2256a0c0c57b129615ac0c08937070215ac4bd83b107d506064bd870b10f21ad403b807b00ea06041a0866f07021c042cf8919259e13e43f687e50ece06bc96e818310c22d344584341868216120c0c97b0682060446883810761060603b80750bce1fb43b38181030606bc087838112f601dc03a83b10bc6215c96e91471141179e03b807b259e0e042f1c97b0e161ad438083b10b3e23ea2bdc879068215ac4bd807700f601d42f1894311c64b4c0da875f0fca44e427c84fd0af6249449a85a52631178e03b807b0bc64b4c3af913925ca15ac49d45e3868223722c2c66f11b115ae24b890b0cde256a253c26125d64b642c28389273e199224bc58712dd12068358fe7074a414a23bcfc91f4a186c7e044698c363ada193c07301a60c5c03b80791d663ea446280ed064e37ca229c9630cde24421f5c66f11fd0f961b88658879b19bc485434f976222921a0c09f12f50cee00788b0854709843a9898323a21992129c6b712a5057e00e92f6824f020404180c3018a49e203ec0c91e023e9c082807d21f6124c09384690a7d049e78093950a7e16f4129885880fb22140648f01272a049c29f85bd04a60e048ce806500fa300a093c0c90702167c35b84a721a63e72064c0c9021e0414442834106c6049c1518fa72626057c20d810d048637d20afc33b18ba211c0af85a916da2974598948715f5057e59086dd02be4f02151c341110a03241b1811f020a0e0435b851f29464dec35592310a7e22141c092a70b7a0a8a1a0c0c9020a22141a094a129460f94636865910b50d0608285eb02190c4e09d815f8cde29145ac81b517b1032629f93950626221429580c9034206941a0815f079a3c3c75f8f911e8e0524999434182ba0d8a064d307272a22148d7911103a6041497c95b502ea390c2818523092e169418983810192104c02b841b12aa1abc98a40c987ca198442d80c9146e2c5c5a88bbd20962ea2064c85b06820324538813a86270c4c4428bad2a9602ec1c0834f1f4e4c4c1299111231e0dd21a7cbad017e041428194a121f60f949cb92e28627041444283810a064e541a78363260e4be418984910176552c88881750a6e1aac1ba434fa72a0414442834f14aa4be21a7c1d107d60f341a7810c87d7463434a43cd825a04844c5431392424be2082d43f281e2214082812107d504160828c4f07990416229940f061622141b1831324ea145408285cf085214ac42d8bf10d1615ac3ef87c31e02120484588d72105)) (q (ReplayFast.packedGroup 6 0x3040bf835b053e50342fb417f8d4201d429a833102fd09360a58cf0841b1bec37e86f50d6a1adc35c812f0b11010e35286fd041a150403a80430c9a043410dc2450bed03b62f38ca48087083415a8db300ea184429586a10436010c16d80ed1e4e08e41198d71194a330c68f8d6d008a0c8a021c6a10d3e0344021421b856a36cc350869f01ea119ca6d82da841b0834156821b034e36aa10dc2cf0741083610680750d421a7c12282390c65083603a82ad059e0abc6b482690df61a8435286fd0dea11d4344819104f609f466184c90b760834652821b04760934afb91b308b5093635a86b704b2094c24285828437329468f86110d6a1adc00a824d054a076410d864d0ef2096439984851031083603a82ad0dfa1a94344957705aa08322ddc6b511da2de2264c6b50d6e2d8c1c58c1885ab01d435095f70e7e0b52106c52b0d6e1ae408683f51ad60cd4b43820c88eb1a9423a42af8d4a0abc23ad2d910b50abe35a8b44855b0ab403a869f0d4a1a8c116924d2bfd0ab603a86a10d3e1a9423a80c301a20abc15685d5008511d603a86a508ea03c411694eb0399123e350869f173d11d63528075045a53ac90086fb0dea1adc0bf8be90bda17c407a84ed082a22ca0bfc6b504a501d60448074814b1a2c5f88d7681131a9437e82af29e501d6044824502fe029423a80750b82123c0e9c0f103a5123e0b180758d6a1adc35c807488eb1ad4044824102fe178c328833105aa19aa198c6fb0dea587cb1440a58d6a0224120817f0bc608ec12286510dea0cc4052841b0fba587c16a90de814b1ad4328852b0d4a27bc35b84290c72048468f8015194a032c01f81d910521e54b039695135201bc8a080a486631a8434f86a5055e0cc20bfc089048a14ac35b86b90cbe11d404482d905a60b4411d824504821bec34f86a3091e582c0bf85371166132455c841a88eb0b4c142c6b526a5022635a861f08ea187c29586a101121874659803f050a3f542dd90d90732132c6ce8d911d5a36622ddc61f011235d411c8d430d6a32243128da4850b1ad43458bf11b49022635a861f2c160afc34f86a50dfa1a8c05785bb011208e411f960d21b20a1479195730a750a1635a8c89050a1b1435c80a31586181c30a8d190ce707ec64046079a5e07ec30340898d6a322435286fd0112005430b8d6c8b771a8caf542d585aa0b3c2dd466b8df61bd486f89c88cbf04bc106465591ea0dca31ec6b70d7204ba31bc12f0f550a7e37d86fd053d188e247960d12bd187e30f86370c7a1adc35a86b9019620a41eb8623181d18f630f8c788c6f079c0908c788c3f1a8430f8fd51cce18dc0f390bb2d0a4c7c29f46378d42187c7ea8e670c6e21bc6d2968d047235d231bc6a10c3e1a7c35188d50a6d189630d8d908c3f1ae4115868b1b4a187c5d582ab1a5a18dc31e8121062e35d43378669161207ec11c83431a8632cc15385db0ef21ccc40c8ccf04fa189231ecc7b0cee320a31bd33b18f1187e35b822b0d16369430f8aea8c472abc536461f8456354c32a8c7b045635d409085610692280a30ecd2d047e35d2307d65102190cc67ea833110b5181e35a8b79167a026c64245fd993e32ac30d8cb48bef32942f5cd710bcf10dc6b645e38dfa4e3c6d945c1ac3e058a2ded499286e473a2dac2eb00e50c061c58960858b036c13982c485cf0c048c882e68b270484630458585e256322bfc1210dbe24142ac8c608afb2a7c3388c08811b1574046457b8f2651a22b5c00f0279157e35386ab1b6e098475494791e45025e2fa80968a6b193479342e585ca2c6a23dca770a8e29e2173cf291b96113479640cb8032032a117c3811e422fcc74a81d306fe0e7c1ba401983ce46f400c955708f500664428018811b158c600401988f61afc0f391bd1916079c8de80191556272a00cd5230a6a00640468381271e11ec35d853f11b63f742de855f006e08bc9a582e68abf4b3420d408d83ce46f400c9201011a311c93b89648a6b079c8de8aab0c45006623d86bf03ce46f4645801903ce46f42fc8c170aba480c5dd401983ce46f4a65400380060062035c00300d5146e00191dc89ff000c2c944f9800613fa252c0031255126e0018712892f000c5d2448780064f42240c003205911f6001873c88ef000c38b446980061d0a229c0030ff10fae00191a48757000c3a043678006466a1a8c00322310cee0019166865b133432d425989d2103c5ae825920ed0caea03815b14090c9e2068892861b376c45542f78cde28ea151c55917f90a260078ae284c72ab43388c4c843b50b423e420dac0e33720eace3b061254420c1c0f111e9060611593b8828b003c1f540e7ac06079c1c940a991ee058a04bc9710f25022615690bb093501ee2628ab280f3157c086407784c208349754075825e074409685b480e74b64130838907563a5a024cae71442022453e40298a3605340ab8dec80230d4445f400da7a604ba001c181000620a4240847b0d7e25a4360836712de24d444289250aba3a8447c4003801e000c0c0802903e60044006836708f6249436088851269003601481f3001a060420d896f0ad60e8c3fa402980521e540c081210af500a6001879503020d9c23d90bd116d004603d80770fce4b3c006800312de15ac1d181810b0a125c4a183670fe90036007800d112a22c40fd895a801b) (q (ReplayFast.packedGroup 6 0x1adc1f08493082d02c605880430dfa1ae46528d6b038608dc0f08d75283a35b421e817f0c22184c6bb84c705761a3c05b962f1cda0a3a05bcca50086355c07086a11ade199c1408cc3007602dc6d3417f9ad635b421e80431aae038437d86fd0dea1adc35c817f2d160f846b788ef2b7615143e6936d0e5e050c8f7417f8086355c0708d6b092605fc9c58d6e838702c46b58ca50086093c228810d087635b2071c6a10d6a42ec3318bf0816302c402186fb0dfa1bd435a86b70d72355c6528d77053a0104071824f1aea0784223945504d22c3c2a28519120a302460a92d50241038e65280b1046e00540218d5701c235dc350869f0d6a55ec6b68429145503162b78bf08163010c058824f1aae329400a8d6d01c20104218810d0cae193439287c311c235cc9378d69018a39b46a39249063233c2062cca50086355c0708d6f0dda02de2988cf08163131c35086b9046e078415d80b11ef60a040628667016e1a3a062c3ed08b256fa058c2bb03c208dc02180b1018a0adc6ab8ca51aea330c6a3826d052e4af2062c0430dfa21bc14740b1816208c405bc6111aea010c6ab8ca51ada35bc0208ba081630fb437d84a90d6a08b46ba8cc31ade123488e40438162070c31c80430d421a7c35a823a816302c411c8ca4816303141228d6d018a0914021810d086e35c4021810d0862031412280b1016e596c23395b7090a038c5ad817f9ad6127466140e3828609ec10d40c580860434062843b1b210316021844f021902c6021810d0d6e1ae413480c501625234120820c818b09a4062817f01c5095622782b084a7010401f8d2282ff02dc021810d0df61bf437a8217048a596c233817f23a9085e0739205041b0b84076c20d085e10f465440e7999e332421e8c9481c7038c021810d195e363421e8d9d048a35c2071c043021a5a0c021810d048a03b2062c0c504d2010c07381c301c60434b408d8c81c718e4021810d01c608366c284471955070e0738d9101ce09146b640e78086043421d80e682ff085c0e183be81cf05fc0738cb282ff010c21c810c81c703d415580b700861a8434f86fd0dea1adc20796770926099c33080e308ce475410b892f03860f4411c8f12818b010c08680c502fe10f4106423b8c6602ba106cca104e232720bfc17f04e2354c1228d4682ff34b41228d1e818b34941388d4a816f010c35b86fb082a0fc406280430d6e1bec20a895d016e043437e938f09da0904b284043ac16010a0a8cda31a8228ac6c7408997fe2112021c043011209140b1817f0112050c0218429048a193411d8241194a005468f81d9007e01bc392917b041a05446b4420d81e21a84464934325360c5ca3c85db0d160a9c6bb417f81120eec1e28143008610a46b48ca50476090400a8d1f03b200fc037872522f605469168cf081cf091465240898d6e1ae409780430df61bf437a8075048a151203ac6b70d724eda021c6b50d6e1ae403a8089041a010c0a8812f01ce33540ab8c9682a31bec37e86f50d6e1ae468b8cb302a218da021c23f0d6a10a40218a0504a6345c659817f01be47642e7872f0fb2095420d84e109b23672129c6b5140a079c92182d312b1083604486b500ea35d410d8a0503ce083210dcca51a121bec37e86f50d6e1ae40a88252811301d4350869f01e2086c6ba827b011209643088d6d0c6651f411984c70996347c6528d71111235ba12cc21b00ea35d437d86fd0dea1ad435b86b904b1022604480d284f71a7c352819f0666083212cc56d04a704bc2a2421b80ea08e435a83c506c603c434f86a523960ce20bfc6b50d6e1d420adccb3270e333a071c0cf017e03443508a8c80eb010c03a80cf017e034435086b508b6247423389dd0cc215bcac4407581c61a8434f86a500ea27d40ad817f056a4a6c63f9207241e216a0bfc15b00ea1bd479181c10fba058c11f841a82b701d44fa80e30dea1ad40ad8f2303821f74636415b8d4a1bf415a929b0ca901d603a8f2302b6010c35086a30cf252d458f872882b701d435b804302fe172c0ad821a834707ec582417f80ea3c8c142415b869235ca03ac69f00ea0d244d94075828610a402186fb0d46056c11c823f02fe23240d381a30b2201d40d384291a2a32c46d08d2b23b21cb440682530d6e086e0908bfe82ff050c0bf821a84a71824323421b8d4a1bf4ab98d7f19623504695803f03b201bc3928cf922f648b20bfc0430df61a8c2d2807502e216420adc0bb019a010c37d86b50d46058c4728e950b22222c35286fd2ae635ca071c6fd0dea0d6c071895f037e0f441cd885302b5038e16886fb019e038c44b91c081c70d6c16981430d3e0f9c06782d905a60b4402186fb0d4605fc07189dd1166163c3948d7281c732942148d71138a1cbc3ec872501c635b422b821b243a121467891d3113635dc2668d7284371ae4a0e853882ff033c02186fb0d421a7c35186110c6651f41198467099a20842c78075196236846c78d2b1b3622246cb415b86b60b4c1d1814300861bec37e86f50d46257c0df83d10cb6068c0ad859100ea34546588cff239a0ef466640758d6a222a021c17f008608b403a404382fe010c11c823b1aea25746528d6d087a0434311820c82ff01d4350869f0a6a04340bf80c5019e123c10d863282ff010c35286fd02fe55dc4af417f8d4201d429a810d0086) (ReplayFast.packedGroup 6 0x1ac6518ca719560a6c031842d1952103c249849d090a32b464a84b7008a036c1398a11031a066c64d90e7196101ae08680430dfa1ad435b8445087636146ae840f093a12141498cc904e62d6c0a1836c808f327421d8d248023043435b808d15b1001600280b1008e00446d08d81033632cc696803f0086359414d80e100ce3642034c06b1aa5019e21d808880231bd405880430df61ad4328842909c22ec42f6804b00ce00440348d2b1ac6363c14d80d5032e33e206ac0431ac6038403691ab094a28a425f8d971b4639b4345806b1aa101a6021819b00d2356c6c280e1053612f4296851a8023010c6ac801101c24b0a044c4bd094901a60cd805d008601a403687250f8623846ae8d250536088425c8d931b1639b43458d4b00d7194c04e40698086038406b8d5d179614b4b038cda80cf010c6518ca9194e32ac658829b0a5a018c25e88e10336581c8d183eb192e036c5e58c94808f1a7c00280b10d6a1adc351804709d20ee421483990472114429b80671952329c6588cb501121c0c5fd8b9280cf02c4274845100960ee41cc842900ce3b5c06b806d0e4a1f0c008806b055205fc110823d1ae5019e1068e2e808f02c402186fd0d6a019c149828b093a3b5c106821b0d3e001434580b100861a8c21482390a6e011c034807b01c204e46b34069a17608f44394067890a1bd434f80050162010c37d86a50dfa1a8c034819106ea274c06a842909c608e4228804b0a6e05446518067133e011a0a8c6a30d3e14dc02186b50d6e05446ad8d5d1ac6359c25f852d0f964daa0a8c0e100da1c9439387c30e660044035829b044234ac07088e9199a054476b820d1bc108e60218cb31aca34b46c08da11b4a038401f829b0443066c26084a481ab001405880430d6a13c432880d501de32cc6b28d2d1b0236846678da500ba00fc14d819b04e643ba10dc10d0ca20b8210bc68511d106f664a809d197d06966548cab193a0f0464f417f81ae01b439291ab0f8600440bf8d8f1a761304240417f80ba12fc51584530336350209cc0431ab6357468e83c11a65035e02180e101ae3302062c043049501ee214868b01621a7c35a86a308a2012c29b806d0e4a1f0c062806b9b2636246d183db23f101a624280050162010c35a84ad09b604343288217196635946968d811b4200ec06d827300ba0a6c0cd8a10808f1a2c35a80c5196900466bc8d7b11c235fa002c6a50dfa55dc26280b1008605fc02580051b0e32cc6b28d2d01c2004407990e7117e17842778429090a01b439387330f7a23a46678ed71b320f741fd80430df61bf437a86b90a321eac02d8f2102b20f3a008c043000a32cc0588d2d02fe361c68b80470e5a1e3c12580431aca36041d2829b0d4a1bf473a82c51aa6333c15980ef00f60dd2002c0b102fe012c35a865108520044110800509c2019c070806d0e4a1c9c395872d23561eec399876d0f1e04e4070848500861bf437a83d3098a23a4034829b00d634346878cb9092a34443768463145214ac2b98c6480d3131437d86a31af235ec66284951afa1bb4295806880d7055c07086b50d6e1ae40c683a5059206f45b08559027607ec56a40678d6a010c32884e1090a10a4058804b1952326c6538cab01ca5a4c14d818d0436018c1ed8c95092a32b425b8a2906761efc33883fc800b02c402586b50ca210a4110804300ce00140358c9b194e3274b498ca5047a327c0d2878d0ef638b464c41a585360b24162826926163252035c6b50ca210a4070806d0e5a1e3c03581399a4220dc681406b8d6a194421480e100da1c948bd80430dfa1bd41e9806b1a16342411e8d051c5a33aa035c6b50ca210a4070806d0e561db4392874b0d4a055c0358d791af60f6c6b4823d1a6e0da451582990936360c07c8cf306a204e48b484b719fa35f42c581a51cda109a035c15701c21ad435b818d074a06f45b085cf0ab20c4a033c0430dfa1bd41e9804b0d6e01ac0338ca919361464b498b6080d7010c37e86f507a61adc6918d211a0614641d28b6080cf581c02186fd0dea0f4c0338d0f0a6233aa033c0e100da1cb43c787270e661adc67a806b0a32019c5b083a51af501ae6bc8cc7059209a473b4067ac0e14c435b851916c20e94679400599ae33846718cdf19aa325c14d818d074a055c0358f57096e09a41398ce500ce0012110c0430162356c6518d071ab23474023872522f6355c11e8d331c5a33ba025c2531952012c64e40118dea08842f088bf00223d6c79042218bc21adc35a899a84371adc35a80430dfa0214149899a82ff1ad40bf84510ca105fe0588043196635946968d811b22038401f80b721ce22fc2f08429077201b4242849d0e4e333c39988e8816f32cc01f80431aca0a6c37d86fd0dea1adc68b818d016e12dc6cc962f07c2124c66793c504421eaa05bccb300863594070824081631a8434f86b5016205fc02b80b7048608d4319821b191208e42638b890475090621d84a4847702c412182350d6a1a7c3508633043632243458239ad0a5a3a10dc0b102fe08d434f82430d42015c31980b700861adc106822b0d1636446cc8cb31aca350c6d2963f096e038430d8aeb0aba1c52106c6a11e2219820e1c6fb0dea0af40d389c9065905fe0bf8459048602c20bfc0b104860434170817f088604320bfc0b10486043412a8ca8816f))))) (q (q (q (ReplayFast.packedGroup 6 0x329c64c829b032e0d9a004c009016e00140588043000a004402580090c221bf46ce8d912ca201bc6ba823500d501ee01f829d04ea5152008c043000a01ecb2682270096002430886b9016236746c8947d2ca201bc258941d258a34b401f86570e4a1c9c3e187712b763664b1780111aa6087c04e80c58cd207fa058c64d047a17ac086407b801202da037d65108ae0432035c2931a5a58bc01f86571b32484c8fa404b801200140218d651ac2328c6ae84370c9a0432008c65d1bc100260088611000a08b4025842900de08d403580432c9a1844404880f0f861cbc03692a10012019c40d8d2480df18440088005009610a41168d7100de202440787c30e5e35b4b508009103501be214861100d501a621480432c9a1ad4034806b8c8a048432140699016203c3c6872f059647bc1d1814306c5019e69482351ae1012e086843d089a3632008c005195e0044086843519550126b1795bb1959004631c845b000b001431c804b00221162009c6a103ce08ac1c6943a8023004400286392c02012a008c069243a012403380b1000a012c008801301ae01ac03d8d25197600ec037407b81ae010c37e82930d6e488c90e80130d6a1ae401f806f199209ccb43841b067e338a037c4290c72010c35a8ba11b4e18448e182310a92461c1fc406b8162012c21480431aba347401f80ef1b4d01a60248067016200140258011002610a44ae863900861ad435b848509c2136c24e891d01ae061c0348d5d1a3a00fc6d3852b28c101a606b80691a4a32ec25b803b094a2e846d3829d053618442968d2f1a4249bc6954069807e195c39287270f761ccc4748cc9174212dc1ef86110c261194ad08cd08093019c02584290162010c0248485092612746938d5f042e332a024c005009618e4b0086b7244602c402186fd0d6a1ae41499687083601a4409806b1a3a330466d89410092068c19f406b8ca602c420d80430dfa0a4c008804b0852001431c869f0d6a1adc35c806b197605dc0de918727d242ea035c0b108361ad435b86b900d61a0c66b406b8d6a18c2034c0430dfa0a4c35a86b70d72349c6af8ccb19ca09cc19f40678162019c656962f092601a2009c6390d421a7c15d862d0025019e002804b0c72580403380b100d332740218ca3192a09cc37e82930d6e488c35a86b92d0e106c19f8c9680cf012c65583df096e01ac0588c9d0086328c0088429000a121424e8c9511d21cd439891a30f764c94add8465196a184432992fc8097001431c80b1021a012c0a18069090a110c037849d01ce019c9fa406f889e32a2034c0050c72043435b840f1be9012e0588043000a18e435a824b015e08b408686b70d7203b474383930095019e021843d16b635741398d248097338c21e8c96808f32743058ca880271ad402186a10dfa0acc114828b0cc608ac56180e31ace34bc1358d548023001431c80b10189001600286a109860044263866109b638ba002c047002210a400280b100f601a4228804b0026019c0a8806f00861f0c8bd80df01aa038432b963d0e5a0ed469840df9a3221f468d40678852010c0ad87250f8645ec0338d1d1a4a346409c80e114560af469740678852010c03380d59aba34cc6ad83db01a9019e214963d00ce34e41ed95bb084623842108d3d0a56350425f808303863512009c0b100220014023807b00d2114402584290026020411e815102b61c943e18d0901be055c6b68d6b256e108c47084bf0a5635cc0e18d7682b7010ca9f86571a0d054607988f68027004c037c7250852195c03740138572114421487c30272004c6a48d4b084623841ed95bb0a5635442108d4d034e12fc0418897065a355209cc4291a4a348c1ed95bb084623842108d270a5634ac25f8083117e070c69740138f861e0c2148043002635746ad842301df14c467740698852010c6b28d2d08b23644070803f00da1c9439387c30e9645ec39995bb2c7a36646a1881300d20ae469680431aca04e407980ef1a2e333c1b7922702f2340209cc081044623dc2128da119f60d749f98d0080f7004403d80b10c22001422c8d2d0086359421486fd2472092c85d8ecd05720a2c6a9802d243a2474902826b090a067c1ae815a80f71ad435b807b2c12518203dc0b1000a0044308813909ce01ec0d388d30d42198c02186fd2c2901ee00884e7008e001402186fb0d421a7c37a86b50d4614dc2f688f70cc601ec2b780e117e2359a09cc611247d011e008804700d732ac350869f0d4a1ad435184c3098e131426d84df195a198465885371e6615542968460808f0044659845101620014214864d247e32d404481a48023001405886b5021a04e43288611008e518c64e80431946043437d86fd0d6a1adc207849d090a10541498c95002209cc47484dd09ca0db439a96270ef6034cb1e82b9193d011e058810d00d6011a09cccb300d634b205bccb3011308f4652406780863574b1e8d3a800b0014058808900ce1934696406781120014033864d1965019e044800500ce19346c84067807e001404484290c22010c350869f027211446b28d810c6651f4070829b016e0aec036806701e61c946d087c30fa656ec6cc4139800a224404440678336019a02dc15900b501be21480430d7201b4a9f806f01ae341c0a1815500b6336a06ac1d927b90226058810d008e043405880430d6e) (ReplayFast.packedGroup 6 0xadc1378d4e80cf004c0028009008e0044022803b0532010cb26814323ae1cb43c782c70e5e1f640338069096636a2034c3490086593414c814323ae1cb43c782c71dba010cb2682990286475c396878f058e0b2c9e093568097010cb2682990286475c396878f00960b1a033c043000a0044b2680130012011c022803b0532050c8eb872d0f1e0b1c1a4805d09fe20dc76e8043000a0044b2680130012011c022803b0532050c8eb872d0f1e0b1c025805b8d6a1ae41eb8043000a0044b2680130012011c022803b0532050c8eb872d0f1e0b1c1658349021a016c0f981fb04965134641405b8d6a1ae41eb950b2c8e320c31d8068807f1ad435c83d70532475c396878f058e0b2c003803f2d56542c9ab403b8086593469f8d0500b601ac020803b00ce34e465e81432c5e475c69e872f0bae12bc943406b80da1c94396872f0e961e3c3ec8837107634dc6a0806b069249446a2829d096a401c82081ad094901ae35a86b724860c5c676814b244228142a389da80b7341408680430d421bf437a83a306b60f4cb05806700da1cb4397878f0fb20b2c820883b016635146a084d7117a49bc2e78535223d0116021800500225934023801300121ad4022805b07460d0c1ad83b7066e01ac69b829b05961e348d5806d00cf00f4033406b85320b2c3c691ab00da00f431e8cdf0632334a033c6b70d72019a02dc0450352010c00280112c9a011c0868013001201ac12586390c9a01bc02d806d265e51543978d3f01660a7414b87d909aa35146988e6d091234f202dc6b9007a00ec01f8cd700b632ea037c0432c9a01bc02582990d6a1ae41eb86b7019619c4414883118122ddc64187950f72077c9d4836929ea5aaa037c2751a3101ae0228243000a011c22d810c80cf04bc66c404b8d6a2732022c6b50d720f5c021800500225934023810d00260024123824f03e618e43268015053201140a191d70e4a1cb48bd878f058e01264e696470432032c8ad81de808b1ad435c83d70df61bf437a86b70c7a151401e932f0ce2286a008c011008e043400284548023004c0088057008a32540248009193e0a640028caf01d2011c35b82c70f221f64025820300ce1214245922312fe32b2033c6fd008601140238005195e004c0748011192a015c0248009193e0a64163878b0e661e443ec804b051e249c047892d095e445c65a8cad0c2239b2025c6b50d721adca228a9f158612142ac84d8809309a413689b5194101160089639008a0014657962f195a004c0048c9f053203a402382c70f1a468c65586172b750116b17801100ae1ae4134890f2c6e1ad40c08cb2802300140098009193e0a640308caf01d2011c02186b50d6e091c65584b100220114024852b06490126b178cad021a1ae4b0388d7192e468c07f805b1ba60faa022c043193a004c34f86fd0d6a1adc3518293192a09cc29e8aa680230024023810d0086092c02485fd193e32ac123864d193a004c14c80112c5e39b46d78c9519420114025878b0eed012e0ec91890ee203140ee4011800a32bc25880130012327c14c806101d2011c65683df0096581c44f8c972346056400883ea809714c464c4049808e00246558c9f193a0764009963b17661e0464a87cd0091011e0028047195e10cc6554047800a112c21d8d8c8027012c00280431946002469980470d6e1ae4097806b021e010c6b0964d00261cac3b686fb0dea1ad46ab835b02b233bc68385f107de062c038925f0bae0e9c6008aff0f6a2abc3ca813b228226a2025c04319b61ad435b86b90096019c341406b80860d246ab40678086355c1a481210d6a1adc35c83d718120464534404b808601d466d40478086011c0aa8cda808f050c31e401380861adc35c844b00da475c01e81430139004664c818b1935002600480050d6a1ae400880471b3a028c00980670ce6010c00280090d6a00440238d9d009608d437e86b70d7201bc14590bb06920a8407e404b800a00446b84047847a35c2008c0430022002437d86a50dfa1bd435c8047009608f4035826900f642ec18b834324720d241ba80891aca34b46c08cfb04e6065c66780ff083e1eac31480fa81131ad435b86b900260a84044409d825e336a044c6b50d6e1ae4640953d025e335a03dc269047a1ad403d801326a501ee0218d651a5a09ac6a9406b809608f402380430022002435a86b70d7201ac85d9239069201ec00982a101123d4c66b40898d6a1824640407b80860014b26805d1aca34b46c08cfb007e0a6c0cb84971b4a39b43078d99085212bc252406b809608f40238043000a002437e828b00de5944025823d0086002437e8047051601bc035801080df1ad40098ac280d7010c3508d651a5a01ec6d282bb0155012e0238043000a0044b26800904a21ad432884290c72010c6ab8d1f009609d4950872f0fb200fc0218d5728aa02cc14e829b09aa431c929404b8d6a194468f80431aae10a4950872f0fb200fc35a86b907ae32040fd9455016619bc26a4047801200140238235046e35d4009822903c201ac350804b04c2399a035c6b519021bec35b86b9283a3dec6b584ab1379012e35a80a4808f078400486a50dfa3a92008c011046a3292008c009011232cc00986b50086328c0028caf190225dc35c80a301d21bf464e80472a7a07ec149828b2c5e42ec6569239095e)) (q (ReplayFast.packedGroup 6 0xd24989868d023e148403280b31bd2500435486ad0d6208948c18455241e311c26d80a903e1022e00784070b46022c00f80dc8117003c34685a3080e0104095804d023a50b425440418b46101cac2808b09c6136c062832f0082022c2708e9b016f159c4ac408b880e1152020c0b7001e101c0628c9103da504c00792750b46101cac280c5068e022c346812d03a218fc020408b8116168c203958524ea498c527852108b2115411e82230e89010600784070b4614542148e150082013406e40419fee01042428ec5217206ec7ff408b8b46101c294800f018a49d42d184072b0a0d1ca098515090a10a43d38039009a209409681d11fc63f9475f8e0901161762062c5a3080e56141a48de90a42089473240b7a8264ee2059c40714cd02c670e8bd704c20cbc45e86488157387477f83d4814b13a4730810c811f1674023407b824201ec046c00d167501ee086807b011a023c051c5a1013b0014aea407b800a023c03d85a32ba901ee03d810d0137158c74d408f8cf201ee090807b18c2158c08640898e1e017203dcc4f024249ec0864075a10214b4849407385be0e2c3cb40718aca0432037c2df0601019e1c587930f2a43143da8f9918960ea2025c3611649011e13180470096019c3858c5880cf012c02e87a880930fd40864047808e012400c806714b620a46268aaf17f9019e007804b00de048400c81e71052019c20d81f315c601b63ca87fd0c6a0be4087869903ca4612033c06d00ce24f46f4406780ce27ca036c06713e601bc09082ed005a01b4131406f84c6012403389f112721ea46f482ed00db37a4018802100ca26ac12e85dd1d521a341f440678096003c0a1806d021a019c03780711922106c0f9804914b22bdca3d801880e3019c2b08bfc80df019c036810d001e050c025806f00e232442b08ae880e30a24037c06d021a003c0a1804b00de01c464882f680e3019c0378561148d01be033812100da00644148795021a003c0a1804b0ac2044c17f81f3083632445fe406d8ad2019e0338c5880d736dc1c082610fea512c7914069a32a0612033ca5b00d6012c023954d18b652c4597405b81ca0d9a025cc49001e2be462d8c4d00d201ac03382df14b6016c02581b507161e5c3388c570f5207cc3fa8aac80d7012c5b540698cd23132033cb2f00b7098c02d8c5900ce504c086406780b63164175834b06a6016c62c834b085209a40258b6b1892296c0da86d518b6314c0338c570d1619dc7f781d11e422fcc6108143136623148488eed09a22d6c729406798b6314c362838100962dac6248a5b05d62f5c1308073073a0e7c279927f24da1ca202dc263000a012c36f871125c21ea462485a30545012e025813100b6531a02ec0052019016e0258bcf1892012c098805b00ba315a02dc05b0b9e1ca202ec04b013e316400c8827218a316ca4490e318a5016e02586db0686095a025c09f18b201260908c4c808f003c57c404582d61a32021c205147d00fe20d81f30032209c86288290fce1e5401f833d06f20824313869b09fa2b8201fc38117ae098462a839f073a00cc93f403d8c0200c413282f10b0a0e3ca20403b82422dda008c601006200842f9400d862e04845bb83170242320c18b885b0ca61b0c1c58011001a1b84863883925be209c41884c1031e1e7c3dc83a7053a039401d400d862e0484007800d2a821edc3d187b50f2a1ecc361809b0cea4fec008838b10b61b7c534895718f20f5c1c882df296249840888adb08562adc51381f903ea0a9c0cc96b5000500ee0098680801b00ec31c83170242003c008838b10b6194c36186df12ae31e41eb8ab70bf20b7c16082c3001a084c01e8675173230b42a88a2727c215ea01ec00f0dbe0f5c13a89be80770afc0078011062e216c09086df18f211ac1eb40138f621fc4234848700c20c6a008c61107161b0c36f800f0022026caa087b710561e8c8de861515b6028a008c00f07160c5c09086c30dbe255c53483d72962004437092df105206a43ca801280230b7c1c586c30076185433f867d15b63a743d081b303561e54008403b87164d9441e88430f2a1ee41d481a9035e003c009c6df07ae27fcb1a9140802352dc1b3400d88de3a745af84c10d02063c3f883aa801303940c78366800f10cc086400580860014008964d00ba011c086801300121ad435c83d7008a001c123824f03e618e43268d71002a342414c84ff001a050c8eb803f0e4a4cbc8bd8048801b1ae435a80432ad635c468483d7001a019c1268a052c8e26b2006c6b50d6e2e045b085611371001e02286b50d720f5c021800500225934023801300121bf437a86b700760a6400683a306860d6c1e982cb066e0e243c682df23561dec950806d000e00f4b1d82fd0d9a1e4c3cf831f23b604bc66a400d8026001400480470022011401d82990d6a1ae41eb86b70096490c18b836900b600340338b8116c226e400c81172529003637e86f50d6e1ae468182431a2e079cb2b8cd526da0754134800d257a5a2c68640678532017435b84ff074a019c3c290cb182d019e35a86fb0dea28140db85f118e5016e18b8d13103a33da025c013000a00240238011008a00ec14c80432c9a01740a1834923ae1c9439691ab0f1e0b1c76e80671a2620dc034805b009501a668982690532120c0c78d9507d613046cf82751a52) (q (ReplayFast.packedGroup 6 0x1dc2ae810d002e4904006801d17ea2cea00ec0770a8e005c00e8c2c80ef15844ac4045808a51e432c956d0702196413080e680db010403d406b9d32011a00bc66f002d00ee06b8110802f005c01d866916ae05045f2403b8076005c5f6403b802e38bc1d1834d002e01ac36f803b0192098409082eb17ae4bac1c48785218e19d4a2192db0cca1ab40368077008e499ca8a407785d6387403b9497083501b62cf88fc80d70484337806d00d6027435e803b0032209c86288290fce005c1758bd704c24bac1c48167172a1e1433a85a52886199422f92cf008e129c0b9841b0822083c5488aaf1485027600b89d680db005c717406b86ae005e03580170ad6048400c88290fb61e5433480d480d7048400b88850add006e2d195850035005e04e810d0242079c00c88290ad6005c0f98dc107ea0fb431a810f10621ee401d826907020bac0a0858704c24bac5eb8047060e0e248618db516c2305c1d483a7172a1e142d880e5123602aa00bc09d021a15ac17a8121003220a40f3803b0dbe034c03688850b4638741c082eb0b0e09845eb806b1b6e03845a5949d060e0e2400b82bf0e2203a449186510d960b9c390930881d304941a481431672168c28a8317238e03a44fb80371126006c07c934d02220fb43288dc1247642047b981fd03ee43c47f6814700c6121482288231dd61d3424c847707be4222074c5a32cca4e243568c8c80db01b401d812701a60274086812103ce1b7c1c082eb0b0e0984975806b060e05d4236801706920cd43328651098e4fc2036c03b024e034c04e8121242e168407482eb0abe01b403540e98076485c069812709ba01aa069c03b024e022409080d3028a485a069c03b070a0b4c145825b248e048487083430dbe049c1d18653013a079c1a280d3095a11b400b86512036422482c812103ce1b7c04e8651090a00ec134860d20f24634847908101d20f7c16687d108c90276090809d007600ac07685870add03b6090801910521e54077810f0ad60bec16e803b0cd22d2c07640ef813a584c09040ed808215ac090801910521f6c3ca80d594de3b9c608409d81aa01040908019105215ac31a81f30f2a485c2d088310f7200ec17d86990d360b7434b86690c1a279c608809d151e2d8206ac0410ad60bd49db40b7859e096c14588f1188d00ee33486710076050456040698b1e011a021c7f7008d00ee01d80b70076010c499866f0242006441887b910521d843388a83141e26641d483ad0536003c57f811300d218d2055c5af053a0d9a036c46d01fd010e09082eb0076010c36d806d272a46747d3850f0256035471b8a6b296901b601d87ae8087003c338806d0242006441487950076232c055841b03e60bfc33789930226010a055c041151101b6338800f119a048400c882914262abc23d403b80762334090951f00da106c046c12707e637a2036c671011a003c0f98121003220a40f380ab00da041a055ca9500822a6a046c00f024207cc00c8829007619c453b8a0b025218d201dc121003220a43ed87950ad63b9c85f402b97ea007601d8019104e43141a482eb25da0e2400e915f0b4a14fa00ec03b0692007417592ed0712003c0e4801910621ee40d483a915ae00ac442810d0aba2d82015c01d039200ec1a482eb25da0e2400c88290f2a079c0d49613021e0bec17f869703e64b7c20d8b7b146201045578b60803b00ec36d8c1d007605dc00e802b17e6023417580ab01d603c4079943301de0e0413486db03ce050c1a494eb02f2311c076823701fa3b8c33d4179a1c2106a046c3d9007500ae01d83d902ee00ac10582d308360254a24402b8076143c01d801d006e1434af5401d8076003c046801d005604ccb094177801e06a401d808d003220a43ca87612c26043c0bb917102f2156457f8a5f05fe09e40c241798ec2292474f8aec82ef0064414867102ee265457f8aaf180105de5058559141d0236442803b80760724090808c807700ec03d830b02d7010433c403b82d600ec09081c5037e003c457812116662bfc6008a5f128e046471486390456259c2bf416b82420e8c00689a882b71c4406241519692098433282d70975052e27e9215237620f40b387e717ba260a09dc1af02260a0a09ccc09110a30b409c810d0276152c630413b910a0e0471783b10ade320209cc0411c5d04b628e8e34825329ec08c8a9e823f398422a810c823b103c02b8335186d045e0af83c712463dd2002c0051d110446002896c821300140eb40ff800a20d207ec005279903ee00283ae81df001489840ed800a2602073c00528dd038e002890881c3001497040df800a443a06ec00503dd035e002932a81ab00148f540cb800a43f2062c0050e01011600286b280830104203804481671b3c19040a994fe2ca2022c64f08b1010698b840700821a34022813500ca0e043e789cf0a12031405c4041a62e49d42e18041080e168cac280a90c7e02cc065868d0396273c9a940cb86c604b40e88fea8167003c05940c58252168cac28efb007a273c08440b38b460df4054840701661a3406e8053009a491c9a940b38b46101cac293170d1a072c14389cf298902a600285a3008249d409080a927760034599854d165102a693a856f0df2010409085a3080e561493a803d039617ea045cfd11f1615d47e74041880e168cac280410116) (ReplayFast.packedGroup 6 0x53a0eec9f900310766a0780ec83af528429041b1833a57020d1cdcd1e5e068c794407b866e01dc0d8807a83ab01c403b41d389d203bc0a7cf6f029e39320e5c03105e2449c0f183072b8107260e48db9032e3bda0e4c007034e36f20d5c1a71c9905ae33094b4820b04140b541a5834a17b20bcc1790bd106965f48188830f227493c417582ea05ec023410d87020c1c88980d782065702051c0a301ae022604f808901d9035e04f80d681cf39fc73c8e0081c7038c7fe90050346384a071c0e30356043470b40e39c1e0694800402781ce01bc8f980e300de009c7aa80e3004e01bc8b086f70a46039c3688041080625748768af10681038e0e484c501ce18e4013806f0da238844ae86eb281a13a41e586f70b96061c202922b0a06038a0e4c639004e01bc3688e210392027c61041c98392009c03786d10c72072c31c8027299201ba0e5d3b10c72009c03786d11c421c120e4c0272632072402180b50396074c0d18ffb0aea3e4a0e9cdef0aea38420e4c639004e01bc3688e2109d2503407381c92b8200c408183c2839738540d18ffe839318e4013806f0da23884a069581079655c40bb40e382e6038a073c639004e01bc3688e21081610342744027801a2574073801701d2124c24e802682ef056c034406f80de072c0574137813e2b3a037c09f00de05dca068137062e074c0df940f2ae218140e441d382ee074c09b838b26e5074e5be858116ed07266198581185906feaa58b9109e105de0378137062e18e40208a930772027c1d081c902ee540c0df41c9813e18e418b8a9307720e84a0781772ae2540c0e481d316e22da42a789b883a70e2c4eb41c98c0a0c0c4f44137acce04dc59d4177813e0d840b181d322ed04deb3381370b0201041cb4137acce2cfa059c0ab02b6148a037c06f039202cc0208e80816718e426f81cb114a043c04f870b102a167c0598b7725fe320a059c639114a043c04f817716fa2da42fa8ff113721d8c09b82df0f3e25c405981bd0c2e0daa0bbc639114a043c04f870b0b3e45040338c41191617d43388ac51fe2043c8a087930f3e431416f859f12ba25c40de85ed0b4a05dc7cc8f23140e0c3409b913d01660e949de41c98c7201bc0e494310397010407641c9808207161cb82e480df18e40578ff1015e18e4988806f1402064c619406f815e027c31c9311001e388436a870b0b0201ba0e1d3c100ce16b48a08af480df167c4ff8c2d19062c0c5bb806f167506fe4ff8c8316ee2cec1c58302837b178407980c7008506ee72881a7210106ce261889c81a7034c01585a7007d043621a810c835b10c408641ab886e04320d3c43b02190696226810c834710f4086419b885a04320cbc44b0219064e2a9810c83231074086418d8aae04320c4c5730b99061e2b985c8808f1654023418188e6011a0b8c171008d05fe2c6804682f711e402341798b6e011a0bbc5b9008d05ce0b9804682eb144402341658a26011a0adc59b008d051e184843e827707a409d411389860872017c02f0225051693b817a825b0f8c096414187764d0a09ec4490219000e02f8002827708940f5413987020dfa098c3810d1104a61d98a2e824b0e040b24121852a043206cc4590b65020ea2d840080370e0401e8083012a126401b801b02060362089c0350311041e3348018801b003464040ff801a0caa07ec00d140903e6006835481df00345ae40ed801a31b2074c00d26a5039e006899681af003454b40d5801a54ca069c00d295d026e006897c811b003461f407b801a29ca03bc00d18e501b60068c92807f0034621402b801a31da00ec00d183100660068c8e802f4ee4006c00d002e2adc01f8077001a52d400e806d0056048c2b5801910521d8400b8a69027602344ac4077801e04f400e803f00820434006809b00f607cc06986a9003a00fc036801910521e5417f810f272a168c0068077022652d44ac812707fe0d246f482071366099401e862b1e0e1be4935819281a700740f9803f00da00644148795079a0bfa03dc1f3003a00fc036801910521e5417f810f001e0034020939108ba212c36d856e807f19e4006c0d7003a166c06a80e70bfe00ac069807b003a1b7c064800d001e00fc18740e7808e00ac069841b002e01ec06a82610702007436f80c9001a082c4a48389255e58c42a692671861035e03d838100561b7c0ad407b81aa01ec069841b0416080c00e800f0b3e049c4dd90131e76448408192ea81ab034c717407b8702007403d8f0905d6043401580d30dbe106c064820b0406005c06a856f13ca15c479d816522d5035600e80d3021a167c2b1963081a70074020806d110a034c00e806d01aa080c70e8de881ab007406a85a301c1035600e806d00822214086801713ca00740369673110a37a459c856e81a7043400b89e481571414023402b80560074627802b002e0074055807b020a17ec00e806d0836082c101807b020a0b4c1be835b0ade50cc9c98a4111262a8462240ab8056007428a8017026204e2015c02b026252d2015c01d00da19e200ec01d002e47ea00ec0ab01a600ac098801d08fe15642c9402b801a005c59d802b002e4d82069c0d310b600ac2b740d3802e02ac00e847f184a156484d40ab802e3022039c0730ba6542a04ec4c1053a066402d401d803a15f203bc01714d1007633c86df1336)))) (q (q (ReplayFast.packedGroup 6 0x6840c4409f8096009457f85c515e9026e80a800c80970034a09800d00fa012c0078ad1008204da025c04b001e0104565866f158d012e006804d004a026c0078aff0e16012c2d28f612b86028c0d4810f015e070c04f40af801a01340ac90150de61aa4204404b96ea268c025800c8147003402685290e160d3a04fc00d00fa01343858f61037a17b204dd04b0b4a16a402180b302ce043c2de406b80d6026c04f8c1700fa2d8460090d5164d027e6048671153e0034385805d06ad026e006954d001a300403594130b8901ee007807a80d701ac6044099801e2bba035c00f001a01ac6008bf71efe0d2c0358c0101360264577409b801a1c2c3378671178a0174551409980fa00340358c0117ee2d848b689db29622c9a04ac34b001901ae60b800f17ee01f45b081b5012a2c9c9e085a50b520d5c82f806b1821025603e8b61036a2bbc1ab905f0ce2304454f8033012a1a5c3628c0f05c600341d487b50f2a0bec8ef93b6812b01f42da8b6080f701f49db807a812700cc9e040918d8a1b1c619408f8c9e0032046c9dd00450226ae089ea8107534c274407d813e003203dc00f03a21c140978f0e80ef153c57a405780ae55744fe40578b5a015a036c08f008d013e027819b072a395a027ce55034e4262026c00d0dee013c37586a921d2013410040578b52278a027c00d0c9e013a029c64b0019013e027859f0b460292027c04f0b46167c2748694809b0134027c00d0b3e0d8428f85a3001a027c0e885be809b04d429085251202047c00686f717a20134874864f09d101360268b41048a0362026c24301b1011685881a71cf500fe1c0800d0e16167c04f803f026a047c05590d105de00f201fc00f001a1c2c2cf809f27a60f1c059803d1dca48a475394a9031100f6006870b2afa56dc0d2403b8302008e05581768033072c05580ca802f54140d2400d81da008c00680e9011a026c3348019007a023c01d8181011e005c0a886590ea61ab41968068807b01b401e8077002e052c33a8150807b168401dc0df002d008e074809b001a19a400c8261002e0b5c16981512866008c45e853e806716942d4806a805705d40238165006d007e0d38ffc803b384c0038e0e802f005c02782eb25d600744e0801f0206014c015401f802e0074a1989c1047e005c00e943304c20e04027949d13820bac09380ff01e230a411992a2803b005c027801f003a0bac97580ff2c26107a015c2eb25d609841c0949d2896049c09f83e51cce05a401d401f85d64bac1308381293a049c0818125009a00dc09f803d1cce1b64022401d802e013c17592eb17ae09840938329003a040c086804d021205fc1f2401d802e013c17592eb04c20e04a4e812700ae007c0198173003a026405f8186803b005c093804f00ae00cc17592eb0216007c088817317ae059c1c482610702024c77f80b108da199426392fb00f6168c2d080d501a615e43f58841186a007401f8543005501ee06287110bde0d2420f405784c20e0402b803d11e2177a02bc2eb07020984a258bd70652011409f8091069203f40e68152809f01ec02b954b002e0984093838100fa36dc463804f11e2244c1888131057a19943a3849908aa04f203ec07b002e45e43fa80ec80f7015c00b801b04c22704a198141266e3aa411f830501fd015e00b82610ea62d24ab484cb00f6008e130956905e20bcc5a4875309960e041bb812700ae01f40b88023012a1742011c0990046227203ec2612ad20bcc5a4875309960e041bb81452b8243640c088c680af0984ab482f307020ddc044875280370984093838100ae1abc179866700fa0ddc041801b011302ec04895c102f6244a041c2610d5e198ca3c807b938250cc119807b21b101f613080570d5e198ca3c86672a9648fc00d89c1286608cc03dc35f1ddd006e00d808280af09841c0831125b23aa405e9337057a231ca198665003711c400d402f85be1b2474e4025a81e0414012850303b2168c3178065015e00344ae86690032244c4fc4025820a503c03d81df00fa022407e814f004a015c121802f0416028c27480ef2b6a39f409581550345028ea07814f00f6022402b824301fa077c1c093d307920d7202bd40f00fa041404480fd00ae01c407c405780f6028c02b940f00fa041427480ef0826423c29786508147503c082808901fa01f4281890103a500be03e81df029e04140128089070201ec0ec85a3005e4e247ae80fb188e448c08183748113077c064807b03be080c1698381272637a40ec407d83be503c044807c80f7053c051940f020a01ec0ea80fc80f7503c082807b01de133c2d181df2cea0e040068af3020e4bca0a7d40f01d20326a0780c9070201f47494107820e2f4a03dc07b281e0034082850303b2168c0d58af30c5e12442498669029e006426e812706e22f4c3338b890dae03720d5c8850356503c1b181d90b460784a07800d020a4e548ce81bb2242194433481dc83c31c4407080e8829f2bcc2d192f3281e0034082938917a6077c1c08107829e041a0d5c1d90a06240403d81d9093a503c92380e8829f4e3c12f8ddd05221264333407b80f604140ec85a3281e003433480192cea2f4c042814f1cfa069c859414f847a3742042c1ab20f901ee007940f110a03f40a780a303be0f5c923808500f5077ea0780e8829f503c07e888506c6) (q (ReplayFast.packedGroup 6 0x3f84302906d0ba6309a018c0690162003c0b9810d0d5200c46458b07167e0b7c044804d0a46019c8aa4089816200c40da8c330942303a018c173016206d4034800f011200c4053819113be30b457a8c410cde2f242d080672b46295a053c1b5011205cc0538bf7185a01248398671081e017455240a7894201aa018c031165902260da802d01122cb40c98163135902260268173021a1aa4291810f036a01a4007808903222bd497f8c40811300b47f2808902ae3922044c00f0112026e01d8a1e811301340b9810d0d52148c087802d00d245040338163140d01a60168069036a053c0c98163026101a608380b1024a001c042940d021201a4012814f2ae206445b7406980d20422041c18d182d01a60c6814a806b06345934007899e0324003402d8106022404181ed010607ac01681608063128407c402d801e00c4047802d013605cc08686ab0d52020c067811f21ce1794261806901ae00d204dc3352d0d00b60418089009a020c0f6809b2a9e020c0678031011e026c35581eb092200d401695c1011900d604181f5019e0344058837b037604e485d803503d2091a044c20103d900d613f80348107020c018808f001e029c99890e7038203dc0d3816101e212441e596870112008a07bc031011e0704873907f001e0584724839520e612441e5968720f6008c2ba95c11f6903c60cd81a71c8d029e018808f0d29020e04181b501d9020e076808302e6043435580a702e6067ca54819d0dfe0dd2053c0b10062023c0538083040208440ef8231026e23140788247023a047a053c083016200c4047800f009a03b40ef817303c20804a5481ef0312004407880b3007e08c47798246810700c404780b1001e03cc99880a702e6043435486ab0d4e020c29085230796031c5c480f583be01641ac871a810703cc02c8031011e4cc41008083038626c41c580f900f212844d2409fa0e20052041c00f025e4edc78e407da81a55c427884c300d100c60c381dd02f61be408886ab006201f4058837321764b0203ec1cd041500c60ee81870062073403e403180620444355817b0df20774058837306ea42ec0ce8035049203fc0c1403590a226d2018c18701d900b60b980cf2bd206c40bc40218942171a008c01104ca00840168031027e083405e8e668033059c07b4011802200d40168021013e52d2008c1cd010600440b28095035e089437c8019048d03760b9926a819700c40168021027e09943314083802202fcb3b811f01ea03740e6813b02ca02540d78201048e1bdc0e580cb224e05fc04140dd801e03740188021070204cc0aec15d0b2d03d601a802d0042027c05e820d296a02b6010802d006204fc1328e66802303d400882450d29001e0cb80071c9100462d980dd017e02ecb3b9259004a01342cc81c70926172c01180110df2077401a8021005a244c05d80312b8206ea008c20d006a16cc92c9677004a166424980bb017e037402681c70b96008c05e802d0d26009c07a8021122600c40d781cd0022570405680e7034e06520e3c4e503a9059e0cd83951c7d03de71e81a720b900760cb801c808b01140cb80071ce103ae2d385ad18e90376079820d0b32037437c817502ce274407881cd01d642ec32040eb806a00844a440dd81e600d405f8213004a08342cc800f01e203ac05d8031005a06bc06e828d01ee07840e3818906b202ca07bc0bd01da03ec07b810c81bb02ec012820d01e603c405f90bb03c6091c0b880fb01ba02ac0c481e101d9084e0798211acee047a107c15102ed08360a8805329d9007e00f8e1280fb01f4a7b41bf80fa06fa00dc07d0035082e03e822e80b301f48e5400d80b20032104c07d266d04ee03e813a840f01f4a81420580fa1cea09cc07d0271080e03e860284033b4c00641fd97de0032091c07d024507de03e8c7e83eb01f45c841f1964a00320f7c07d1c0d07b603e8bf283d701f477241e980fa437a063c07d018d079e452800c83cb01f438241e1a25200320efc07d1cd10776a18800c83b301f48f341d780fa261a0ead57d0019074e710800c83a34c4400641cd80fa552a0e1c07d135d06f6a61800c837701f498a41b59efe00320d7d3b5001906ae03e925083474e0c00641a1a25a00320c3c6f3001905ee874800c82ef1bac00641758dd200320b9c70b001905c6373800c82d31b9400641678dc600320b2c6d500190556369800c82a31b44006414f80fa2da20a5c07d16c1051603e8b56828301f45bb413d80fa0e8209bc07d039904c603e89b8824f01f45bf412580fa2df2088c6f100190436377800c821701f4542410980fa2dc2083c07d170504163c48c4081fb00340828f2f0c9e03f46e641058c72116c0d140ff80fa0e0a07ec1a71e5101ae0358a4c81f70d8400640f980d6288a077c06b130903b603e81d081d305546f340df80f22bba06cc06b142d035602680ab03ae02ca069d41300190326a0a800c810b0034a0a8084816352ec006409f92260974ab4408d819e02fc06884c50119024631c80270b3101c603889ed0b8a27f2038c19300e230aa025c0411cc500ee586802515ea01f4569800d0096027c3858211276a0094048817d160e2c0c0c885810bea00ec401934080770ba433a809f1cc6049c0088de9134606bc05885a50b5a00ea058d3c1001a553456640af80fa2b4a051c07d1dca) (ReplayFast.packedGroup 6 0x5cc37b84e927120194012940d2ae202c42068027092600dc79d80230206005200fc02500d201cc00580b102e616640df84e90b6601bc249849d06ba076c10285c513d1002e039801e800707cc0be8b431676002caaa4001800201a40248b3a8003003c0018001015d000e0018001001e01cc4d1802f004a037a017c001001e01cc4d1800303262bd2001c0010cee003c584800300e6023c4d1802f0012012c57740098012268a017c26903a22bfc0198b9c8007000433b8003001e2c24581802f00e6268a017c02f15fe00cc548402f805e026c0354033836e024c03b402f83a200262a48af48007000433b8675062e003c5848085001629ea000c67d0cfe1b1416f80010bea000c0198639014e017c1c5802f00c2002497a80c900b616943da881f09ea14cc29d806280bf00cc00183170cee19d4093810b010a002a019c087000619dc33a80a1010e19d433b80010006017c30a80c7107a0b7c3d080330cda053a019c1d1019600940a583f7028a049c08480332299032e2fa8317019607cc093800b0215032e46f9468818f000404386c505be17d440f87952282043c06385170295031e012814f09fa02ca043c05f00c2000c00085f505be19f433f86c50716002497a80c900b616943da881f09ea14cc03181550a75017e001800105be19f433f805f22562b94017405f8006000416f86770cea021c063814b0942053c0e881270142017a063c001010e160400185f505be19dc3628675004a053c0c88621100e1c8c050831c810f00042fa82df0cee1b14063831d0f42207c043814b09ee053c0e8812700bf04245af803300bd031e00186770cea02861c481271692042a043c04100bf19bc0a240038ce200060a0838b00020b7c33e867f0d8a028430c821500be4bd40639133102251a48a081f901964fec1d387b50ec203442998199020213e4ab7847d00061d6c3a684fb0a0205b48b7811b1102021c96840d1a7f614cca58951314a6009452440cb800202840639133296d031e362867f0cfa000430c805f25ea0e2c16f87b7107e0ea41d38f99031e0b0c13a82f90f261c742998101029a11f202fc38b00bd02861c582df2256017e3d087a30f2a1edca3a400b9b6e2d2496d826104121abc754400182820b7c33f86c50716031c02f800100160284a2c8be70f4607fc3db87732bc60e9a063c0c7185a05541c582df0cfa19fc362800922564bd430c80c90b4a016c3da881f09ea14ea02dc3a900b60e9a063c2df0cfa19fc36280c681934f0402d93fa818f01cc1c5895713fe002489e4063829e01cc4f494b114ad016e0c5805a80131c8c3d188430f6e1c241d48009074d00be2fa82df07161b14017831d16be063c3d287a3100a1edc31083a700c6016a05bc069011e4d4203dc07b178d001e0a38006816305d400340a782e2001a04fc169000d02561228006810b090c0034075800e01b4020840302b201d404793c701e60764063804280eb01b4201804100ea06cc0644075800e01b4020840302b2025404793c7010a1a9c0f580751711025603680410806023c9e3800702b2010404286ab01e6003c0038159018e03d2042c1d3040d01b602a800f00da001c0ac93c880db001c03a806d0b3205c4042800f0a3a01540ac804d012a011c0c08004812b001c0368159004a03b405181e080db001c04280250a3a056402680f30926009c0ec80c700da00540ba80c5070202240c9895881132a943388c2c810b001c007851d02b201346ef40839c82388c72c8e311b764a3c6f2401581ce069c00a407d847a001a03ac05300e901ee2d4831480eb001c07d8151003e05da039c0fb000d007e0b980ec803b007400f4069812a001a024c0070ce2025407d8a81135a07149558049166a006c033c55b164d01260b9805c806338141ca8fca805b009c22c4021829e080c0eb8a50802b42bc85a85751f8500361c081ba800f00340f88015000e145403d4015805a058a003c00d011e07c40fe8007010a00b4058801517ee010403790251fda424ca05816308310056006808f02221aac0bd86f901a607c40fe8007010a003c00a8c01004200c484984c5185d00c60a58c17164e2bbcb128c08804316ac60b4015801a023c08886a902f61bdc0f881fd000e02140208521204a009c03a400d800e02140078031035e080437b940d09d24e240249571001a019c00a81910042171483f8de918ea16b400880ab00f900560348067006208040d786f7000e02142749389001e0124006940d2ae22fdc6f48011044a13c400a84c7011a04149ff40698a2a063402480310402556a033c031040201240588c33004201240588c33006208040d786f7000e02142749389001e0034a0695711bd2004427884c7011a03ac06590950b8a127a024c0310402001c04281550a16439429f403582e617b2018c0b10062019c01a8c69031a303a01ac007010a00c40df802d00d200d4033808307163f8401084e9001e01246008aef18122fdc2e980730ce2068c83681f3153e1be487090e4809301a401a803100ce001c04281bf01060e2c01084e901620634630894d184e01240d18e390cd2419c37c8c6f066a59dc05b82310732027a041c08318e900d60188067006a2cd2033c007010a00c40df8069004a019c59685c51669019e0038085281a55c4033838b18ea17146204067805a))) (q (ReplayFast.packedGroup 5 0x447c2e5801d0042116c016835d00e6264a010c00309d6166200ec01100060104a068073004d00660ad800b01890046002804d0a4201d429140058006002c0de4003811e003c034800301860304040807f00e6013409e837b02be2302001c00f00e600440018019003a001408193c92b820154a06811e803b0f1c0524005803201cc00180ed000a008405a81e500390086005804d01c20094039800300d2021408f81bf009e00a4076800f029e00840188071071602a45644005809a0044039800f06b20014284812d017212a2002c003004a01cc00c800b009a03849e9800506ca01a4044802f0053064c2e28204800b029c0298003004a003c00880730032002c02680e10c5e001429080290ca612140768085012a00ac00e808b231a03b40198aa50efa06e447487310f064c9c2514033914e134c4f4402b800601cc0f24029804a073a00cc00f002201cc419835900a6013405380ab01aa18bc00293c9030200aa001c04b026a02ac28486ad00a6047c0088045021e0094039800f009a029c0058341007e0d640948039000606a402c81eb03be06c4051922900663cdc3498485127e117c4ac8025001e04d405584f5012a00640428029007600f401b8193143100de0fd8036807b064c506403b8326294a01bc03700761c0c53a403ba03e38940d6902280530a6c00795ef010a00ec014803705fe1e4c3cd91390eca15dc0c284c101b609dc5084029804a01a40298275007a00a4091403d832602a2014d4b127362aa455f80971575000e012800f026a02ac35884f500a601cc0348085009a002c5f48035034a005c01e85a50882033438d86930ca624fc22f89591bae00a4024803b0aee1fa4899939b0005012e008804500e60134005806d003e2fa4276805d12b200940c9808880931c7c0008a74808b00940078073009a002c05e80bb017e03740c480ab026a01b408b4011809a009405985290a46012405d80bf00223cec193804503120372022c0b3017e01342918507113a14a402880bb004a01a4042807d012a2264274804500ae073403d804b00b6122c0e4405789d20114039802500ad016e7828082809703f40a480e88093013429186ad0a52014c01280730016012401f81ef214a05740ef839902d5012603980ed02a6013400580e112b100de71381a7204d00ce036804e805f073c0758e5d034e427200fd58f0017007c00580b108b5007e005801f0806102c034800f00821be437b8173013e2a4c1dc813d29ba24344a4958126ee148c0819012803f002c05884588017007c0b98073001602c4013c1e501c5007e00f8073001602c40b9809f29da009c0f28120804f) (q (ReplayFast.packedGroup 4 0x53c0e88108800f45043c987950f3e1ed4003800b0a92156c63a81d11881002e00191410f2a1ed43c9879f182e001e97a838b122d001607780038016000c10780150022003400f8005026a01cc0128007000600fc2cf81a100162fa42498b8929690056006800500e6001c007859f1bbd001e0398003001a074c35581650b3e002c0088be9006a005400381ab13a6003c220837a802b0034008801f09ce000c0e981650342005400d81f6800f004400680730006074c35581650342079c2cf8035002a003c96d844106b2001c12580b7070d0056008800d003e000c00280732516139c2cf802503ce18bc0058be9006a003c220812b008e005c0b794b4801b01cc012800f00320014026862f0a46073c9e4804d001a006400280030a421664048802700290036001845b000a01342918019003a033c06b8003001605dc0b281f5019e1aac002804d0a4200341bd80ff13f602da00ec019003a00140268521016a002c00181770d4e1aac0b28041152613bc006870702d50076002804d0a46010400c81031526570200cc0050006056c00c8043004600740208459080623f422d8113077202b200ec0190046056c002801d00421484013c4932945008600283cb0a4d007600185988033000c00c808d0b32000c22d40198022000c01280190702) (ReplayFast.packedGroup 3 0x3c002808f001201e4001806900e6001c09889ad13fe281c9db80008013000c03540078006001c03980df1345001e047800580e60012000c38b22821e4c3ca90c50f3e1ed49a08f9925ea0e9c1d4800109820a740cc80e500264a12002c007001e268c00280090232281c098886513fe19c455787a10f6a20f403489ad071631f497a93411f3202741d34009931a001e0078003022a00240018007001e2bfc2ad80d88013001c0e881430006003c0048098800f0034005800700d21524596400d800e000c0348b268017001c005800300d2019a005c1d1000e01a459a40078006001c0a585490ab6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36559 : (runProg 6 (evenMask 217) (s36559,get4 s36559 0) p36559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h68 h75 h78 h84 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R Z7472 u99 99),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R Z4895 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1739,(R (R Z5771 u56 56) u120 120),Z1739,Z1739⟩,⟨(R u121 Z2551 121),(R Z6777 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4194,(R (R Z7752 u28 28) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5219 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1922,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1922,Z1922⟩,⟨(R Z2848 u56 56),(R Z6883 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4530 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨(R u57 Z2100 57),Z6286,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7043 u28 28) u75 75),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4730 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5650 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2323,Z6594,Z2323,Z2323⟩,⟨Z3506,(R (R Z7275 u75 75) u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7547 u99 99),(R u65 Z22 65)⟩,⟨Z943,(R Z4950 u78 78),Z943,Z943⟩,⟨Z1788,Z5794,Z1788,Z1788⟩,⟨Z2637,(R (R Z6799 u68 68) u99 99),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z303 7),Z4271,(R Z7781 u99 99),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,(R Z5982 u68 68),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6900,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4582,Z476,Z476⟩,⟨(R Z1365 u28 28),Z5462,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),Z6366,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,(R (R Z7130 u28 28) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R Z4793 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),Z5680,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z6702,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3574,Z7324,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7605 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),(R Z5008 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1831,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1831,Z1831⟩,⟨Z2680,(R Z6833 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R Z4346 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,(R (R Z5307 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z6058,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z6939 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z519,(R Z4646 u127 127),Z519,Z519⟩,⟨Z1424,(R Z5502 u127 127),Z1424,Z1424⟩,⟨(R (R Z2241 u75 75) u99 99),Z6438,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3388,(R Z7188 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z791,Z4840,Z791,Z791⟩,⟨Z1644,(R (R Z5714 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2440,(R Z6732 u68 68),Z2440,Z2440⟩,⟨Z3641,(R Z7380 u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4027 u114 114),(R Z7715 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1058 93),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1879,(R (R (R Z5840 u56 56) u114 114) u120 120),Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6856 u68 68) u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4466 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5364,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,Z6138,Z2067,Z2067⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6992 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),(R (R Z4690 u114 114) u127 127),(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨(R u84 Z1440 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2258 44),Z6514,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3452,(R Z7227 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),Z4868,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5742 u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R (R Z6756 u68 68) u75 75),Z2489,Z2489⟩,⟨Z3729,(R Z7444 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z7491 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R Z4926 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1751,(R (R (R Z5776 u56 56) u114 114) u120 120),Z1751,Z1751⟩,⟨(R u54 Z2573 54),(R (R Z6783 u28 28) u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z267,Z4212,(R Z7757 u28 28),Z267⟩,⟨Z1119,Z5249,Z1119,Z1119⟩,⟨(R u54 Z1927 54),(R (R Z5866 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2864,Z6887,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4542 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,(R (R Z5412 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u121 Z2119 121),(R Z6310 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7061 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4744 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨Z2334,Z6626,Z2334,Z2334⟩,⟨Z3545,(R Z7292 u75 75),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z4982 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨Z2652,(R Z6807 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),(R Z4291 u114 114),(R Z7801 u99 99),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5284 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u118 118),(R Z5998 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2956 121),(R Z6906 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4594,Z486,Z486⟩,⟨Z1374,(R Z5475 u114 114),Z1374,Z1374⟩,⟨(R Z2188 u108 108),Z6382,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3353,(R Z7153 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z758,(R Z4807 u114 114),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R (R Z6714 u68 68) u75 75),Z2404,Z2404⟩,⟨Z3606,(R Z7333 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u78 78),(R Z7636 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),(R (R Z5015 u78 78) u114 114),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1835 44),(R (R Z5820 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2700,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z328 71),Z4362,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),Z5318,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2018 71),(R Z6074 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6950,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4662 u56 56) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1428 84),Z5588,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2246 44),Z6462,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3415,(R Z7193 u75 75),Z3415,Z3415⟩⟩,⟨⟨Z803,Z4847,Z803,Z803⟩,⟨Z1651,(R (R Z5722 u56 56) u120 120),Z1651,Z1651⟩,⟨(R Z2451 u127 127),(R Z6740 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3647,Z7396,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R (R Z7734 u28 28) u99 99),(R Z162 u20 20)⟩,⟨Z1076,(R (R (R (R Z5044 u56 56) u78 78) u114 114) u120 120),Z1076,Z1076⟩,⟨Z1898,(R (R Z5844 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6861 u68 68),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4486,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2077 u120 120),Z6162,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R Z6998 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4699 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1481 93),(R (R Z5622 u56 56) u120 120),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u44 Z2262 44),(R Z6534 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3470,(R (R Z7248 u28 28) u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4873 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5749 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u108 108),(R (R Z6761 u68 68) u75 75),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3737,(R Z7448 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,Z7510,(R u1 Z14 1)⟩,⟨(R Z915 u114 114),(R Z4932 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1760,(R (R Z5783 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2613,(R Z6787 u68 68),Z2613,Z2613⟩⟩,⟨⟨Z285,(R Z4232 u114 114),(R Z7762 u28 28),Z285⟩,⟨(R Z1127 u118 118),Z5260,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1940 54),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6891 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z446,(R Z4551 u127 127),Z446,Z446⟩,⟨Z1338,(R Z5448 u114 114),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z6326,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7073,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4772,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),Z5670,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2344 u125 125),(R Z6646 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3551,(R Z7297 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7589 u28 28),(R u65 Z31 65)⟩,⟨Z969,(R (R Z4990 u78 78) u127 127),Z969,Z969⟩,⟨Z1822,(R (R Z5806 u114 114) u127 127),Z1822,Z1822⟩,⟨(R Z2662 u99 99),(R Z6812 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4303 u56 56) u120 120),(R Z7824 u99 99),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),Z5294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z6018 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6919,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,Z4614,Z490,Z490⟩,⟨Z1389,Z5486,Z1389,Z1389⟩,⟨(R u44 Z2198 44),Z6402,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3372,(R Z7175 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z771,Z4828,Z771,Z771⟩,⟨Z1634,(R Z5696 u114 114),Z1634,Z1634⟩,⟨Z2417,(R Z6719 u68 68),Z2417,Z2417⟩,⟨Z3613,Z7347,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R Z7668 u99 99),(R u65 Z68 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5022 u78 78),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1856,(R (R Z5827 u114 114) u127 127),Z1856,Z1856⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6846 u28 28) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4427,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R Z5346 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2041,Z6098,Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z4668,Z557,Z557⟩,⟨Z1432,Z5596,Z1432,Z1432⟩,⟨(R u44 Z2250 44),Z6482,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3427,(R Z7201 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4856 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1655,(R (R Z5729 u56 56) u120 120),Z1655,Z1655⟩,⟨(R u44 Z2459 44),(R Z6746 u68 68),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3663,Z7408,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4082 u78 78),(R Z7740 u28 28),(R Z166 u20 20)⟩,⟨Z1082,(R Z5052 u78 78),Z1082,Z1082⟩,⟨Z1903,Z5848,Z1903,Z1903⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6866 u68 68) u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4503 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5380,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2081 u120 120),(R (R Z6194 u28 28) u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),Z7007,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4712 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),(R (R Z5635 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2267 44),(R Z6550 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3489,(R (R Z7254 u28 28) u75 75),Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z4877 u114 114),Z859,Z859⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,⟨(R Z2506 u108 108),(R Z6766 u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3756,(R Z7454 u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z7528 u28 28),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R Z4943 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1764 u114 114),(R Z5788 u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2626,(R Z6792 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),(R Z4250 u127 127),(R Z7769 u99 99),(R Z295 u78 78)⟩,⟨(R u7 Z1135 7),(R Z5267 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R (R Z5962 u68 68) u75 75),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6895,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z459,(R Z4567 u114 114),Z459,Z459⟩,⟨Z1358,(R Z5453 u127 127),Z1358,Z1358⟩,⟨(R u44 Z2151 44),Z6350,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),Z4777,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1584,Z5676,Z1584,Z1584⟩,⟨(R u126 Z2377 126),Z6666,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3568,(R Z7313 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7594 u28 28),Z35⟩,⟨(R u84 Z1001 84),(R Z5003 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 Z1826 44),(R (R Z5811 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2666,(R (R Z6822 u68 68) u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z5301 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6042,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6926,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z509,(R Z4628 u114 114),Z509,Z509⟩,⟨(R Z1393 u75 75),(R Z5495 u114 114),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z6418,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨Z3382,(R (R Z7181 u75 75) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z779,(R (R Z4835 u56 56) u120 120),Z779,Z779⟩,⟨Z1639,(R (R Z5705 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2431,(R (R Z6724 u68 68) u99 99),Z2431,Z2431⟩,⟨Z3619,(R Z7359 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4010,(R Z7695 u28 28),(R Z87 u68 68)⟩,⟨(R u93 Z1051 93),(R (R Z5030 u78 78) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R Z5835 u56 56) u120 120),(R (R (R Z1868 u68 68) u99 99) u108 108),(R (R (R Z1868 u68 68) u99 99) u108 108)⟩,⟨Z2735,(R Z6850 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R Z4447 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z5353,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2056 u56 56),Z6118,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3059 121),Z6980,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z584,(R (R (R Z4682 u56 56) u114 114) u120 120),Z584,Z584⟩,⟨Z1436,Z5606,Z1436,Z1436⟩,⟨(R u44 Z2254 44),Z6498,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3443,(R (R Z7217 u28 28) u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4864,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6751 u68 68) u75 75),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3696,(R Z7427 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7746 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1095 54),Z5199,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1914,(R (R (R Z5854 u56 56) u114 114) u120 120),Z1914,Z1914⟩,⟨Z2839,(R Z6872 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z387,(R Z4511 u127 127),Z387,Z387⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5394 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6222 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z7019 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z654,(R (R Z4722 u56 56) u120 120),Z654,Z654⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5641 u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6570,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z7263 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z881,(R (R Z4886 u56 56) u120 120),Z881,Z881⟩,⟨Z1733,Z5759,Z1733,Z1733⟩,⟨(R u121 Z2544 121),(R Z6771 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3763,Z7466,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,Z7477,(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R (R Z4898 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1740,Z5772,Z1740,Z1740⟩,⟨(R Z2556 u114 114),(R Z6778 u68 68),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R (R Z7753 u28 28) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,Z5240,Z1110,Z1110⟩,⟨Z1923,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z1923,Z1923⟩,⟨(R Z2849 u56 56),(R Z6884 u75 75),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4531 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,(R (R (R Z5405 u56 56) u114 114) u120 120),Z1317,Z1317⟩,⟨(R u121 Z2112 121),Z6294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,(R (R Z7046 u75 75) u99 99),Z3231,Z3231⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4739 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2325,Z6598,Z2325,Z2325⟩,⟨Z3517,(R (R Z7276 u75 75) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7549 u99 99),(R u65 Z23 65)⟩,⟨(R u84 Z944 84),(R Z4956 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1789,(R Z5796 u114 114),Z1789,Z1789⟩,⟨Z2640,(R Z6800 u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),Z4274,Z7785,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5276 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u118 118),(R Z5986 u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2952 121),(R Z6902 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z480,(R Z4586 u127 127),Z480,Z480⟩,⟨(R Z1366 u28 28),(R Z5467 u114 114),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2185 u108 108),Z6370,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,(R Z7132 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4796 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5684 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6706,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7327,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R Z7613 u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z1011 84),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u44 Z1832 44),(R Z5816 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6834 u68 68),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4347 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R Z5310 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u71 Z2007 71),(R Z6062 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6941,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,(R Z4647 u127 127),Z546,Z546⟩,⟨(R u84 Z1425 84),(R (R Z5503 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2243 44),Z6442,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3390,(R Z7190 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z794,Z4842,Z794,Z794⟩,⟨Z1646,Z5715,Z1646,Z1646⟩,⟨(R Z2448 u127 127),(R Z6733 u68 68),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3642,(R Z7381 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R Z7716 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1064 93),(R Z5040 u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1893,(R Z5841 u114 114),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6857 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5365,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2069,(R Z6142 u99 99),Z2069,Z2069⟩,⟨Z3102,(R Z6993 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R (R Z4691 u114 114) u127 127),(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1443,Z5615,Z1443,Z1443⟩,⟨(R u44 Z2259 44),Z6522,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3454,(R Z7232 u75 75),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z843 65),Z4869,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,(R (R (R Z6757 u68 68) u75 75) u99 99),Z2490,Z2490⟩,⟨Z3732,(R Z7445 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3795,(R Z7494 u99 99),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R Z4927 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1753,(R Z5777 u114 114),Z1753,Z1753⟩,⟨Z2576,(R Z6784 u68 68),Z2576,Z2576⟩⟩,⟨⟨Z268,Z4214,(R Z7758 u28 28),Z268⟩,⟨(R Z1124 u118 118),(R (R Z5255 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1928,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1928,Z1928⟩,⟨(R (R Z2872 u120 120) u127 127),Z6888,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4543 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R (R Z5415 u56 56) u120 120),Z1331,Z1331⟩,⟨(R u121 Z2121 121),Z6314,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z7062,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4745 u78 78) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z5665,Z1560,Z1560⟩,⟨Z2336,(R Z6630 u99 99),Z2336,Z2336⟩,⟨Z3546,Z7293,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R (R Z4985 u78 78) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1819,(R Z5801 u127 127),Z1819,Z1819⟩,⟨Z2657,(R (R Z6808 u28 28) u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z4294,Z7809,(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5286 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u118 118),(R (R Z6002 u68 68) u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2957 121),(R (R Z6907 u28 28) u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4598 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1376,Z5477,Z1376,Z1376⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨Z3355,(R Z7155 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z761,Z4809,Z761,Z761⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5692 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2407,(R Z6715 u68 68),Z2407,Z2407⟩,⟨Z3609,Z7337,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,Z7641,(R u1 Z45 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z5017 u78 78),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u44 Z1836 44),Z5821,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2701 84),(R (R Z6842 u28 28) u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4366 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5321 u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z6078,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6953,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,(R (R Z4663 u56 56) u120 120),Z551,Z551⟩,⟨(R u84 Z1429 84),Z5589,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2247 44),(R Z6466 u99 99),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3422,(R (R Z7195 u75 75) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z804,(R Z4848 u127 127),Z804,Z804⟩,⟨Z1652,Z5723,Z1652,Z1652⟩,⟨(R Z2452 u127 127),(R (R Z6741 u68 68) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3649,Z7403,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,(R Z4046 u127 127),(R Z7735 u28 28),Z163⟩,⟨Z1077,(R (R Z5045 u78 78) u114 114),Z1077,Z1077⟩,⟨Z1899,Z5845,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6862 u68 68),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4494,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5375,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2078,(R Z6174 u75 75),Z2078,Z2078⟩,⟨(R Z3118 u108 108),(R Z6999 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z621,(R (R Z4700 u56 56) u120 120),Z621,Z621⟩,⟨(R u93 Z1484 93),(R (R Z5629 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2263 44),(R Z6538 u28 28),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3471,(R (R Z7249 u28 28) u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),Z4874,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u99 99),(R (R Z5750 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2502 u108 108),(R (R Z6762 u68 68) u75 75),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3739,(R Z7450 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,(R Z7515 u99 99),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z4934 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨(R Z1761 u114 114),(R Z5785 u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2619,(R Z6788 u68 68),Z2619,Z2619⟩⟩,⟨⟨Z289,(R (R Z4242 u56 56) u120 120),(R Z7766 u28 28),Z289⟩,⟨(R Z1128 u118 118),Z5261,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1951,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),Z6892,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z452,Z4554,Z452,Z452⟩,⟨Z1339,Z5450,Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6330,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7075 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z719 7),Z4773,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1580 93),(R Z5671 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2345 u125 125),(R Z6650 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3563,(R Z7300 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7590 u28 28) u99 99),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z4998 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1823 44),(R (R Z5808 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2663 u99 99),(R Z6813 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R Z7825 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z6022 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6920,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4618 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1390 u75 75),(R Z5488 u114 114),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2202,Z6406,Z2202,Z2202⟩,⟨Z3373,(R Z7176 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z772,Z4829,Z772,Z772⟩,⟨Z1635,(R (R Z5699 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2423,(R Z6720 u68 68),Z2423,Z2423⟩,⟨Z3614,(R Z7353 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R Z7691 u28 28),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R (R Z5023 u78 78) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5829 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2719,(R (R Z6847 u28 28) u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),Z4430,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R (R Z5349 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,(R Z6102 u75 75),Z2052,Z2052⟩,⟨(R u121 Z3047 121),(R Z6964 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4670 u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1433,(R Z5602 u114 114),Z1433,Z1433⟩,⟨(R u44 Z2251 44),Z6486,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3428,(R Z7203 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R Z808 u78 78),Z4859,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1656,(R Z5732 u114 114),Z1656,Z1656⟩,⟨(R u44 Z2461 44),(R (R Z6748 u68 68) u75 75),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3670,(R Z7413 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R Z4086 u78 78),(R (R Z7741 u28 28) u99 99),Z194⟩,⟨Z1088,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨Z1905,(R (R Z5850 u56 56) u120 120),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6867 u68 68) u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4504 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5384 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2082 u120 120),(R Z6198 u75 75),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3123 u108 108),(R Z7009 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u93 Z644 93),Z4714,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5636,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2295,(R Z6558 u28 28),Z2295,Z2295⟩,⟨Z3491,(R (R Z7255 u28 28) u75 75),Z3491,Z3491⟩⟩,⟨⟨Z864,(R (R Z4880 u56 56) u120 120),Z864,Z864⟩,⟨Z1724,(R Z5755 u114 114),Z1724,Z1724⟩,⟨Z2507,(R Z6767 u68 68),Z2507,Z2507⟩,⟨Z3757,(R Z7461 u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7529 u28 28),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z4946 u78 78) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,(R Z5790 u114 114),Z1771,Z1771⟩,⟨Z2632,(R Z6794 u68 68),Z2632,Z2632⟩⟩,⟨⟨Z296,Z4254,(R Z7777 u99 99),Z296⟩,⟨(R u7 Z1137 7),Z5268,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z5970 u68 68),Z1961,Z1961⟩,⟨(R u57 Z2947 57),Z6896,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R (R Z4577 u56 56) u120 120),Z462,Z462⟩,⟨(R Z1362 u28 28),(R Z5458 u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6354,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7112,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4778 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5677 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u126 Z2380 126),Z6678,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3569,Z7314,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7595 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R Z5004 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u44 Z1827 44),Z5812,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2668,(R Z6830 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z4326,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5302 u114 114) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z6046,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6927,Z3018,Z3018⟩⟩,⟨⟨Z514,(R (R Z4639 u56 56) u120 120),Z514,Z514⟩,⟨Z1421,(R (R (R Z5496 u56 56) u114 114) u120 120),Z1421,Z1421⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6422 u99 99),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3384,(R Z7182 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z780,Z4836,Z780,Z780⟩,⟨Z1640,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1640,Z1640⟩,⟨Z2432,(R Z6725 u68 68),Z2432,Z2432⟩,⟨Z3620,Z7367,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z4014,(R Z7698 u99 99),Z88⟩,⟨Z1053,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1053,Z1053⟩,⟨(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R (R Z1869 u68 68) u99 99) u108 108),(R (R (R Z1869 u68 68) u99 99) u108 108)⟩,⟨Z2758,(R Z6851 u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4458 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),Z5356,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2057,Z6126,Z2057,Z2057⟩,⟨(R u121 Z3060 121),(R Z6985 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R (R (R Z4683 u56 56) u114 114) u120 120),(R (R Z593 u68 68) u75 75),(R (R Z593 u68 68) u75 75)⟩,⟨(R u84 Z1437 84),Z5608,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2255 44),Z6502,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3445,(R (R Z7220 u75 75) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4865 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5737 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R (R Z6753 u68 68) u75 75),Z2482,Z2482⟩,⟨Z3708,Z7431,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4114 u78 78),(R (R Z7748 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,(R (R Z5205 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1919,(R (R (R Z5857 u56 56) u114 114) u120 120),Z1919,Z1919⟩,⟨Z2840,(R Z6875 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z389 1),Z4515,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5395,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),(R Z6226 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),(R Z7020 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,(R (R Z4723 u56 56) u120 120),Z657,Z657⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5642 u114 114) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6574 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7265 u75 75) u99 99),Z3501,Z3501⟩⟩,⟨⟨Z882,Z4887,Z882,Z882⟩,⟨Z1734,(R Z5760 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R (R Z6772 u68 68) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7468 u99 99),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z7481,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R (R Z4901 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,(R Z5773 u127 127),Z1743,Z1743⟩,⟨(R u54 Z2561 54),(R Z6779 u68 68),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z247,Z4202,(R Z7754 u28 28),Z247⟩,⟨Z1114,(R (R Z5244 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1924,(R (R Z5862 u114 114) u127 127),Z1924,Z1924⟩,⟨(R Z2850 u56 56),Z6885,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4532 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5406 u114 114),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z6298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7047 u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4741 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,(R Z6602 u99 99),Z2330,Z2330⟩,⟨Z3519,(R (R Z7277 u75 75) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7550 u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5797,Z1790,Z1790⟩,⟨Z2644,(R Z6803 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z305 7),Z4278,(R Z7798 u99 99),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5282 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),(R (R Z5990 u28 28) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2953 121),(R Z6903 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z481,(R Z4587 u127 127),Z481,Z481⟩,⟨Z1369,Z5469,Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z6374 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3351,(R Z7135 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),Z4804,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z5686 u127 127),Z1614,Z1614⟩,⟨Z2401,Z6710,Z2401,Z2401⟩,⟨Z3577,Z7329,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R Z7615 u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z1014 84),(R Z5010 u78 78),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u44 Z1833 44),(R Z5817 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6839 u28 28) u68 68),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),Z6066,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z6943,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,(R Z4651 u114 114),Z547,Z547⟩,⟨Z1426,(R (R Z5506 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u44 Z2244 44),Z6446,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3412,(R Z7191 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z801,Z4845,Z801,Z801⟩,⟨Z1649,(R Z5716 u127 127),Z1649,Z1649⟩,⟨Z2449,(R Z6734 u68 68),Z2449,Z2449⟩,⟨Z3644,(R Z7382 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4037 u56 56) u120 120),Z7721,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),(R (R Z5042 u78 78) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1894,(R (R Z5842 u114 114) u127 127),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6858 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5370 u56 56) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2071,Z6146,Z2071,Z2071⟩,⟨Z3104,(R Z6995 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R (R Z4692 u114 114) u127 127),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u93 Z1475 93),(R Z5619 u114 114),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u44 Z2260 44),Z6526,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3456,(R (R Z7241 u75 75) u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z4870 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R Z5747 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R (R Z6758 u68 68) u75 75),Z2495,Z2495⟩,⟨Z3733,(R (R Z7446 u28 28) u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R Z7505 u99 99),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R Z4928 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,(R (R Z5778 u114 114) u127 127),Z1756,Z1756⟩,⟨(R u54 Z2579 54),(R Z6785 u68 68),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z269,Z4223,(R Z7760 u28 28),Z269⟩,⟨(R Z1125 u118 118),Z5256,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1931,(R Z5868 u127 127),Z1931,Z1931⟩,⟨(R (R Z2873 u120 120) u127 127),Z6889,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u75 75),Z4546,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1336,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6318,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z7063,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u29 29),Z5668,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2339,(R Z6634 u99 99),Z2339,Z2339⟩,⟨Z3547,Z7294,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R Z7581 u99 99),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 Z1820 44),(R (R (R Z5804 u56 56) u114 114) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2660 u99 99),(R Z6810 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4301 u56 56) u120 120),Z7810,(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z6006 u68 68),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z6910 u75 75) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4602,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1385,(R (R Z5478 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u44 Z2194 44),Z6394,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3357,(R Z7156 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z768,(R (R Z4810 u56 56) u120 120),Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5693 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2413,(R Z6716 u68 68),Z2413,Z2413⟩,⟨Z3611,(R Z7343 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1837,(R (R (R Z5825 u56 56) u114 114) u120 120),Z1837,Z1837⟩,⟨(R u84 Z2702 84),(R (R Z6843 u28 28) u68 68),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4422,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5324 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6090,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6957,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4664 u56 56) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1430,Z5594,Z1430,Z1430⟩,⟨(R u44 Z2248 44),Z6470,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3424,(R Z7199 u75 75),Z3424,Z3424⟩⟩,⟨⟨(R Z805 u78 78),(R Z4853 u114 114),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1653,(R Z5724 u127 127),Z1653,Z1653⟩,⟨(R Z2453 u127 127),(R Z6743 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3651,(R Z7404 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4047 u127 127),(R Z7738 u28 28),(R Z164 u20 20)⟩,⟨Z1079,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1079,Z1079⟩,⟨Z1900,(R Z5846 u127 127),Z1900,Z1900⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z6863 u68 68) u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4501 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5376 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),(R Z6182 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3119,(R Z7000 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4710 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1485 93),Z5630,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2264 44),(R (R Z6542 u28 28) u99 99),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3472,(R (R (R Z7250 u28 28) u75 75) u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R Z4875 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1712,Z1712⟩,⟨(R Z2503 u108 108),(R (R Z6763 u68 68) u75 75),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3741,(R Z7451 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7520,(R u1 Z16 1)⟩,⟨Z932,(R Z4935 u78 78),Z932,Z932⟩,⟨(R Z1762 u114 114),(R (R Z5786 u56 56) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2620,(R Z6790 u68 68),Z2620,Z2620⟩⟩,⟨⟨Z292,(R (R Z4243 u56 56) u120 120),(R Z7767 u28 28),Z292⟩,⟨Z1129,(R (R Z5265 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1954,(R Z5954 u68 68),Z1954,Z1954⟩,⟨(R Z2877 u127 127),Z6893,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z453,Z4562,Z453,Z453⟩,⟨Z1340,(R (R Z5451 u56 56) u120 120),Z1340,Z1340⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z3318,Z7077,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),Z4774,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1581 93),Z5672,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2346 u125 125),Z6654,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3564,Z7301,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7591 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1824,Z5809,Z1824,Z1824⟩,⟨(R Z2664 u99 99),(R Z6815 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4310 u127 127),(R Z7830 u99 99),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z6026 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6922 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4619 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1391 u75 75),(R (R Z5491 u56 56) u120 120),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2207,(R Z6410 u28 28),Z2207,Z2207⟩,⟨Z3375,(R (R Z7178 u28 28) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z774,Z4831,Z774,Z774⟩,⟨Z1637,(R (R Z5702 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2428,(R (R Z6721 u28 28) u68 68),Z2428,Z2428⟩,⟨Z3615,(R (R Z7355 u28 28) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R Z7692 u28 28),(R u65 Z70 65)⟩,⟨Z1046,(R Z5025 u78 78),Z1046,Z1046⟩,⟨(R (R (R Z1866 u68 68) u99 99) u108 108),(R Z5831 u127 127),(R (R (R Z1866 u68 68) u99 99) u108 108),(R (R (R Z1866 u68 68) u99 99) u108 108)⟩,⟨(R u54 Z2723 54),(R Z6848 u68 68),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z334,Z4434,Z334,Z334⟩,⟨(R u84 Z1220 84),Z5350,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2053 u56 56),Z6110,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6972 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4674 u114 114),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1434 84),Z5604,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2252 44),Z6490,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3430,(R Z7204 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z809,Z4861,Z809,Z809⟩,⟨Z1657,Z5734,Z1657,Z1657⟩,⟨Z2463,(R (R Z6749 u68 68) u75 75),Z2463,Z2463⟩,⟨Z3689,(R Z7416 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4099 u78 78) u114 114),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1089 54),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1909,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1909,Z1909⟩,⟨Z2825,(R (R Z6868 u68 68) u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),Z4506,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R (R Z5387 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2083,(R (R Z6206 u75 75) u99 99),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7016 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4720 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5639 u114 114),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2310,(R Z6562 u28 28),Z2310,Z2310⟩,⟨Z3495,(R (R Z7258 u75 75) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z869,(R Z4882 u127 127),Z869,Z869⟩,⟨Z1726,Z5757,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z6768 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,Z7463,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7532 u99 99),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z4947 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z5791,Z1773,Z1773⟩,⟨Z2634,(R Z6795 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R Z297 u78 78),Z4266,(R Z7779 u99 99),(R Z297 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5271 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R Z5974 u68 68),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6898,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z469,(R (R Z4578 u56 56) u120 120),Z469,Z469⟩,⟨(R Z1363 u28 28),Z5460,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨Z3323,(R Z7128 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4781 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1590 93),Z5678,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2382 126),Z6682,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3570,Z7320,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),(R Z5005 u78 78),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1828,(R Z5813 u127 127),Z1828,Z1828⟩,⟨Z2669,(R Z6831 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),Z4330,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z6050,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6931,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z515,(R (R Z4640 u56 56) u120 120),Z515,Z515⟩,⟨(R u84 Z1422 84),(R Z5497 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),Z6426,(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3385,(R Z7185 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z783,Z4838,Z783,Z783⟩,⟨Z1641,(R Z5707 u127 127),Z1641,Z1641⟩,⟨Z2434,(R Z6726 u68 68),Z2434,Z2434⟩,⟨Z3633,(R Z7370 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R Z7705 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5034 u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5837 u127 127),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2761,(R Z6853 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4459 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5360 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2058,(R Z6130 u28 28),Z2058,Z2058⟩,⟨(R Z3069 u127 127),Z6987,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z4684 u56 56) u114 114) u120 120),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨(R u84 Z1438 84),(R Z5611 u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2256 44),(R Z6506 u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3449,(R Z7224 u75 75),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R (R Z5740 u56 56) u114 114) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2484,Z2484⟩,⟨Z3713,(R Z7437 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4190,(R (R Z7749 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5206,Z1105,Z1105⟩,⟨Z1920,(R Z5858 u114 114),Z1920,Z1920⟩,⟨Z2842,(R Z6876 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),Z4518,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5397 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2095 57),Z6258,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7038 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z663,(R (R Z4724 u56 56) u120 120),Z663,Z663⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5644 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6578,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7272 u75 75) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z884,(R Z4888 u127 127),Z884,Z884⟩,⟨Z1735,(R (R Z5765 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2548 121),(R Z6773 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,(R Z7469 u99 99),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3792,Z7488,(R u1 Z6 1)⟩,⟨Z895,(R (R (R Z4902 u56 56) u120 120) u127 127),Z895,Z895⟩,⟨Z1749,(R Z5775 u114 114),Z1749,Z1749⟩,⟨(R u54 Z2567 54),(R Z6782 u68 68),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z261,Z4211,(R Z7756 u28 28),Z261⟩,⟨Z1116,Z5248,Z1116,Z1116⟩,⟨Z1925,(R (R Z5863 u56 56) u120 120),Z1925,Z1925⟩,⟨Z2863,Z6886,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z422 65),Z4534,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z5409 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u121 Z2117 121),Z6306,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7051 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R Z4742 u78 78),Z705,Z705⟩,⟨(R u126 Z1544 126),Z5661,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2332,Z6622,Z2332,Z2332⟩,⟨Z3521,(R Z7284 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7551 u99 99),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),(R Z4980 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R (R Z5799 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2646,(R Z6805 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),(R Z4290 u114 114),(R Z7800 u99 99),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u118 118),(R Z5994 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2955 121),(R Z6905 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,Z4590,Z482,Z482⟩,⟨Z1372,(R (R Z5470 u56 56) u120 120),Z1372,Z1372⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,⟨Z3352,(R Z7145 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4806,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5690 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,(R Z6713 u68 68),Z2402,Z2402⟩,⟨Z3579,Z7332,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R Z7616 u99 99),(R u1 Z42 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5013 u78 78),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1834,Z5818,Z1834,Z1834⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z6840 u28 28) u68 68),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4358 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5316,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),Z6070,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z6947,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,(R Z4652 u114 114),Z548,Z548⟩,⟨Z1427,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1427,Z1427⟩,⟨(R u44 Z2245 44),(R Z6454 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3413,(R (R Z7192 u28 28) u75 75),Z3413,Z3413⟩⟩,⟨⟨Z802,(R (R Z4846 u56 56) u120 120),Z802,Z802⟩,⟨Z1650,Z5718,Z1650,Z1650⟩,⟨(R Z2450 u127 127),(R (R Z6738 u28 28) u68 68),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3645,Z7391,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4038 u56 56) u120 120),(R Z7733 u28 28),Z156⟩,⟨Z1072,(R (R Z5043 u78 78) u114 114),Z1072,Z1072⟩,⟨Z1897,Z5843,Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6860 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4478,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2074,Z6150,Z2074,Z2074⟩,⟨Z3106,(R Z6996 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z599,(R (R Z4698 u56 56) u120 120),Z599,Z599⟩,⟨(R u93 Z1476 93),Z5621,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u44 Z2261 44),Z6530,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3458,(R Z7245 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),Z4872,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2500,(R (R Z6759 u68 68) u75 75),Z2500,Z2500⟩,⟨Z3735,(R Z7447 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,Z7506,(R u1 Z13 1)⟩,⟨Z907,(R Z4930 u78 78),Z907,Z907⟩,⟨(R Z1759 u114 114),(R (R Z5780 u56 56) u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2584 u58 58),(R (R Z6786 u68 68) u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z270,(R Z4231 u114 114),(R Z7761 u28 28),Z270⟩,⟨(R Z1126 u118 118),Z5258,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1937,(R (R Z5869 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2874 u120 120),Z6890,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z440,(R Z4550 u127 127),Z440,Z440⟩,⟨Z1337,(R (R Z5440 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u121 Z2125 121),(R Z6322 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),(R Z7072 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4749 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u29 29),(R (R Z5669 u56 56) u120 120),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2342 u125 125),(R Z6642 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R Z7588 u28 28),(R u65 Z30 65)⟩,⟨Z958,(R Z4989 u78 78),Z958,Z958⟩,⟨Z1821,(R Z5805 u114 114),Z1821,Z1821⟩,⟨Z2661,(R (R Z6811 u68 68) u99 99),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4302 u56 56) u120 120),(R Z7821 u99 99),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5292 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z6010 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6918,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4610 u56 56) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1388 u75 75),(R (R Z5485 u56 56) u120 120),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u44 Z2196 44),Z6398,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3359,Z7165,Z3359,Z3359⟩⟩,⟨⟨Z770,Z4826,Z770,Z770⟩,⟨Z1633,(R (R (R Z5695 u56 56) u114 114) u120 120),Z1633,Z1633⟩,⟨Z2415,(R Z6717 u68 68),Z2415,Z2415⟩,⟨Z3612,(R Z7346 u99 99),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R Z7660 u99 99),(R u65 Z67 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z5019 u78 78),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u44 Z1838 44),(R Z5826 u114 114),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2712 84),(R (R Z6845 u28 28) u68 68),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4426,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5341,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,Z6094,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6958,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4666,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u84 Z1431 84),(R (R Z5595 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2249 44),Z6474,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3425,(R Z7200 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R Z806 u78 78),Z4855,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1654,(R Z5726 u114 114),Z1654,Z1654⟩,⟨Z2454,(R Z6745 u68 68),Z2454,Z2454⟩,⟨Z3661,Z7405,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4058 u78 78),(R Z7739 u28 28),(R Z165 u20 20)⟩,⟨(R u54 Z1080 54),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1902,(R (R Z5847 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6864 u68 68) u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4502 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R (R Z5379 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2080 u120 120),(R Z6190 u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3120 u108 108),(R Z7002 u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4711 u56 56) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1487 93),(R Z5632 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2266 44),(R Z6546 u28 28),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3475,(R (R Z7252 u28 28) u75 75),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z856 65),Z4876,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,(R Z5752 u127 127),Z1714,Z1714⟩,⟨(R Z2505 u108 108),(R Z6764 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3750,(R Z7452 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7526 u28 28),(R u1 Z17 1)⟩,⟨Z935,(R Z4942 u78 78),Z935,Z935⟩,⟨(R Z1763 u114 114),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2623,(R Z6791 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R Z294 u78 78),Z4246,(R Z7768 u28 28),(R Z294 u78 78)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,(R Z5958 u68 68),Z1955,Z1955⟩,⟨(R u57 Z2941 57),(R Z6894 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R Z4566 u114 114),Z456,Z456⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨(R u44 Z2140 44),Z6342,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3319,Z7080,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4775,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1582 93),Z5673,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2347 u125 125),Z6662,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3566,Z7302,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7592 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),(R Z5000 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1825,(R Z5810 u127 127),Z1825,Z1825⟩,⟨(R Z2665 u99 99),(R Z6818 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u127 127),(R Z7832 u99 99),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,(R Z4627 u114 114),Z503,Z503⟩,⟨(R Z1392 u75 75),Z5492,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6414,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3380,(R Z7179 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4832 u114 114),Z777,Z777⟩,⟨Z1638,(R Z5704 u127 127),Z1638,Z1638⟩,⟨Z2429,(R Z6723 u68 68),Z2429,Z2429⟩,⟨Z3616,(R Z7356 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4007,(R Z7694 u28 28),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z5832 u56 56) u120 120),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2731,(R (R Z6849 u68 68) u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z335 7),(R Z4446 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5351 u127 127),Z1222,Z1222⟩,⟨(R Z2055 u56 56),Z6114,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3058 121),(R Z6975 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u44 Z564 44),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1435 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2253 44),(R Z6494 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3441,(R (R Z7208 u75 75) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z810 u78 78),(R Z4862 u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1658,(R (R Z5735 u56 56) u120 120),Z1658,Z1658⟩,⟨(R u44 Z2472 44),(R (R Z6750 u68 68) u75 75),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3691,Z7421,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1092 54),Z5198,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1911,(R Z5852 u127 127),Z1911,Z1911⟩,⟨Z2836,(R Z6869 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R Z386 u68 68),(R Z4510 u127 127),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1296,(R Z5391 u114 114),Z1296,Z1296⟩,⟨(R u57 Z2086 57),(R Z6214 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z7017 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z653,(R (R Z4721 u56 56) u120 120),Z653,Z653⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5640 u56 56) u114 114) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6566 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,(R Z7262 u75 75),Z3498,Z3498⟩⟩,⟨⟨Z873,(R Z4883 u114 114),Z873,Z873⟩,⟨Z1729,(R (R Z5758 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7465,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z7543,(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R (R Z5793 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2635,(R Z6798 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R Z298 u78 78),Z4270,(R Z7780 u99 99),(R Z298 u78 78)⟩,⟨(R u7 Z1141 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,(R Z5978 u68 68),Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z6899,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z470,(R (R Z4579 u56 56) u120 120),Z470,Z470⟩,⟨(R Z1364 u28 28),(R (R Z5461 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R Z6362 u28 28),Z2180,Z2180⟩,⟨Z3326,(R Z7129 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),Z4782,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1591 93),(R Z5679 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2386 126),Z6686,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,Z7602,(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),(R (R Z5006 u78 78) u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z1829 44),(R (R Z5814 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2674,(R (R Z6832 u68 68) u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z322 71),Z4334,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5306 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6054,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z518,Z4642,Z518,Z518⟩,⟨Z1423,(R (R Z5500 u56 56) u120 120),Z1423,Z1423⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),Z6430,(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3386,(R Z7187 u75 75),Z3386,Z3386⟩⟩,⟨⟨Z790,Z4839,Z790,Z790⟩,⟨Z1642,(R Z5711 u114 114),Z1642,Z1642⟩,⟨Z2438,(R (R Z6731 u68 68) u75 75),Z2438,Z2438⟩,⟨Z3635,(R Z7378 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4026 u114 114),(R Z7713 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,(R (R Z5036 u78 78) u114 114),Z1056,Z1056⟩,⟨Z1871,(R Z5839 u114 114),Z1871,Z1871⟩,⟨Z2764,(R Z6854 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),Z4462,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),Z5361,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,Z6134,Z2061,Z2061⟩,⟨Z3071,Z6990,Z3071,Z3071⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R Z4686 u114 114),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1439,Z5613,Z1439,Z1439⟩,⟨(R u44 Z2257 44),Z6510,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3451,(R Z7225 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z825 1),(R Z4867 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5741 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2488,(R (R Z6755 u68 68) u75 75),Z2488,Z2488⟩,⟨Z3725,Z7441,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4191,(R (R Z7751 u28 28) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1107,Z5213,Z1107,Z1107⟩,⟨Z1921,(R (R Z5859 u114 114) u127 127),Z1921,Z1921⟩,⟨Z2843,(R Z6881 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5400 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6282,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),(R Z7039 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4726 u56 56) u120 120) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5647 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2321 u61 61),Z6590,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,(R (R Z7273 u75 75) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4891 u56 56) u114 114) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1736,(R Z5768 u114 114),Z1736,Z1736⟩,⟨(R u121 Z2550 121),(R Z6774 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,(R Z7471 u99 99),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36559 ok36559)
