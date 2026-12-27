import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34559 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 756690506016423964) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366530) (lf 864793389882146874) (lf 116561924366530) (lf 116561924366530)) (node (lf 16040960227) (lf 693635710636474388) (lf 16040960227) (lf 16040960227))) (node (node (lf 1269899) (lf 85768618082315) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 8264916056523206393896) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 123152013983834) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 136348770959462) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8855274919476792344620) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 7674566185375712411656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522845) (lf 1044926384021225508) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 131953610063926) (lf 88521223348365) (lf 88521223348365)) (node (lf 11511308769138041061416) (lf 963869283149594676) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3473749) (lf 1044957171152568368) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 7527082315773431414812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399685) (lf 954868680964603968) (lf 5436399685) (lf 5436399685)) (node (lf 15906480301) (lf 8191093040436098662420) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 918828891312324652) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8264961092519480180776) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 720652914045222924) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 720660606935629850) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 94569274638376) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 963864884968865836) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 8191102041038283653128) (lf 122610110881943) (lf 122610110881943)) (node (lf 3309867) (lf 7969930278730879074340) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 123158187999296) (lf 6375596059) (lf 6375596059)) (node (lf 4094124077) (lf 7896044233139708969014) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926440472734) (lf 7231817308207136849932) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440993) (lf 127557845057598) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 8855256896282189807644) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 8855392030659290234956) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192074449) (lf 1044943975133790228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433735) (lf 1116991672695062580) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 963862685274521640) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7231754255613330292744) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210014640521278) (lf 1044957169676173338) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118209782210711) (lf 102266124582956) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661720085) (lf 8264961099116549947444) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 972852292208803848) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309881) (lf 1071947978161766438) (lf 3309881) (lf 3309881))) (node (node (lf 10625756950164884652048) (lf 14227898452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 918834386253217846) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 7231871351402665394188) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408241) (lf 7969930297422576746566) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1368199) (lf 835595) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 9150449837458353291292) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 1008922871475208276) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 1044925283570057238) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 810742497772208172) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308436063486623812) (lf 6493929528659879837704) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687))) (node (node (lf 837756402512576650) (lf 117659824472116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 135252212596902) (lf 8265006135112823734324) (lf 135252212596902) (lf 135252212596902)) (node (lf 136354006221012) (lf 7969930263337716285448) (lf 136354006221012) (lf 136354006221012)) (node (lf 3424585) (lf 1071950177185021994) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 15033221216) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1080963973643976758) (lf 13624713411) (lf 13624713411)) (node (lf 1603345245797105732) (lf 7674737324360576057356) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 11274616839) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 6862963500321660567580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 8265060181606887161914) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878251) (lf 7969687075554907602964) (lf 16040878251) (lf 16040878251))) (node (node (lf 42334217805837) (lf 810740301231980584) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7084360464600666636328) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 136347495727194) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 7969885235038023893014) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 132503030800529) (lf 8265006130714777223212) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232775720983) (lf 738665109840494600) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089))) (node (node (lf 720662262378037388) (lf 116560715481146) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 1080962874132348980) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 8191020978444014092300) (lf 6510338127) (lf 6510338127)) (node (lf 3408215) (lf 999906875724562494) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 810733701544968220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436399625) (lf 105559827890240) (lf 5436399625) (lf 5436399625)) (node (lf 7584211023) (lf 7231916391796985692180) (lf 7584211023) (lf 7584211023))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 837761896513224744) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965261) (lf 134705744871444) (lf 7583965261) (lf 7583965261)) (node (lf 1693419988264583256) (lf 7969714100451206758426) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 810733704834072708) (lf 105564391079976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550856883) (lf 1116987273641672748) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 8781415865796572561416) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178801) (lf 792724798043455526) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (node (lf 4362575901) (lf 9150422830154240180278) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018337) (lf 7969687071156861091852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375461) (lf 7969885260326791331908) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 1106010) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 7822257242551085383708) (lf 2751782921) (lf 2751782921)) (node (lf 927853687049044106) (lf 1117004865827717196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507057856689) (lf 1044953870738587668) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695919) (lf 100064618659894) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8855446054063609479208) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 1044926383752790048) (lf 3416479) (lf 3416479))) (node (node (lf 963870386419851398) (lf 117659287601196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 134152566751380) (lf 7084387492795500675124) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 7453367386077380771848) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162431) (lf 1044942876830105638) (lf 3162431) (lf 3162431))) (node (node (lf 123708011454623) (lf 14362034262) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575905) (lf 7896161326730020814902) (lf 4362575905) (lf 4362575905)) (node (lf 123709890896033) (lf 7969759128750899150860) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506545) (lf 1044953874094030918) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 16643981319) (lf 92918464454789) (lf 92918464454789)) (node (lf 792726454291169416) (lf 8265105201110486532124) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 1080980466318475348) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7969741119849947774998) (lf 2007219) (lf 2007219))) (node (node (lf 10805715081) (lf 117657073041494) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 7084369473998944649260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544308436063486509076) (lf 7674521149379438624776) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227925) (lf 1044943975939096608) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 12080431156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 9150449850652492824628) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275530) (lf 1044953869933281288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244363) (lf 891809487940730928) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 16107044964) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 8855446061760190873654) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8191291194421656813580) (lf 61029808136231) (lf 61029808136231)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 11543085063) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 774704903854850076) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 9150593969139103825978) (lf 6912925767) (lf 6912925767)) (node (lf 130857723052202) (lf 7231844334202947633172) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 95118293049477) (lf 963862688294420520) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350181) (lf 810740297943646248) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989007) (lf 9150666047623862812768) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 8191291199919214952470) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 9150449846254446313516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 7969732104954111623176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211559) (lf 999889283538468900) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489035404) (lf 12483067962) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11584825526706189451290) (lf 9150593965840568942644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 7231799293808627335180) (lf 6376087631) (lf 6376087631)) (node (lf 3359067) (lf 972886377069330494) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 12886007872) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 6863008536317934354460) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973254153) (lf 8855446067257749012544) (lf 5973254153) (lf 5973254153)) (node (lf 16175194319) (lf 7453367392674450538516) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 864783494277496872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965201) (lf 134705745002532) (lf 7583965201) (lf 7583965201)) (node (lf 1121531563521933528) (lf 972862187813453850) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7822230220957683957892) (lf 11275026472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1116987273641754668) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 7674638242969750470664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309873) (lf 7969786164642314584102) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 123158993305676) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 864791190053584950) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315872) (lf 7231844329804901122060) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506533) (lf 7969903274725300846660) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (node (lf 3288670217) (lf 9150422815860589019164) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 1117004865827799116) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587504) (lf 693636810148102166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214731789) (lf 1116998268757737483) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 6862999537914772619308) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 7231790284410349322248) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 8191147090228696973344) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 11543560236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309031) (lf 8264979113515059462196) (lf 4228309031) (lf 4228309031)) (node (lf 8120901717) (lf 1044942874816839688) (lf 8120901717) (lf 8120901717)) (node (lf 3408193) (lf 8191291208715307974694) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454609) (lf 131955757547606) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581232) (lf 8855392018564662329398) (lf 1581232) (lf 1581232)) (node (lf 1013431976714698912) (lf 936825693676224524) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473779) (lf 8191327260602071187536) (lf 3473779) (lf 3473779)))) (node (node (node (lf 92368171745412) (lf 774704900767711239) (lf 92368171745412) (lf 92368171745412)) (node (lf 1044931881915941000) (lf 1080949679992815644) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 1080981565830021206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 882787994900611094) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 136348770959450) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 819749697026965548) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330785989) (lf 6272586614173472079880) (lf 121510330785989) (lf 121510330785989)) (node (lf 3277079) (lf 1044953871543894048) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799962132) (lf 105565330604086) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362526761) (lf 7896161325630509187124) (lf 4362526761) (lf 4362526761)) (node (lf 12765570287405265141786) (lf 5682263784414951669772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391821) (lf 7305793455477668479024) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1116992771199893558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012120989734) (lf 1044957168736649228) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12080701492) (lf 1335429) (lf 1335429)) (node (lf 810742502202319010) (lf 8855211860285916020764) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113263053914246) (lf 9150503900445091135552) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941709) (lf 6272631656766815633428) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 810742500255236140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316684945203691532) (lf 6863008542915004121128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040714443) (lf 127552476585992) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1044953870872805398) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 10469802012) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 954857685714108460) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 7231871349203642138632) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326247) (lf 8191237164420267802660) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 112163071557696) (lf 4228128799) (lf 4228128799)) (node (lf 12550750362) (lf 9150666023434607001652) (lf 12550750362) (lf 12550750362)) (node (lf 123160269340878) (lf 6051225687487578062860) (lf 123160269340878) (lf 123160269340878)) (node (lf 3539291) (lf 972891874627551294) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 13690830859) (lf 4630585349) (lf 4630585349)) (node (lf 819750800968704134) (lf 7896026204447548293148) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1477229061658411016) (lf 1080969471202213952) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 62129856716849) (lf 1044942875622146068) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 864790088797028363) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 918826689671823400) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 5534653800828964536328) (lf 123709085556881) (lf 123709085556881)) (node (lf 16376496348) (lf 1044943975536443418) (lf 16376496348) (lf 16376496348))) (node (node (lf 10256777031044682629126) (lf 131952670539816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187605) (lf 7527091336166825705524) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 8781442887394336833544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522869) (lf 891803990382592038) (lf 3522869) (lf 3522869))) (node (node (lf 53328528793629) (lf 136353133035596) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341815) (lf 8855301946572114755638) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212121) (lf 7231862344203410636812) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424615) (lf 8191327254005001420868) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 1106020) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495237412451287052) (lf 963886875201421396) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 1044923084546768918) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 112159514902604) (lf 5435957257) (lf 5435957257)) (node (lf 1071953480082866342) (lf 7896017206044386557996) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 5682272789415183171592) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 999887084515213344) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 9150422829054728552500) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 8191246156226359771144) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260743) (lf 1044957170481479718) (lf 3260743) (lf 3260743))) (node (node (lf 8265006124671624773776) (lf 835674) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 963870382661222454) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (node (lf 3375481) (lf 1044957173836922968) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 954848888546885643) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 6641602578033813061672) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 8855446079352376918102) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 127553415659542) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 131948912345099) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 7822257251347178405932) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330671253) (lf 6125039683181291503624) (lf 121510330671253) (lf 121510330671253)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 12214550582) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705077) (lf 8855392017465150701620) (lf 8120705077) (lf 8120705077)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (node (lf 3539277) (lf 7969930285327948841008) (lf 3539277) (lf 3539277))) (node (node (lf 12013887651) (lf 6862945485923151052828) (lf 12013887651) (lf 12013887651)) (node (lf 6778691653) (lf 7896071256936496496698) (lf 6778691653) (lf 6778691653)) (node (lf 16108036264) (lf 7305586274501646270484) (lf 16108036264) (lf 16108036264)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 9150341751067296202780) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 8855301948771138011194) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040960203) (lf 7231817312605183361044) (lf 16040960203) (lf 16040960203))) (node (node (lf 1400971) (lf 1080949681804935196) (lf 1400971) (lf 1400971)) (node (lf 12550791339) (lf 774711501729923112) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 123152148201562) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 1044942875756363798) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 1117024658312331376) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 9150422824656682041388) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 7969714090555602108424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178785) (lf 7969759141945038684196) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682645) (lf 136351656640566) (lf 121506840682645) (lf 121506840682645)) (node (lf 1405189058061565992) (lf 8855401024664405458996) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490133) (lf 891820483057057854) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 12214255627) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 7822230220953321111580) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 9150539929242110165056) (lf 5973270597) (lf 5973270597)) (node (lf 1957999) (lf 7305658332095684329492) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 954857684640038923) (lf 385041) (lf 385041)) (node (lf 130303739125925) (lf 819747497869492264) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223439) (lf 792710508083281932) (lf 6510223439) (lf 6510223439)) (node (lf 136356019486902) (lf 7231844337501482516506) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 117108525670533) (lf 98967321215016) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 963864885103083564) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1044926382142177288) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457325) (lf 8191291207615796346916) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 12885721152) (lf 4228112407) (lf 4228112407)) (node (lf 4094124061) (lf 837769592960401462) (lf 4094124061) (lf 4094124061)) (node (lf 122609909481630) (lf 7305604284502109274124) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473761) (lf 1071975465952673854) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9150404801462079504412) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893214411) (lf 9150539935839179931724) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074417) (lf 7674755343157132083220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695879) (lf 864791188308672523) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 8265105207707556298792) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 7453115184498247565320) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3187075) (lf 6125057710773940551712) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93091568025196665124454420) (lf 819754094939258932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 999873890375680008) (lf 5973401685) (lf 5973401685)) (node (lf 3359035) (lf 7305793449980110340134) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516225552) (lf 14227914836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 918834386387435574) (lf 4362592305) (lf 4362592305)) (node (lf 123710025113761) (lf 1044926382410612748) (lf 123710025113761) (lf 123710025113761)) (node (lf 3441009) (lf 8191291226307494019142) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 1138790) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 9150503880653881835548) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323589) (lf 1008922871609426004) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651122103079349665842) (lf 747680005676646422) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 8855247897879028072492) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308436063486623764) (lf 675614715057192968) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 1044942876427452448) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 12080332852) (lf 1286173) (lf 1286173)) (node (lf 135252212596886) (lf 864790091213045812) (lf 135252212596886) (lf 135252212596886)) (node (lf 136354476007638) (lf 8191291192222633558024) (lf 136354476007638) (lf 136354476007638)) (node (lf 3457353) (lf 7674728333653995716650) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1116992771199811638) (lf 14161584323) (lf 14161584323)) (node (lf 1603345245797105700) (lf 7969885229540465754124) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 11275395112) (lf 286731) (lf 286731)) (node (lf 95119098552483) (lf 7084324429206577840156) (lf 95119098552483) (lf 95119098552483)) (node (lf 116561924366468) (lf 9150503897146556252218) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040681643) (lf 6051252713483388846100) (lf 16040681643) (lf 16040681643))) (node (node (lf 80999653353768227677749252) (lf 819747500218302504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 7527082322370501181480) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 136347495743578) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 8191246163922941165590) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 864785693166534700) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 7231862342004387381256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293473) (lf 7969786163542802956324) (lf 3293473) (lf 3293473))) (node (node (lf 990879889489084564) (lf 117660227125306) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638710399019) (lf 1116991671688183860) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338079) (lf 1044916486805815308) (lf 6510338079) (lf 6510338079)) (node (lf 3424599) (lf 127556502716478) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 810733701679185948) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973270537) (lf 1116998268757950528) (lf 5973270537) (lf 5973270537)) (node (lf 7584210991) (lf 7305703368091958116372) (lf 7584210991) (lf 7584210991))) (node (node (lf 647215) (lf 94564711235595) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 7527136365566029725736) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 936831193717538838) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905775456473) (lf 8191093043734633545754) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848892909928580) (lf 112161460944936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 1008900881376870444) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 792708305369038856) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211569) (lf 7231916401692590342182) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 116561923440716) (lf 10805829783) (lf 10805829783)) (node (lf 4094074925) (lf 7527136373262611120182) (lf 4094074925) (lf 4094074925)) (node (lf 53332689952801) (lf 6051252709085342334988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391845) (lf 8191246189211708604484) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 737291) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 8264979100320919928860) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1008918473428697164) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 5903651740395191353366) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7600842271574581133446) (lf 1080963975456096310) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 92365822656552) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 7231916398394055458848) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 11543461932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098977826827436180) (lf 7527109350565335220276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901719) (lf 7674728314962298044424) (lf 8120901719) (lf 8120901719)) (node (lf 3244351) (lf 7674737338654227218470) (lf 3244351) (lf 3244351))) (node (node (lf 106113677893777) (lf 123159664394326) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362477601) (lf 8265096208204882935862) (lf 4362477601) (lf 4362477601)) (node (lf 123709622460577) (lf 7305703363693911605260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359091) (lf 8781623065464292442182) (lf 3359091) (lf 3359091)))) (node (node (node (lf 756683911430455428) (lf 16644104312) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957412) (lf 1008892084881145884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132676) (lf 1117009263874310228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 8191102048734865047574) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 1008923973604081750) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 7896026213243641315372) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237843) (lf 8191029983444245594120) (lf 121510599237843) (lf 121510599237843)) (node (lf 3162391) (lf 8191291205416773091360) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 131953475846196) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362526773) (lf 7822338320538517733428) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224275482) (lf 8781623031379431981064) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293515) (lf 972874282441359408) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 16643981412) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 1044949472155140108) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 8264916049926136627228) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768159698950) (lf 1116994970223149114) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757540335786) (lf 7305631310497920057364) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 112710479093893) (lf 92368305684520) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 8264952085320225423400) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 131948912361572) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 1044949472826228758) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 8265060173910305767468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151126) (lf 8191093033839028895752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 7305793448880598712356) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 12483084346) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 98962892423220) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376054863) (lf 7305586270103599759372) (lf 6376054863) (lf 6376054863)) (node (lf 3391835) (lf 999907975236206654) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 7084369465202851627036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 9150593972437638709312) (lf 5973352457) (lf 5973352457)) (node (lf 16175194287) (lf 7674728321559367811092) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302673) (lf 819754091852234763) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 9150449844055423057960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 936839989810561062) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905574121688) (lf 999883785980330010) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 954862087519248516) (lf 123156577386536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 6863008549520194945170) (lf 1080958476085936172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 7969786148149640167432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391797) (lf 8191147093527231856678) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 13691027532) (lf 14966579351) (lf 14966579351)) (node (lf 4362592315) (lf 8265006136212335362102) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457250336) (lf 7305631306099873546252) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539301) (lf 7969930296323065118788) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 15033171979) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920688686960707141640) (lf 7822284264148849655836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535388872717) (lf 1117004865827815500) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 8191048005539336503318) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 7084360466799689891884) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 7305577260705321746440) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 891800691847708704) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 131952938975276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 837768493448773684) (lf 4228309015) (lf 4228309015)) (node (lf 8120967257) (lf 8781532959386884407304) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 1044949473899970598) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 136353804124246) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1581216) (lf 9150539923744552026166) (lf 1581216) (lf 1581216)) (node (lf 1013431976446263456) (lf 972854491232059404) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3506547) (lf 1044953874765119568) (lf 3506547) (lf 3506547)))) (node (node (node (lf 92368641532038) (lf 774704900767711243) (lf 92368641532038) (lf 92368641532038)) (node (lf 1400875) (lf 1116978477548650524) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1117010363385856086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 891795194289569814) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 123152013983755) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783081) (lf 8855256905078282829868) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510599237829) (lf 7674539163777948139528) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293463) (lf 1044957170078826528) (lf 3293463) (lf 3293463))) (node (node (lf 10478020867438799962124) (lf 112162400469046) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8120705079) (lf 8265096207105371308084) (lf 8120705079) (lf 8120705079)) (node (lf 15101305045) (lf 5903624713299868942348) (lf 15101305045) (lf 15101305045)) (node (lf 3440973) (lf 7674728336952530599984) (lf 3440973) (lf 3440973))) (node (node (lf 11476983971) (lf 6346436651858344083484) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1080963973644075062) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 5682272796012252938260) (lf 136905372803241) (lf 136905372803241)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 12080021515) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 9150359765465805717532) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117661100425350) (lf 7896161332227578953792) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941677) (lf 6493992585651732906004) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 837764098019508268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316686594672459788) (lf 7084369471799921393704) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 134705744773128) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 8781623039076013375510) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 10469818396) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 954857685848326188) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 7305658325498614562824) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522857) (lf 7674737337554715590692) (lf 3522857) (lf 3522857))) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 7084387493895012302902) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926440472734) (lf 6125012663782550487052) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3318163) (lf 999913472794427454) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 13691347020) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 8264961085922410414108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 1116998268758048832) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 7674737328758622568468) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433739) (lf 918833285130780683) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 8855355982071061905448) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 5682227753418909384712) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449862207) (lf 8191291202118238208026) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256777044239291965446) (lf 136350717116456) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074917) (lf 7822239241346715402292) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061472918) (lf 882780298319216648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178809) (lf 972868784883220518) (lf 3178809) (lf 3178809))) (node (node (lf 53328528777233) (lf 117661971955796) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228341807) (lf 9150449851752004452406) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 7305649320498383061004) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457383) (lf 1044953873959813188) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 819211) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 864776897073512476) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495239061920055308) (lf 963886875335639124) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 6125057705276382412822) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1008918476045942860) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 810742496966901804) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 5903633718300100444168) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 127554086748192) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 105565196386356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 7527136372163099492404) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930389) (lf 1044943974328483848) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293511) (lf 7969786166841337839658) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880453079184) (lf 16107044954) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 8855401025763917086774) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 7674728317161321299980) (lf 1859779) (lf 1859779)) (lf 3408249))) (node (node (node (lf 352267) (lf 954848892238331932) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 6715389554328785485864) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1071939182068744214) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 131950724382820) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 8264979109117012951084) (lf 97318390276241) (lf 97318390276241)) (node (lf 9003002018649834406084) (lf 6493974564656153624584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440925) (lf 7305658340891777351716) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 123157516910646) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606761) (lf 9150539922645040398388) (lf 8120606761) (lf 8120606761)) (node (lf 14832803997) (lf 6493920523659648335884) (lf 14832803997) (lf 14832803997)) (node (lf 3375445) (lf 8191291214212866113584) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 7084306414808068325404) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 864793389076840506) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907176) (lf 8191029990041315360788) (lf 16644907176) (lf 16644907176)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 6641602571436743295004) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163408068740) (lf 9150449853951027707962) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906463915) (lf 7305604288900155785236) (lf 15906463915) (lf 15906463915))) (node (node (lf 1663115) (lf 1116978478823964700) (lf 1663115) (lf 1663115)) (node (lf 12550758563) (lf 6715425583125804515368) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 1080987063388209242) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 8781532967083465801750) (lf 2007221) (lf 2007221))) (node (node (lf 14161191059) (lf 92369446043676) (lf 14161191059) (lf 14161191059)) (node (lf 106114751733905) (lf 7527136367765052981292) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682637) (lf 105565599039546) (lf 121506840682637) (lf 121506840682637)) (node (lf 1405189058732671016) (lf 98962758123572) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6510338139) (lf 7674512144379207122956) (lf 6510338139) (lf 6510338139)) (node (lf 3539285) (lf 936856480001851454) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 810733700873879580) (lf 56628540153895) (lf 56628540153895)) (node (lf 4765294601) (lf 8265105220901695832128) (lf 4765294601) (lf 4765294601)) (node (lf 7584211047) (lf 1044926382947483668) (lf 7584211047) (lf 7584211047))) (node (node (lf 647185) (lf 954857688331354156) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 819747498003709992) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 76973666189324) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 100066832859176) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 94564711612460) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 7674611221371986198536) (lf 119311441649815) (lf 119311441649815)) (node (lf 3506477) (lf 1044953871812329508) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 12885737536) (lf 6375596055) (lf 6375596055)) (node (lf 4362575925) (lf 837769593094619190) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (node (lf 3490145) (lf 127558247759934) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 14362001419) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 7084387479601361141788) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 963882477154910284) (lf 13758980291) (lf 13758980291)) (node (lf 132507191877809) (lf 8191291198819703324692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433759) (lf 963870384875814966) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 963862686079828008) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 7674476113383164837896) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3252619) (lf 8191093047033168429088) (lf 3252619) (lf 3252619))) (node (node (lf 963857191810515078) (lf 112161729380396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 819754095073476660) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 127552476135432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391803) (lf 7674728331454972461094) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 8855355989767643299894) (lf 4362592289) (lf 4362592289)) (node (lf 123709890961617) (lf 7231889365801174908940) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457393) (lf 1044949476047454278) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 9150539909450900865052) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 9150593983432754987092) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023669) (lf 7231871356900223533078) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 116557293060180) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 9150395803058917769260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 7231799291609604079624) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326223) (lf 7674737335355692335136) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 123157382692916) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 864790091347263540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354476007636) (lf 1044949471886704648) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490121) (lf 7674737340853250474026) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1008906378800791606) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 1044943974596919308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 11274616843) (lf 548875) (lf 548875)) (node (lf 99517145063587) (lf 7527046286976412385308) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 954865382429720634) (lf 1630279) (lf 1630279)) (node (lf 130857723248842) (lf 6125039689778361270292) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 81000833945388945089052676) (lf 819747494782369803) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 7822230227550390878248) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 123152148234336) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1044943975268007958) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (node (lf 7084346957107568115856) (lf 864785693300752428) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 47834326425623) (lf 7305649318299359805448) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 891802890870964260) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084556) (lf 12482986042) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576050203) (lf 1008905279423381556) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 8781316788803793485836) (lf 6376087639) (lf 6376087639)) (node (lf 3473751) (lf 1071964470836232254) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 12483387450) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8855247889082935050268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352517) (lf 1008911876358930496) (lf 5973352517) (lf 5973352517)) (node (lf 7449927759) (lf 891794094777942036) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 1080958476085461003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 7822284270745919422504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7584096337) (lf 765696606900404250) (lf 7584096337) (lf 7584096337)) (node (lf 136905708437736) (lf 8191102050933888303130) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 954862087519248530) (lf 116559507521576) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7231916385199915925512) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244337) (lf 7305703377987562766374) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 117661435084876) (lf 14966595743) (lf 14966595743)) (node (lf 4094074909) (lf 7822284278442500816950) (lf 4094074909) (lf 4094074909)) (node (lf 53332287299617) (lf 6125039685380314759180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424613) (lf 1044943978355015748) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 1138778) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 837755299309240348) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1008918473562914892) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789224625) (lf 6051225692985136201750) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1116985074618515496) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 6051198663690790535176) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7305703374689027883040) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 134152566636692) (lf 7822257255745224917044) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288981) (lf 7969876220142187741192) (lf 6510288981) (lf 6510288981)) (node (lf 3309887) (lf 8191246172719034187814) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938193) (lf 14362116182) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208975238779502624) (lf 954863183272247350) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1013431976714764496) (lf 7969786150348663422988) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391859) (lf 1044957172628963398) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79174032212100) (lf 16643981323) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044928033423917192) (lf 85768618590236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 1117009263874326612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1044926383081701398) (lf 2023635) (lf 2023635))) (node (node (lf 14026940553) (lf 117654455762955) (lf 14026940553) (lf 14026940553)) (node (lf 91882494649641645491159056) (lf 819749696221659180) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530437) (lf 1044917586049024008) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211543) (lf 1044949473497317408) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477269) (lf 136351522422836) (lf 33537319477269) (lf 33537319477269)) (node (lf 3691421737) (lf 8265060178308352278580) (lf 3691421737) (lf 3691421737)) (node (lf 1558297154224209946) (lf 1044957168468213768) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342667) (lf 999895880608235568) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 16107044966) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 100062404050998) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 8191327223218675843084) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1138821) (lf 1138821)) (node (lf 99517145063557) (lf 774704904525938716) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393151171) (lf 7822338327135587500096) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857051963562) (lf 7674566191972782178324) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 112711552966797) (lf 92368037265448) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124849165) (lf 810740298748952616) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198023) (lf 136347495743588) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 8781587010278994346006) (lf 974903) (lf 974903))) (node (node (lf 46732801187861) (lf 10469720092) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497287824) (lf 9150503889449974857772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 103367511405016791359471638) (lf 1044925282630533128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 7674728330355460833316) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 131953878499386) (lf 2214846491) (lf 2214846491)) (node (lf 12550815914) (lf 1116991671688265780) (lf 12550815914) (lf 12550815914)) (node (lf 6376054815) (lf 7453160222693544607756) (lf 6376054815) (lf 6376054815)) (node (lf 3440987) (lf 127556636950590) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 12886040640) (lf 1409359877) (lf 1409359877)) (node (lf 783718705347707014) (lf 7527091322972686172188) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1477229061658427460) (lf 1080969471202197568) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 131957436039342) (lf 7969876226739257507860) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433745) (lf 837768496066019380) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 7822338313941447966760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353743) (lf 122053643190334) (lf 132506252353743) (lf 132506252353743)) (node (lf 25502318652) (lf 127553684095002) (lf 25502318652) (lf 25502318652))) (node (node (lf 1237015) (lf 11275108392) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1116987273641771052) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8191147077034557440008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424565) (lf 1044931881713664038) (lf 3424565) (lf 3424565))) (node (node (lf 999887088878043286) (lf 13691043916) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362592311) (lf 864791190724673590) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738332016672) (lf 7674566187574735667212) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359079) (lf 8191291225207982391364) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 15033524320) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 7896071240443822080028) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104516) (lf 9150666036628746534988) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085498367650955440) (lf 6493974572352735019030) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214731785) (lf 954875280248963148) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 7527082324569524437036) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 936836688792502304) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 136350985551916) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691307031) (lf 837768493582991412) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 7674737322161552801800) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211591) (lf 8191327237512327004198) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837821505680) (lf 15033172058) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12953452704) (lf 8265105215404137693238) (lf 12953452704) (lf 12953452704)) (node (lf 1013430876934635680) (lf 999876089398935564) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3539315) (lf 1044957173300052048) (lf 3539315) (lf 3539315)))) (node (node (node (lf 92368641532036) (lf 774704907143184412) (lf 92368641532036) (lf 92368641532036)) (node (lf 90067113590792198824411146) (lf 85768752889884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1008923970986836054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 972859988790198294) (lf 1728691) (lf 1728691))) (node (node (lf 7674638256168252833928) (lf 1117015862219309152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849705) (lf 7084387488397454164012) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510599237781) (lf 1044919785072312328) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 6494001601647080685604) (lf 3195163) (lf 3195163))) (node (node (lf 10478020865789331144716) (lf 116560447045686) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8120623145) (lf 954862083760619572) (lf 8120623145) (lf 8120623145)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (node (lf 3457357) (lf 7969876242132420296752) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 6641584557038233780252) (lf 12013854883) (lf 12013854883)) (node (lf 5704884293) (lf 7527136375461634375738) (lf 5704884293) (lf 5704884293)) (node (lf 16644964585) (lf 6124994653782087483412) (lf 16644964585) (lf 16644964585)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 12080734260) (lf 1204359) (lf 1204359)) (node (lf 810740302977712260) (lf 6862999529118679597084) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117661570228358) (lf 8265096213702441074752) (lf 117661570228358) (lf 117661570228358)) (node (lf 16175177933) (lf 7231862348601457147924) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 864785690750451723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 7527091329569755938856) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 666609718516678668) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 6051252716781923729434) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 131951865233436) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 8855392013067104190508) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 7674593206973476683784) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (node (lf 4362575931) (lf 7527109351664846848054) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340830) (lf 6272586616372495335436) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375457) (lf 127557308121150) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 819740900799725596) (lf 1384489) (lf 1384489)) (node (lf 12175202411205714526218) (lf 954875277900152908) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723713584) (lf 7969885233938512265236) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695883) (lf 98962757812235) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 8265096200508301541416) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 5903588682303826657288) (lf 132506252353681) (lf 132506252353681)) (node (lf 210014640652382) (lf 1044949473094664218) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279781031942) (lf 98967589650476) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074901) (lf 7896026217641687826484) (lf 4094074901) (lf 4094074901)) (node (lf 9076798001593970114710) (lf 891787497708175368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227961) (lf 999890383050096678) (lf 3227961) (lf 3227961))) (node (node (lf 53330676293661) (lf 14227816532) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212065) (lf 7969732107153134878732) (lf 123710025212065) (lf 123710025212065)) (node (lf 3285391) (lf 8781623064364780814404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 1138788) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 864776897207730204) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 8855401042256591503444) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 738672806421889046) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 112159246549068) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 8264952087519248678956) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 6124994647185017716744) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 7305793446681575456800) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 112162266251316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135801968320663) (lf 7822284277342989189172) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 8781541966586139164680) (lf 123159866687700) (lf 123159866687700)) (node (lf 3342663) (lf 972870983906476074) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453062800) (lf 16643981402) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 100062269751350) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 7969876222341210996748) (lf 1859747) (lf 1859747)) (lf 3424633))) (node (node (node (lf 614411) (lf 963856091493089308) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 7084324435803647606824) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 117654590095446) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 7305793441184017317910) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 136347495727115) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 837764095402262572) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 7231844327605877866504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3473693) (lf 7674593222366639472676) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 12214632502) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120705065) (lf 963869282344288308) (lf 8120705065) (lf 8120705065)) (node (lf 14832738461) (lf 666609714825691148) (lf 14832738461) (lf 14832738461)) (node (lf 3391829) (lf 1044949474571059248) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 7527028272577902870556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 8265006138411358617658) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880488) (lf 6051225691885624573972) (lf 136355549880488) (lf 136355549880488)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561454579844) (lf 7822338323837052616762) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040878283) (lf 7674539170375017906196) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155085) (lf 810740295393411083) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 6862999535715749363752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1117015860944044122) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 7674737329858134196246) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 7822284272944942678060) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 121506572181645) (lf 112162668904506) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405189058732654632) (lf 98962892341300) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6510338135) (lf 7969660049559096819724) (lf 6510338135) (lf 6510338135)) (node (lf 3359063) (lf 972885277557686334) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 12482723847) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 8264952078723155656732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352519) (lf 963875880219361344) (lf 5973352519) (lf 5973352519)) (node (lf 62129856897071) (lf 7231889370199221420052) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385055) (lf 94564040146955) (lf 385055) (lf 385055)) (node (lf 130304007577765) (lf 7084387486198430908456) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 127552745021452) (lf 6510223437) (lf 6510223437)) (node (lf 8121147481) (lf 7674566195271317061658) (lf 8121147481) (lf 8121147481))) (node (node (lf 117110136283269) (lf 102265856147496) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 94564845830188) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1044928581165465608) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522861) (lf 1044957170347261988) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 8855274924974350483510) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 7674539165976971395084) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 14362435670) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 7527109337371195686940) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198019) (lf 1080976068271882316) (lf 13893198019) (lf 13893198019)) (node (lf 132507057856721) (lf 8191327227616722354196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695903) (lf 100062269456395) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1008898682353614888) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 1044912088490803208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3318163) (lf 747685503234785312) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 116559775957036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134152566751396) (lf 8855256909476329340980) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288983) (lf 7305793433487435923464) (lf 6510288983) (lf 6510288983)) (node (lf 3522875) (lf 7969876236634862157862) (lf 3522875) (lf 3522875))) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 7674611223571009454092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 16107266160) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289417) (lf 963856088204754972) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323533) (lf 116555078467668) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 116554944118795) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191848) (lf 6863008545114027376684) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308434414017740820) (lf 7305586267904576503816) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195157) (lf 7969885240535582031904) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 12080414772) (lf 18143888236557) (lf 18143888236557)) (node (lf 135252212498582) (lf 8855301945472603127860) (lf 135252212498582) (lf 135252212498582)) (node (lf 52232909840411) (lf 8191327221019652587528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 1044953872214982698) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 835684) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1008906378935009334) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245796859940) (lf 7969903243938975268876) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 11275427880) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 7822194192156302082076) (lf 99517413499043) (lf 99517413499043)) (node (lf 6912794691) (lf 1116994970223067194) (lf 6912794691) (lf 6912794691)) (node (lf 130857723248810) (lf 720657308400746516) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 112711552868493) (lf 864783491727163403) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 7896017203845363302440) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1117015860944093280) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7674755344256643710998) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320616) (lf 8855301941074556616748) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 52232641372183) (lf 7674584199774221926408) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162407) (lf 972867685371592740) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 123157785346106) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11584834534455804051482) (lf 8855446060660679245876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232909938719) (lf 5682272791614206427148) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490135) (lf 936857579513495614) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 12885426183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707747) (lf 9150395794262824747036) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436383241) (lf 1008911876493148224) (lf 5436383241) (lf 5436383241)) (node (lf 7449927727) (lf 7305793440084505690132) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907620) (lf 864783493472190504) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223377) (lf 792723702222815268) (lf 6510223377) (lf 6510223377)) (node (lf 136905708437720) (lf 1044926383350136858) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954862087049461892) (lf 117659019165736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824099) (lf 94564845912108) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 7305703361494888349704) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260721) (lf 7674638259462424887334) (lf 3260721) (lf 3260721))) (node (node (lf 10671579287) (lf 13690945612) (lf 10671579287) (lf 10671579287)) (node (lf 4094009373) (lf 7896071254737473241142) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457315920) (lf 720652910354235404) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457381) (lf 8781541999571487998020) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 8855274910680699322396) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919587536) (lf 6125012669280108625942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140957193) (lf 1116998268757737479) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 6715425585324827770924) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 666607515802435592) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 7969786161343779700768) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 11543543852) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 837768492777685044) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 8191237149027105013768) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 14362132566) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953452704) (lf 954863183406465078) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976714764448) (lf 882782497342472204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424627) (lf 8781650087062056714310) (lf 3424627) (lf 3424627)))) (node (node (node (lf 756683911430455428) (lf 16644137080) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 85768752807964) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 117654590013526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 792716001950433302) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 123154631229530) (lf 11879587985) (lf 11879587985)) (node (lf 97318524526761) (lf 819749696892747820) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307530389) (lf 5903651732698609958920) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 8191327234213792120864) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 102266795671606) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8120623157) (lf 9150503893848021368884) (lf 8120623157) (lf 8120623157)) (node (lf 1558295504352788506) (lf 5534689831825006821388) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375437) (lf 127555160490032) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 16643981414) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1080963973644058678) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 1044953870201716748) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 774704904660156444) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583311200390) (lf 918839883811356736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974509) (lf 7969714097152671875092) (lf 1974509) (lf 1974509))) (node (node (lf 6346382602072256233604) (lf 1080956278874701864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068316686594672508964) (lf 8855247895680004816936) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972619) (lf 1117024657037197412) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 8191327228716233981974) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 123155772080156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827363070096) (lf 7896161321232462676012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 103367511432038939215052822) (lf 6494001586253917896712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309863) (lf 7969876235535350530084) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 136351925076026) (lf 2214846487) (lf 2214846487)) (node (lf 12550815898) (lf 1116991671688282164) (lf 12550815898) (lf 12550815898)) (node (lf 123710025162959) (lf 7674521151578461880332) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490139) (lf 1071965570347876414) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 13691314252) (lf 2483101701) (lf 2483101701)) (node (lf 819747502366670982) (lf 7822239228152575868956) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1477229060987322376) (lf 1116998268758032448) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1974385) (lf 8191237155624174780436) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 864790088797028359) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8265060171711282511912) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 5460866824533992112136) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941725) (lf 1044942876024799258) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 11275124776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 9150666019036560490540) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 1044931879700398088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473717) (lf 882796790993633318) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 131955086458956) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 864791190858891318) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401054597152) (lf 7969714092754625363980) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408231) (lf 1044949475913236548) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 819207) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 864776896402423836) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495239061920104460) (lf 8265105231896812109908) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1085497268139327664) (lf 720658407912374294) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288473609) (lf 954875280517398604) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 7822230229749414133804) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 8191020976244990836744) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 972865486348337184) (lf 3195149) (lf 3195149))) (node (node (lf 102815008792731) (lf 100067638165556) (lf 102815008792731) (lf 102815008792731)) (node (lf 7986405399) (lf 8855274923874838855732) (lf 7986405399) (lf 7986405399)) (node (lf 136903762043093) (lf 7969885227341442498568) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227975) (lf 1044953871946547238) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079196) (lf 819290) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953452704) (lf 963870382527004726) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 127552744570892) (lf 1859683) (lf 1859683)) (node (lf 3252619) (lf 8781650092559614853200) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 918820095219302428) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1116978477548732444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1008923971121053782) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 999881586957074454) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1204243) (lf 9328967780) (lf 1204243) (lf 1204243)) (node (lf 132504104607919) (lf 7527109346167288709164) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 6051252706886319079432) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 747687702258040868) (lf 3277083) (lf 3277083))) (node (node (lf 10478020867438799912972) (lf 117659958689846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362510377) (lf 954862083894837300) (lf 4362510377) (lf 4362510377)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (node (lf 3490125) (lf 7969885249331675054128) (lf 3490125) (lf 3490125))) (node (node (lf 15235080355) (lf 6715371533333206204444) (lf 15235080355) (lf 15235080355)) (node (lf 6778626117) (lf 7822284280641524072506) (lf 6778626117) (lf 6778626117)) (node (lf 136355549880488) (lf 7231799298206673846292) (lf 136355549880488) (lf 136355549880488)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 7084360458003596869660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 954868680830386240) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177901) (lf 7969732111551181389844) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 918828887084204043) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 819747497198403624) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 6125039693076896153626) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 9150539918246993887276) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 7969741112153366380552) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195179) (lf 8191246171619522560036) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 12885639232) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 7822257256844736544822) (lf 4094124085) (lf 4094124085)) (node (lf 123160269275294) (lf 693631312589963276) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408225) (lf 999917870841004094) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 819740900933943324) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175256455500754599946) (lf 954875278034370636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723467824) (lf 8191246162823429537812) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 98965375451188) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 954855486690852904) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 6124949611188743929864) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 210014640652350) (lf 8191327230915257237530) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 819754094268170292) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 936823494652968968) (lf 1777753) (lf 1777753)) (node (lf 3277113) (lf 127554489401382) (lf 3277113) (lf 3277113))) (node (node (lf 10625612834976808796176) (lf 123159530176596) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96111964126363120197550110) (lf 7896125297933001785398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 1044925282898968588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375473) (lf 1044957172494745668) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 1106022) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 8855301932278463594524) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301387) (lf 1080980466318393428) (lf 121510062301387) (lf 121510062301387)) (node (lf 811059) (lf 7231862349700968775702) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 112156897542155) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 810742497637990444) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 6272568599774962565128) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7674728328156437577760) (lf 3244303) (lf 3244303))) (node (node (lf 837755303000948874) (lf 116560312827956) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 100617260679318) (lf 864790090541957172) (lf 100617260679318) (lf 100617260679318)) (node (lf 1117015867454570708) (lf 7674755336560062316552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408201) (lf 999892582073352234) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 15033204832) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 100062403969078) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 1044942875085275148) (lf 55531981545509) (lf 55531981545509)) (lf 3449251))) (node (node (node (lf 1155211) (lf 1008892087766876188) (lf 1155211) (lf 1155211)) (node (lf 12550774955) (lf 7895981175048344272936) (lf 12550774955) (lf 12550774955)) (node (lf 7449747535) (lf 1117010363385954390) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 7453367393773962166294) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 136348770959460) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 837764095536480300) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 7305631303900850290696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3490077) (lf 8191102056431446442020) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 12214648886) (lf 121506572230805) (lf 121506572230805)) (node (lf 1405158271735988264) (lf 963869283015376948) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1008927826794610844) (lf 7231790286609372577804) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3424597) (lf 1044953872617635888) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 756690505345335324) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 864793389747929146) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880488) (lf 6125012668180596998164) (lf 136355549880488) (lf 136355549880488)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p34559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c809513b8356032a89cc02d081144de0f5821a80df01840378234a147428c13c5135808a3fea88bc5a503851b8602c9116815b1b84056513386ea3012037c01900dd44c606380bf083101b605980bf00d944be079848f019544b6079912b8922032a894ca31076a2912893c64d0bf101d6022826700e944961e381bea247170429c512180f6435a88fc0610839447685981c2a15f42bc056511b8582422a3f3c7550ecf1f9c3b3511981060b34065511786a208b288ac0ef03a942c605690b10271444e03082cf0195443e0cf8079221d44461ac8004a21f03f41ac90d6a11f423c05646e58dca02b2886c28b05c91b6e36d80aca2170c1c1ea4221844208a23e6c7ed0f9a198a884c0d700092a661d98a9897430ed45d0510780aa090c01b8066a20b0e341df51038da21cb284bc0d5048e0aec0024717878e0bb2002c055217a1e6c38b8227001e001484b50bd80aa1b5437990bca15f42bc11551018c9a0c4284dc0ad2136070a390c79b0e4143fe02f81b30a4205123aec74f0eb91b7636e80aca1fb43640df50fb81660c3209bc0fd026d09d61c68274a1f3133c2c1856aa0ff018483f50f780f609d23a2c7ed0e8943d602a80d5032e06fc09b90b3a1661c1a879c05d008203ac03750cb80fe039415290caa1e30b3c119406b816602fc035507f859e41fa877c7fb0f271fb43c947dd8fbe1f72371c6e3015940e63c787a710011df63f6877c8e3b1c7481c82e4a1db1a4c2c386c0a1d700fc070901aa15b0c7c1dc838ea0df038c8564743a0de1d0a3fbc7f90fee41ca874c04300e1439e24980caa1cb127c2cf50e3808201c2861c0e12185420605980b92101428e05690a30e3d43863f2871ca07b010c81e50df8b7e14e286ec1e50bd208b286dc7d70e25436638386d18fae1b4286bc057015a42c409e42e98e3e42ec17446d78fce1b5a86ad08705d1434e3608ff38d6a3fcc3fb46cd8f521b343fb86c0a1a33f9c3d450cf8bc6424e33190930f51433681385e28fdf1fbc35a50cb8092025a864c7e70e3d42be8578712a18f073c1eb50c587ee40a2861c07f007e025a36fc6df01591d5e3eb8756a183125c2d150bf87ba143c209473180ae00cc06790848ddf010480e46c580ae1cc2361c05701ae094405686db0dbe1b0c36286cf0dde42f60338003026d40460219010a1771f9c395406b808201aa85cc04101d201d285bc085091a032a85ad0b101591cc639880aca1671f5c37750b18dde42be3eb86de8e631b8481781368d8f1b1c39850ad80fe060484046eb8fca1baa842c067015a421436746f78f7a1bda855c33f124542a60ce8136a14f0f2c172470f8fca1c3a852c05d00d51bd63f386f4a1471f9c36e50a18e06070284fc0db2139423e84786e2a13b06fc056909ba10a1c0a84cc0ff02851bc637887bd0e29425e09b8067212b1bac3f286ce8dcf1f9c37350938ff21f2a848c057026d423e113908d8d8e1c5a110c717015a1b1c371421984320064110508b83ca089a844c2e5210f02b439490858fca1b6a841c26307ad42060238096a0ff07ac119407180ba01c23e2c63d0d971b2c3e24fe99fd21aa283ec5850b5d3ffe0228ffea0f7152c4a4416181020582824c553095a4122357c6830aae1aba83cc1f503ee19da83bc6830d7141d634586a882e3053c0b850738d121b02838c6a90cf21b243ed47338fda1cca3f5c6850fd541be36687e98fd21ad2836c4ad20d7418c2d750698d2e104428847eb86420d2239ac0c90b4116ce35a85b30e6a1faa833c69f20b141962d890638f3e1b2636487eb0d6941860f7802ea0bf1a54360505d8b5e416e3be87358fda1e7a0f8c6b503e21cd282cc6810d5d1f3e3e786628eff1f7c3bf50578ef61e463fc8790a0ab14443bd87878ff21e1a829c7df0e69414618582f70195413e3338ff4a09b1af431d904b8fee1fe43df50498d52411e2d784c78fba1f7c3d044bf897e02dc26350458cfa150c26584e0a087005c0158402a08337741498f74a07f14b42948110a07b01741328070a0170f9c80543478d0a0d1a81dc1290052087281cc7e50e511d263f28748a06f02dc06381d4a06b109c6ad503380c61062818c759205f1ef4378502d86460d1a815c0bd018600ba814c67b0bce409e35a87ad03e31f7c3f741ef83de07c433b45358a6a018c24a8418882f018c24a8416a04b03a40d581d2a047193c32b82d1093e032a810c66b0ce214da6fdce471bf6142c71f501f835a166a80ec0e92037017403641dd81fe04aa0ebc1dd0166075a80cc6210d711ace34086b2a02f170c80ac4910989404e02e80eb04c201ba808c05d04ca01ba807c0ef062540361688634a017021424a84488a7714ec3368534a013172435c50078b761ae2802c491098a02cc2cf5003a00214d27fcc08507c23fe2800c48f0b3b018c1ef84188b33167406385989fff0174076806e9ffb06b42e184910b3d3fee02e80ed00d93fe622e848d08913fde24784169feb15f435c4ff38ff21fa27f8c1f3050d3fbe3ed87ab8fda1eaa7f6c6b50e461f1c3f84feb8c4216462ba86b88ae316442b884850d793fa63ec8fe78ff21fda087c10f02b93f9626984d5005d3f8e170863e9fc307cc169823a9fbf160c26785689fb7151c2538fda984b152c2a98c24852f0b8414b46a98cf21aa27eec4a9095a313a7edc4110869) (ReplayFast.packedGroup 6 0x1e7c2d7521b8b0a15b290cc07900fa15bc2668795242f1dfc27152158d0a47ba909c7010d69484610891baa41f048c280520d8cca1ae2905c1cd038e032a904c1250695481e08a8174a40b0c041ea520384fe183a900c27f072947fe1918394a3fb0c0432951fb863a0e428fcc07d00ee47ca8fbc125069947d617c83d0a3e712ac22b51f1892212f406551ef8c361ae22b7c4cd0add1bf63ba86fca3db01643ad8757211a1b7c0058228a25701fc07180ca9ca31eec3e847559ca206743aa4e51a25639440d28eb2a257068c0cf81a71ca5076607881d88eab06840cf8e768daf1b5c3aa5031835a03c489547d780ae143c3eb9031027947ae15e83c7077d47a615e83c723cf1b8c3a683bea3cb15dc0c851e3a3c63ddc2188f70a3c710942158f74a3c300fc04c51df835e041c0ad51dd8c4211ca880c2632201476e1a99090a3b30c34189864304d9475e086832302b501d60758074a3ab04040d4817902b5474e10c821b064a0d228e8c3110192130a8b9c04f22e5423e03c8059058e067c847514d8bba45328e7c57920ed47362bd86b8a3970fac1f48676a14701ec161838d2145472607587eca38f15d423551c5891e40ca8e1c12f0af606328e0c4d109f546fe2668568a37b127481951bb86420d1a0f8c1f1068546e60d98142830b061435c51b78c32184a8dac3552121428637590a0a367005480d51b185a2190c18851af847a42928d6c351223544ee02f913aa357192c35c51a9854e1ae28d3c5c303b507662e181d8a34b193426251a38af21ae20a8c38d033e05428d0c12b0266040c1a3519f81d6406a8cec6310195466e2828144a333186c159470581fe052a0e0c1450056107a046c1c1011a1b5c382519787c6101a8cac01720351ba6019816721f91b661ef841e822f022c08b86e90db1464e30b8612a1b343640e051918936107a8b5d16b2235463e39f8714a31b0d54854518b8c6e17e28c4c57909f9461e296841ea30b00b410e5183891e13028c0c6470d711196073818708ca02628bfc3df080545f60168404a2f707bc10d51798d021ae28bbc50f027945d636d90a0a2e713dc20351718052087a8b7c1ef043d45b624e859ca2d71c5439f837e85d30ae41748276a2d300a40848349043d459e3c787d2a2cb1bac854516387be101a8b0c61b05611c7603d828b03c61c728afc04321491fe604587f90db1457607881d487c70f941f18676a2b7012415584690135456615586b8a28f019c84a90a8a25f3fcc35e510f8f4a16ba86ed08d0daa019a85fc7770fe142be021901aa12f436c88d503b828a40d6350836086bf0d7c33783668ff31b44033471d85721c723fac01b228d088602c82208fe7016485747ed8082406a398c0770e6109d603d82748e2f0af438b47e5858e443a3efc05b21b91f5e24190be8f9f013481d47cb80c644ba3e3c197212d1ef6219903480cf015403345e58cf617920a8c07902a1089e02c822684ef01ec13b415380f2054a045c077011510f603e843c8827016c209422d80b208b2114c059045108ae02c822a827b015c09e413980ae04e209dc0570275023603b808c8f7312ac22a43438cfe0d0a272c67d09c913a633e84e889cf19f427344e38cfa138a13cc07b04f110fe03e843e89c319f42704297874e0a5a2f3c67b0bcd178633d85e08bc719ec2f147ad8fbe1f3a3d3c7df0f711e2e3ef878a8ec31f7c3b047718fbe1eb23a9c7ed0ee11be63f686f88e7b1f5c39e46e98fae1ba236dc7e50db51d1e3a987468e731d4c39c47278ea61c9a38dc7530e351c063a987008f4b1e9c3d247978f4e1e5a3c7c7a70f1d1e0e3d387828eef1e9c3bb47658f4e1d9237fc7a70dfd1eee3e387ba8eeb1f1c3ba47638f8e1d8a3d7c7c70f5d1ed63fc87ca8f371fe43da47418f361d02386c79b0e191cfe3de873e8e131ef438446b58fea1ad23f8c7f30d691f563f886b48cc71f5433147d38fa6198a3e8c7d10cc51f2e3e58662a1fb035402a90fca2af0e340cf82c3077d446e02c911aa15303f402b90a8a2ab038401f90a4a23f123c88f50f180c243c2357c69d0d5d3fde0318ff6a02f03c480b4449810a112204fc07f013d026e03f809a86971a141a5423380c208ca11dc061047508de0308236846b018411a423980c208e2143c083050d3fc60418ff089fb1a0c27e414380be050a0a4c05f0291052e02f814a80e70174039409980fe026204bc07f012d027603f809c828f017c0a3414580be0512281c6830a0513fe34184fe89f71a0c27d45018d0614021a4c68506910d36342834c8d5b1a0435646b18d021ac2087c081021d0576040815c82b702040ad415f8102057a20dc06308351076031841ca05b1a14816441787ce105a8a9c0ed20214546022901c9fc301847f0471d8e3a09da87ed0fd00cd453e0d5909980be42628a6c5db005d452e30c86b88e471f1c39150bb857a036c1e382e48e270d44389471fa1761c7a0dfd0b3037d4526021901c826f067c02c8359026d451e016821e883300740158418a28b06b42e081d4a28717040eb441f80c6107a884c1ad0b4544161239108a11703c4261474d8f361d32389c2c700b2067c882871321151d2e0ce800586aa0012389c7130fae1d2a3b6c35901ae068c002474f8e9e1db2573c3b315cd450604081b1225944fe0158017080d44f607590a4a027)) (q (ReplayFast.packedGroup 6 0xb6c0ff86230c7a22142f1489786ea2092442c7710f85220e813925e90ef240c4658375112d0ab603f808305f20844156440386a63bda18fc82d104a100c18f8877102d21ee1aa8f4090ef4b1440392e5258a4ad4426814f10ee21d482c4877810201fc96c8089004600542ad812b117e171c2e5883b010a01fc013801525ad21d605e80bb010a020c33592cc863f100c9628825063e22c444288750aea186483b92c890eb4ad403f808111c20224478814f1b1e0d4c6cf4403863e21bc41292b5017a02bc03f8027002a4b9475688eb10ea4b9c43d869d24821ab429f92e10982100c43b88e311de236c26683f509c237043bd87910ad2113c6cb83551e8921de43d92b5104a4b94756887525ce009c00a869d0d5a4b8420180bd015e130443b83a1114a235c450487790f64ad441292e51d5a23ac43a92e7004e0054920869d0d5a4b8420180bd015e130429f888311ae2364266887691af129c1fa8f4506aa3a02441c8d7094e16bc3cf86c919560d54659487f9cbe0d5477c487d8406179a43dcead108d21de33e807f010241943f881b70f06062408984e290eb23ac75692e5104a4ad443a86af11d221f243ac8eb1d5a02f405c80af1ca621d443f887d07421a7492086ad03aa14fc43b84c50c9a0f5a43bc87b0cfa41ac042807f004e005425684a7110621dc30e840708dd394e9728825256a02e40578023002a075409592cf117d23a605e80b9010223a42cd8e529b8336441aa8dc0a5cf1abc42348eb91d61adc75692e70d5a0214041861125da190c1e852ed817a02ec31a48eb9d5a1a0447586b8a5d712a431d48eb8b024b9c35692e9256a02f405d8027010618d481992870ce214f447552e98c920f42973c69d11d723a42c288ea9d5b3ab49734d97a5d2365c2268d90a5d3113c2288e80a5cf4b9c41246e9832a1ba2970c57d25c14b9e28292e5256a02f405c85a107723cf673b83551e793ab6426858310a9394e0a78e5306aa3ab2972c0bb004a08ea971c4ab20d54b8605e80af010a01fc0138015080e11b4239864709894b5e203846ca5a30c441eb52c7894e16ba727c1d507a539362ac9240863f0c7c41243918aea4b1a18fc81725a24ad496b88070cf2213418f83a100fe0054040814f0d6a0e443a392e1071e0a3c1a8835307a2393c9558e4ca5c30c7c6c78353071d4b7e7f386bea593021403f8027002a186496452dd8cba0d3408984e6a5b70fec2f052d99b1e0d546cd52d7a58a21523e9c7d30f06138296ac57d08e14b4e1838656a5a3209440b867907421b243ed85530d1e1aa2967c14f10994b3630986150c2e18d2965c30707a14b1e30e92c6a593101c23947378f5e1cda95fc07f01060c0495f52c580fe02049624e018ae615549144df39c16059c6ba48bf80fe02046f98e00911322241008207112522264448203117d4b1e042807f096e11c2962c577039e0632960c4cd09c52106403881d022a21028e1c7390f09392e03f8023002a02048e181889be74b041ac8df31c9605ac6c752c38066019a960c07f01023a7c6ff816b1b3532b63ea86cb0c750e460418081072232b43a152bf8c3e0ac295ec7c50fa94ac63ea8ff38f5e1782750c20324bd383e7f986be8e831d041bf4e0180fe02046d7ce012562383c0b48dae9c03380475047418e821b5295dd01307ad4ae62628470a56f3ac476b81671ba54ad601180b90285369e0b581651b4d485e90b87eea567490c2704e019c0205ac6cf52b182ca059c6be4db782d236da957c2d303e608d2956d09521214aae12a9136a5530b3c0f5825504692afe025809a956b2afc1fb8ab4a54f196432e851083f307e40fd86769fbf3f7c2a485830f261e7c2d852a583d6096411a47e789020f7420987e7087d4a8e2e085a0a54301f424186daa53f0b1c0d386de8413090c0f08208a53b1a4435f529b81de4a660d680caa52f127420e52958c9a123c2615293859a0a7479ac1ed050d34de9498d3704923cd28afc0e922bd4a4e12282511a451fde3fb87d8a5230fe4814528f89ae14ac1f5867691bb0fd41fc88dca51b113c2268d7ea51718f4944c6cb0fc143be877856aa50f185430c8448a50b03c40718d84a50701340975281a01649fe30c860ea4fb04340b050b180ae42c293dc051005d1c7e15c82e50e3e43da13bc2b903c60a2c13b5279819202dc03752778c720bb293ac1af020e052a939c51f24e3126c20e524b892a492a85ac197216a04ea12dc2cf04b60c4237ec3af0112116c37e8174a4df09cc1ca526d85520c5e072809a861f0c5c05a830ea4d70f4c0c186b8a4d30ca41ca52678afa02540c85265893e4032931cfe70d794986255904c949329241d48bf69cd30d4c734525f8bb2178a92ec4cb0a82138a92dc5d90c4a178c2f692598f361ea2867c5d9219d495e2d892558f4a2002929c77f0ff949462b986b8a49f15cc27d41338202056a096c133002e04b2926c6170d71492e1f39032a49319b482c440b8c421006200801b0815491e3ea86cb0c7d4916073809aa4871e0c3f852418d3a416291fc77508ad48f62c285b0a4770c8c1cd52398efa1eac2f0865d09c148de191834aa46b0c8c1a452338d4214f2918c6a106c548be1838650a45b134427f522b9fda0a62914c4d109f9489e190834aa44b1a1435c522384fe0e6a910c1cf07a5487e3be8587243b) (ReplayFast.packedGroup 6 0x40bc84686d30456028c03353758cea0d929b9c323072d41fe12a907ea6e3039c04e50bb851642ea9b7c1e10482089a967c1e5259d294e1cf839d12b52926524839d0746294a52ac39d07462952754c37912b136de1d683af15c936a66d48db71d514cde2b984fca65310a499b47bd83d235943de8d6883d34ca40f4536d98da0fec62947f980661fe29b5c5e7037f221431e40fd81fa059c06881bea6d307841638226a3c303848f0536784c60a749b2c1ed04353fa63448fe90d794d8e16383510fe51fe606787f8a6c305e4087535f81d201ca9aec0d500cd4d6e12e8238837f065c1e281bf23b54d6624b859ea6af18642ed84450c1928065009357140a081450a53578402080c5144a0193e6280410389f4a6ab0c3430f8314a6a703bc0e981db061a0c542bb8cc4a6a307ac11d534f84fe0aba333c66b0cce19c412e9079059e08d29a6c04b012d4d2e022901aa60b03ac982534980e601c405b801b083d4bee2f492faa68f15f40c853458af214029a1c4211ac54d0626684e0811b00ec0465063a0c616da99fc5bf0b354cf62e286b8a677065c06d90b09b5305ac0b28da8a6730fe42a18fa8a66f3eb42178fc4811b05ac0464d018aca158c67fc57909a2140267eccfd1a02108467f4ce9884233a23e3c3590f8d436686c8066a66b18942f553338ce219ac29e53318c4a0ed494e532f8cea19bc29e532d9f5a10c47e4532b884a10ac7dd5329885610a47e94ccb818602c42318ccb09853b7e6ad84231aa1357e2118d2e998b187c35c48e589ee4c1a46ecd5f08a2331246ac8dd11aa0fdc47247b59dba10a476f41e99f8a10cc7e441e783d2079c3da47598eb21d5c81786df001204e2993c6710cd614e2991c6851fe93a9616391109b6715e49144da39b463a940b48db29b4705ac0b28da2a6371bac84853178d121af28d2c621012a11d2665c021002618742024cc9876641ca65eccbd199632dc0b38cc8997b469465e816919dd46960b5816519753bee10385e69ccb1eac3c4489586e2202a1b3ce6506ce018c030805d0026007c8d2855710a2129c98b88370af22254991880b263221649128819043a081477d82491a19225644a8366a34b0d9c98d88958d5a22548d253258bb21782990c4cb20d14c6e98d83672646202c1249320a64717cc745532186ce018c0308021002610a421784071e854c6e1b3806300c201740108013107a3a2c2f9880b10be101c42c83f91a8e346412285e91a5a190c6a9531790a23a2c253861d106d4c2e031930b261b10a42178e2ea617018c02e8cd399a6108466853078042004c20351a580c601747e6910f885235b27ebc69d0d593a2e42884ad10c93996745836700c601747328d671ea310a47e34f3389961382745c3671cca416402f80630a761a7c745843311153a2e46284271d15348634f930e99d7348434e8cea91931a744644d2190a233ac464854d107933ae428854710852326031805f09a214e244ac0c3017e1a742d0489190164c6c410488b80c6017c02e8d6719d6142c6ac436786ce018c030805f00ba399429d888b1ace33ac6908d5906aa142c83388c491170d9c82c83671cca017c031853b018602c434f86b31e66222c2f984c51fae443c464488b9122222c44a84111d153cce06180b100c209241288f51234a3cca732c0c3017e49042d04829845a1bc409e436790be20a4355853f00c2017c0108013260e155c428883d0d2216bc3ce8fe70d821af4312836710ca20842f9880b10b2101c11283f906a63992983c85f1052030c05f806300c201742d08fd70be64c1c7a88d211e9a1934799825126194c1e414885f017e030c2d08fd70be64c1c32693172616202a983c06300ba358c7e1824926193f5e06180c10162018c03084c50c6a3d447e185e91fad443e030805f260d3a2e031806100be3a2c1aa8f4c905314fc06180bf263e208488786ad0cde1a7442185a110a2018402f8f3d077220a41cb83d3029a06dc2da879f10921e4c87c510f9042214429f8831076a417c8878800a63f1a7c356531d8026007c310821ea637089442f531990be4c5e2088842a62b04ac1a653139042202c1b68818a62315f4095530f80c2017c1908364a61b1044448530b80c6017412282491a5d4876481921ca2cf1a5c8b39068a613132c83485af0f0e1e72983cf5106aa3a42982c26700e547ae0cc91eaa6070f0c12282eca6030ca41cb52ff8a4a051297ec1e125f70b2411452f98af613ea97bc04500e14bd600d8021004e00b47f284fea5e740ac81952f1923e243c1bc8908a5df031c05b81daa5db0f84224509d83320f1484e52e7a0f208ca0a9c56702a54b960ce80fd02794b8626b92d987de19da96bc10300320c9409452cf858208b295fc685203141de0c691e5020205827a0d20b1b1d3be64b389191def04544e04ead900620f408a88189ca7018411a8025019537062688d9f8d4219da6c7c5770ba132ce1fb85e099571a2435449038a9a23be1fc923891d7197426e85e491b70ebc46d48e98bb2178422a88e38eee1ec246dc08911b31f543ba845a91af1a8429948cb864e047c1a548bf8b0a15a2458c621012a0ac2452c04b013d22863d588978f820f4416d863c90ef0c7c43b92bf10ea224e2fc86ac90ef0c7c95f8877063e021403f808310de225c30d861311260ac415986110bae))) (q (q (ReplayFast.packedGroup 6 0x2d8656e83a716c1024e04983ff08e950b61d683ab142950ae1bc836f12e150a67f786a8a84f0ca445751a38d0618748d154258ce60e52a11c3f30a01508633c921a8683008400d8340a83f01440268500a83b17cc183826aa8371a04194869f0ced47f630f91fca08f411c655541985fa0ad2a0bc3f727b14f7e26684cb18e5287e9ef8a05074e287aa0ac3a5075a0eac505541387561fc2a08c3ab281f081c814540d8a9a0fe4270540b87c24d82a04c4cd2565501e1fd9238a80b1fbc829877128070d0c32f85e2a803081454153ff81c6025a9fec69d0ced4fbe2ba93eea7f7143c6c453d5a7aa1ec29fcc5870d794fde34f8360a7031e943c787830d26132c2c39380a7eb03140e952b38cfa4aca9f9c4b70ba14fc634f93e0a7db19f49f653ef896e17329f6c55124354fae25b864ea7d30c2417a80caa7cf06f44b240498092027a9e8d3d10fdd4f9633786aca7c7132c27152d987da4b629f0c5f30d594f7e1d783a915a54f761d283ab160d4f1608993d4a4570224915445981121fc43bb8458a767012404c53ada75a2dec9e28c22a75b4ecc9d653db8f621ecc39c87830686198427353d98bc24f5e7f78caaa7ab1e0c27453d3a47247e25e3c36b178d4f463b88cb291d3129c47453cf85fa195a921d24309d14f362659216a7970fec79953c98b0e41929e3cf991f2210847c353c586d62f4a5f1c36b17c54f0e2c290d2a783123426253bf837a277a9dec65305fa17ea1a0c085005e04a41a053bb8aa6277a263c5b1098e1aa2907c57907fe483a9dcc6790cf62e52460c6790cfe23029dbc01b04394ed61bc899aa7670de41b78bac97630dbc5d853b185f20ad29d7c4d7005d4eb65ae837316752cfe1b98b3ea75700ac00d812ea753196435453a78aea45e29d2c69d0a654e8e12085eca7431e0c3d8539f86c64e760d7810702b94e6e07884c4a7334d9c65553978fba32aa9cac14d072d4e4e9098176a7231764958538f895a418a9c6c7c10c754e2e34886250d794e26102925ea53f07fc94f5387858e00129c2c6ad0d661a742ae538189c2144421085aea0af136433b456f899a415c2b7537d917e415e82b84e098ef163463b536787f248e43ed536180a2101a9adc2650cad47ee1cf91faa6b303140ed534f882217aa99ac3f920894cb63c187e319554ca609a8512a60719fc08a9216a593189494e52a38352032a94fc2db0569292e1cf83ad14954a562a189caa16b015c85a5277933a10444d2523f837a418a90dc6c923f31f6c65551db945a0e8c5ab51a586ea255a8b4c7db0d513fc67f88b490746287a882c36f06f62492880c4ad248d436618083d0a17f06a41e950a7938e15244dd50a392da41de4ad837312ad41be1cf83ad074a29127f8c3a9073a28727b2c54f12d93d8e06a90d89b8315dc83b4da5833e428a3a5c2490e95367607f9168811b03440464d258d224cd247ec2bd26050016124800491d30fdc47448f981be49da479c059253d23b606d90a68faf06943eb48e78576441246fc0ed0fd92326250932882e30e8c0b848bb8c364d3a0d0d32b2659054e0d08152915f1a0c6e04209806e0822456c0f3252922ae0d692a2915303cc88048a78346476a13ac2c304e91c5e06d87168fbf0b143ef48a380a24d9a44fc2cf26b522760d89358910315f48d248798aea4b223bcc1ab0289096e075825a8ee70b5c11d476f876a417a0ecc1ad03b11c962ab88c888cb011c232456d85a63fc222bcf651ec61094692416f8c2e05bc47c88bb113e01dc03e807b0c36237c456434187c2140214cc4ab0b5d05be0b788bb0532186c2c0807900fa0eac1a0876f0f2215b445343418e4a186c44f807d00ee11641a083fb11450a6645d867f217e22ec44f816f00ee01f422c8341053220fa1a0c07d00ee227c22b84a108b20fcc8fc88a90c361adc03c807b115e1754281924f035a41bc9b08da50c0a36720b7c8bb02de227c33f807d00ee186c3b987d5068248fa3b9c3a5075622721a0c4a9113d0a661fd885a82df22ec0b788a9113e47e43ba876f0f22186c1a083ab05310d0603c807d2436229a14cc67f0fa905ce17c83d482df22ec44f86b7068217342e781b701e207240e7877302e601f403b889f0942115c3bc87270e02112c35b807900f6186c04e8879022605bc44088730756081c14c487980f201f403b84fd0a06043c7fc8da48ee7112c45d84db025a186c04e8773022a20123b9c07d00ee01ec6bc86051b050d0645781730682216a392c61b11550d0629f889f0cfe01f403b83fb08b21dcc3ba87710efe13a427088eb06821f520b9c89f0d6e01e403e807700f6186c45188e70756081c14c87250dfe1ddc22b84a10ba206dc0e7817310f122be29f889f00fa01dc2ad855511da186c25483f708ae1dcc3ee87710bc2179c32c82070d5222ba476c07d00ee23f447684a90d1a115c35487dd0ee522a644f807d00ee01ec30d88a911e6237e1d5820705324df4392489f913e186446f489fa702186c30c889ea70718fc0db82db07ad4e0633f807700f6081c1d5922aa6ff156c82c537d8eee0fdc22c48bb8c3222ec45e83f700ee186445d88bd00fa11643b987710bc21764430537b87ee179a9bcc2cf04714dde0f58236a50f0d549b750dda50e183a051c355049203e401a80a32122029c05090dd0455028e01a82490de6) (ReplayFast.packedGroup 6 0x514ca905565a92a24a2aadc17926e53d6e31995630ca53c0e1ce8ad09527154c5494dcd815e02e4a2a4dc9810a556a6decdbd1eb637341478f0a9b7b36f414582931b9136f66de828d1e052b9e1da8ae6861b03241865563859a0b443075561859a0a1aa4cc0b32931557e0d78144a1f7031487d430d816e0c32aaec1af020e050aaadc3e1005d55661d5839f15f5555e0648286aaab03e409c55538a02554633a83489797154c5e554f1816653c2aa7d45312b5553624d903282ab05540c581ab0221552e190903a9b3f0c846cf5549871a249a81dd03b06bd54f68e291bd0ca954c632b953d0ca12ea65d49530aa6b0f7caa14a99aa6a2a6454d45a98aa616a27aecf6b1e1e0a2c7ae510f9f9a443c7ea50578d42415aaa3c6130c660a1aaa2c11b005d550e1928327005d54ee195953aaa1b0184a8655418a3a19daa9fd50b257154f624984c0aa770cb4017553989221302670cd2f0a1e3382a9bcced0a1e356aa9ac3b507722a9aa99c2d7046954c660283b9177531ce2c38c72aa5f1304329552d8e4626a2a95c54d0a8e2dc2a94c4cf0b1a41a2a93c57b1fca00bc08e84fc983b51b41bc8c1ca5ab025496a48d791ae1a84a92c67506c130ce2a5896097430ecc5d04beb97d62f4a60ecc1d184615346194c1d8aa23072a91c9630b1a2582767c3c3078a3b3aa58d4b113aa16344e554898a9a5222853c96d214e26a2a90c37d1245547e4d4898306e224eaa8ec37306fa2492a8dcbf707722eb25d4c3b507662ea2a8ccd3728ae248aa89c69f2a25545e2bb9178aa2b040c0828676aa270cb41b055118afa47726d2c1e51b49543e1d992c8a0bb161482e550d80be0d7a937c61b2a05306e4cd854313391c8e60d854513390a5e3ea872324de0a5aa85c551128d54262a58551137553ce01194f2a947528c5b855078aa2152c58b4c1b8a96306aa82c9c70a86274a740c5a30b9933967408ce5085239f2a15c98306da24ea299c539237214ca83bd42b20ed540e2bb86b8aa0305e41cb54ff8d261a4463f54fd8cde4162a7dcb15040e2dbaa7cc3df083553de13790af04d52b062658ac0a9eb53341a352e189ae4b841f854f3802a04bca2c4b6b87ee2daaa45d48b0fd152b6a56829a8f1b1eec3c650ef8d26163426790ef0d7953c605b85a2a9df12e425980caa9db15ec27e54eb8a922732a74c97d06de259aa73c36f170953963a7843ca9c7412457154e186ea25eaa6fc3fd0a015376028840529b700b410d54d9a072144a330c6610ad5533e08994cea43719ec1d5921aa9af13349cac7db0f264e542b554d5826a0d7aa69c2bd01be4222a68c5d920ea3fbc2f154cf87e6140aa66c20d042a00baa65caaf06e62a7a5e3cbc718312ec62c289dc967f2ec41bc8b3e97632ec45af4bc7978e2dba5f1cbe31715532610a834aa98f18747fa52dfa5be1efa9b5c62526d5531633d90cca86b155c3584b61a86a2d82a61c14d031548762a6921ca98316144b147658eca1ec292bd2570d8152fe2a093caa87315f4a1c54bd96c60e9c56f54bb840e4deaa5cc2590d5952de02691368cb7196c2b554498af65122a5ac3f3205131c62c2858718e152ce11d8268a96316142c389c8a8af515c1b58377124952be1d283ab161552b639387b2a957080c4914291852218f2a54c8850c7d4876256921ca94f03a40c8538d895a240c9c6548786d625da614c36b12f12c9661483a7164951dea439476a94b0f8c20254a386d62f22a50d1cb083d527e9d085e69f630fd47d98fb1089e3772a4ec4a908a9526e023812ea933031c260549786fa2a72a4ac37512e1524e0858146a923135c33b548f878a434aa46c1130fd5522e3c8856aa913151c4dd521f8a9a487c822505d87ea129c2a6905d2681521e3ca877f268152162c3938aa9070fd4959548185c218f2a3fc6250c7951f61668394a8f70fd48225289a88e4a2483a54798fc21eec2f65477899a15aaa3ac18b031e038c04d5139803244e2a39c65b256550c6a188b69074e2b92a38c32f07292fae2a68beaa8df453c8014c1d8aa63072a36cb73172215345bd4b738aa615445b94bcb8aa22f2aa29c37906f624a295cc9e50a9a271a853c3771275428ea2990a298f701fc04280af017a4ae2632c3310729315e62b854d214d315e62b855118f5315e62b854b18c951ae04083968edb0b1c3b64c7b8a8631eaa34c14506bd519e1918125069151962a3896096fb161c2c28b7c95132a241d38a78a8c725942a48960a8c30e5c1cc80830661517e04080830731517605780b903b6392a7cdc331005e05641cb45a98a96272a2d3c5a71f3616b476c45a78b52169c76a545b9dae3e642d58f9e86630cbc198802ea8b3020403f818ea8af25c41b68928a8ab076c0c65453a8a60f04a15836b1305514ea1589a8a8a3062c0c780e303b5513e4bd836b134150d61d29434a89b0dbc4bd43d583960f52a25c62520995126268855709f5511e312863aa88b127420f54438aa6486a9bec4cd26f9510677d88851fc5397e789850f1cbd50fe2088d24a4c71fa434886250b0e498a9d2c4d1274950f615f9088a877050c29e4fb59f6a3f0c2128d62a87318748bc543787562c32a1ac3ab16114e962ab93a4a8670eac50d5431874a0eac588542f808e039404b4c2b8b1a161463d4be397c630aa049c57901252d965b283a715c1)) (q (ReplayFast.packedGroup 6 0x195a6d6c1691b59368e6d18e04a36702bc8d9546b865251aa966c0bd0176021404192ccac9f13442aa8538a477020c040923a866700b40158332ac9b187c8bc564b84fe22ecb24c2b301ca0262b23c211055d59168169235009a589ab21d2af0cce183ab20c3af0d913fbe7f785e4a157268c1bc89669963255c4ba81151215326e65890ab00e6326ab1fc37b125d42ae12790aaac7b0fe44b35103a2060bb28c2c051230a101a471c45b11c6179ab1dc20315ad58e62a8895eac6f0dec499563586f624d2441c33d067e220ab19c1cf0b9d58c613f9268ac5f154c4df5093a1261782532c3ad14c958b60d19554ac5725b410389eaac53258448981151375421e06f9086ac4f09fc142821aac4b15e4acf5623ab6e4de4328562183524452b0fc2fb0569473634191ccac3b147c20b561b8cf6409a78dcd0f08563c6a8bec01922f95866023809eac2f0c941a35615a89a2592b09c42f1ee9415e82b802eac23093c12894a9a952179a9e9c3f527a5583e0d88396ac1b015402b805b19cd582e0ce819519b5582635b818cabd3579c12695e8a62f161498b56078aee0572ab9c6b7056100fe01f9572ac0b38042b985552c07013c27d50559e66132c82a56018cfa19fc4af55ff8af61402afec6250d2241328e3c4b7238d57ee04182d521cd57e6487891f06e6242a6cdc16b02ca366aafbc66d2a491e4660083b9176d1af6247841c8cb716147f387910cb61af2afac5790a053a8e2f986b29c2f173407885ce9b6319f43644da19b4205a40b28db09b4336840b58ea29c0b38146c04dff9bfe35da704cd871c12059c70b4e0d9c06059c7084e059c26059c7024dff9bfe059c7064aef9afe108c6c04acf959e2d0c1008aee959f08141018aceabcf00dcaf355f38d064942af8c029025157be0138404abdb07e414355eb87ca1012af4d10305c9579e1268066abcb1c240e155e381e6130aaf0c0b3018e130aaefc10b0295575e00b95d6abbb0dbc4b555db83660522843c2bf210e23e238fc1e305161c7aaeccd7b1aea1c746bc55d78056101288ec197223a4242aeac07b05720a2c8444e5b86a2396aad4c3552b51574e0768072aba3186ca8b55cf96fa2592a2dc5a728b557360f982d30465572e07f806b02855146a2881ab0315557e083955eab930cfc0b58908ab8f010409755c581d2076a8cac149028e02cc8ca55c3843244dc110c321009a0d22006c00d00220882ae0c99d037a244aadfc48b08fe16baaded0eb04d156ee30f82ae8b1318a42c486bcab7303fc0a355b785ae08e25adcb5b17560de459c4b5b86e60dbc5ad55b580a2087a9f2d3e5068d56ce1918676a65b132c2a2932d09c5433633d90710cb24332ad8c1250fd556be0ff91baab4719d43378536aa0f541c4aa559f8c3245e2a69c6251142497a442c63b110a17828c7c3512b260e068c78380a8c319bc1a3542987f215448bbd4290bcd06fe31281bf24bd43f692d83511cf5394672885eaa0e718c43074fdf88fa069ca694ed184460d8275fc7bb0ffd3a5e17c88ba877b069c1de8e549cf74b24868925e9cab037c23e90889bf701446e44ded80be5184083802e8ddb06a40ad46e7a0f208da08cc6ed0dce0462460c08305a6032a0fdc28703f61832445c1a522ed143607685bf2a71079e7688ecd0a1e3952051c77d0ebd000e05180030d4a158a051c1e710a1000e06180bf0b42214400180a303cf568c43540a39086017c03180610a92567c4458fc71eaa3a5c6fd94d90145000e4218e7b06ce030c05f85a110d6007400995af10320d9c460801d002604a434988510a9201847aa805f1d2e018c7e3850d20e6222c0f3819706f20dec87a800321f9079e34988510a9201847aa805f1d2e018c7e3850d20e6222c777817903023afc6f680cf109215243498fdf0b6212043ce8fe703ce1b041bd908eab5f058c09455ad86e62082ad5c58710a147ee307827323f5569e21d860cab335664ad386a52a1a1a8aacec14f21f153662f48fe8a0e75674839835529b156a61a98f38ab4f21acacc95a590a2568eacf8366ab4310947db4e7bab3e2142731c06300c2017c73d8e630bd239caacfc58710855676030805f1cd70d4c1a88e6aab331a74acc886aab3704542745599ab322062a6bc58529ad5666350836f10414c3e350930eab2f49642f75595a40609fca1252038c36480aac5c7eb0439496e348925a91f30afc47c48e786aa239aa88c69d2b15505604a9510943f505450f53b98cfe4ee28f4c0ff0ef147660cc91e88eb30b448ec446f80ae1d62236c46f0d6e11b2ac9c35126d156460cb9554ab1f19ec36442f185fe0bc4065558d809e410c095558b8ab21ac2ac4c211068d561e1938348a1cf03c4873558587461b22ac1c1bd0b611fde3fb8caaab03257c1bd892ca0bf161482f4dcd810201fc6e6557f80fe0214239557d834235a2abdc13f0a7255e6aa68536a0af54ec82b55778cda19bc088557586f22072ab9c0e101353b3e7678f6b07963b5aab8c55310a955be339866b06c553fe34494feaadb073c8f2556b899a139aab4c3b312dd2fae24684c097972f2c5f55567860e54c40e5910aa6b302d49ac528383520582643c191031a04049414c73809e04ba615cc2b18e6321aaa7c4d707e152463509490a8a73c946b482431ead429ea2990a6aa43161c8355453aa9e) (q (ReplayFast.packedGroup 6 0x11f414483111b1a19146c253fb827606ac6b981b31b1235f487b8193028224bc1e2858703854ab606280371aea46660f58234827735bcb4c91b11ade43dc0c980c5196e4ab406a91992d3604ec81786d300ce00dc6c592a51ae94ab6b4b8d731afa06a46b890f703ea07ccaa48d78a33332dc87b80d5255a3634b4b81eb03e635d46bc803700ce1b543638d7d21764662956ccb72c3a4ab401b96891ae94ab687b91b101aa064c9fd806700124ab29fdc05521ee064c06a93fb21095a6e65b90f7018a361c2848d89036206b46b88d731b16035495291b1228e00dc6ba50f7a1ee08f4b4cc0b300e543de0628cb71b164a9487b5697818a08d2aa4c39b2a9146666c591991af55a562b98500ac3b122424584851b023624b0e8d82914f1b3c37588a6a3630d4c6be5199816646c49579198a16b42d403d92af1af15a266c580c5254959e68918d7ca7f70b2c6be46d98db235fa89dd0a5196d43de1278d74a17b03bc89d4c9d88523602414c59d0c5310bc6bf45c384be362a113c35303c2090416382270e2a436c81786df001242421c2c3531add07062e185a080df1aec6c640439b1601bc6c080431af901be074806f1aee097c93c801b214901be074806f1b1a46f406fc01b203501be07490111aea4d7c11e8d7d2b261c5439f902f04ce35ec1e18351038235bc06f806f1b0d070607490111aea4d7c11e8d7d2b26436c39682671af60f0c47c8d85091e06acb2381c080df35f40d183850a9604ea021c06f1aee010c9af450da6de35d21c5d6671b090b9e9258d8281bf068c15e83c301be32dc06b800504a235dc85e874d0d8e0efc17282ed07120a2431b856d1af201ec36184770c52363416b863481bf03a4286901b1b12006c35d91bd1b19010e07490111aea08f4ac990db0e5a1c5481787112192099c6bd83c306a20b1c0f080431b1a037c6bc808305aa0b9c06381a903564fecb448d7085cf0b5404180e900ba57ec6c296790195037e02180e9202235d464e828b21ee0b9c172838b01be32b2007c1a300ae0d6400586df21ae436c007822c801700240058828ad270adc1678d771afa07941ac92e5845a1bc497256918c6e18e42628d84845306646be41e383c60b041218228ad1f10a46c24529993e11e423d847d1b0636046c48529082d5a360a18d6ead1735ccb339284ad134b946b75687800a35da943c50505925a1c6c59153250e35d2b43c715205e0d5409d5279a4f240cab42c05d01d6032ab41c429085636142df8d86858701ec16186dea4f70f8c93d514580c2327caf380671aea00c40f58039005e0f8c6bf450da2a235fc2e092731b0203a48a2850d08423612286c50d202a50e4680567b80b611e403e80dd0842109cb3e8d7f1b0e362403a8d7b2cfe5a0436f90db2cf55a060c98197032a35bc6b88521020e0512b3dd2731b0240f46ba967b2ce74bdcb39567b847a097cb3d567d80fa362c2108d7f00ea35ecb3f96671ae6037423d805b03361b8c846967cacff0adc15c82bb1af235dc0f9825f046959f62108d7f1b160114038903d047a097c6ba967b9aee564c6be5679816e59d6210934b1afd1d6e1e581c2876f02dc016903280df010c6c680e905ae097c0374043876e010c6bd43b784ce4d7a021c0e900863fec85283b71b09010e074934b1afe59d40218d75047e35dc12f8072847f08fc1ec85e90eb6423497e5677a60a35eab3ac5052cea59e46b756758a1e59dc6c49305092235ecb3a8d84acf303a40d58145002e3fec8528d85076e099c6bd56778a0a142c2878d87115636229fdc0e900ba44ec0658d6f035a4feab3acd8b076e4d7ab33c429084232dc8a88d7e876f599c175c429196d09de15c807b04ee0a2c864872b0dba0edc1755673884235fab38d0a91ae159be0c9819b032e36246b784910b7e14842d0566d847e091c6c58d75196e59ac8a98d84acd7362c214903d196d117622e8d7eacd3239c6b75111a22235bab33c2bf0c7208f406f825f04ca35dc6ba85e925fa108486d8d7f0e5a454417683cb1ae50f662f483d90912104ab23c52d22471aec6c44d61a24614f26a6cd611a9a10a47d94d61884210946b052b9a57258be2a8962ea0f30d1c3f58e29809a04aa713c61f05fa591a5a4d66107420e9c5a44ba39c3a389c1458e2895cf2b9c5da83b917fd2b9e1da83b317451e463c883b507662e9228dc5230a3619da295cae715d20ee457a45298a5214ac83c535184724d4413856658a6219dab31c947120e045449e5661874a0eac1cf8af4acbf15f42354a5394a626141d28958a51b26e44ae83791331390e9468e3288a3597c72184511b09597e229844d1b05597624e9533005a107a9b6d36d1929596e24586daacb30114852565785fa0c0c039523f875248fa79ecf01049e348a735ce6b1e7955a6ab48970acab24cc49481bd12093bb635986171dda3f5c2cc5253a4a64d02776c5b922f13af621484211aa103f675e8f9d1d263bb407e8deaa8b30064016840682e306f40b848b5860e09c244dc12528b1226644d88b507422262a2cc57b28b1594e04280832325594625585b69c13132c2a284e29b5336a4704489b873e0eac44d5575aaea20d2909d21302e13a760a283629c3701fc04191609c170a3c1468e1a9bfb18847fa42ada4760ab418f4df39be637f26d5cdab1d3a05a47054e05a67a) (ReplayFast.packedGroup 6 0x35c40cf8d7c8a6314b47fb452fa1aa3612085c10b1af90d762158d8682a711dc24e849f093236046c481531b05042e1ae8d7700b2041c6b88079250e067c37088ed021611dc24e849f09321b946c08d891b061d3c0a9c56707ba10fa085c02b0dc2054c47681071ae20d746bb81090216008c00e81370196448c02c8137193e14bc33b86091b4914be29785a282a71b8447681071ae201e4943819f06ba35dc02c802b0212042c011801d026e032c89186e50e9e1cbc37b80f7193e36249568d830ace054c1c68d790c1219dc21f83dd1b0214c4a2252ad9ae201643058da59b4a35e2891cc9f2246362424384831b02360ca2286072cc9448e09b8c9f2246360423d8d85255a12046c152ad8c6a12f430386770a5e1682891c52d28891cbe37088ed020e35c40cf835d1aee016403c9287005602b48918d890e5e11ec23c8d811b0614b420b472f80561b840838d71033e01e4943835d1aee016447680ad0046007409b84770196448c6c4872f1b0a4a1489680ed1ae635ec65b83c7048e0bb431b8634a247121c8de8d8091db00740118137019a06bc06584931b091b8600e8023026e363437080cd035e587406546e19b1a041c6b8819f06ba35dc02c8079250e23b437186df211a1d5c89185052c8e36042f4841300221b82891d12306ba35dc02c81071ae201e4943819f11da1b8c846802b232236042f4835126c64dbcb3682491aea35ec81fd013196d23b60848107091612242428d891b02360c81f841686bb35f400e8023026e0d7406681af0196361424984912bd10d7601482352a92360402d81071ae24ab46be819f0212042c64f835d0cee0d3c03c928711da3634b2d8d8508f61b8c3a69671078a59d6b338d72ace3455c3048d78acb7041c6b892ad069e35f4aa48d81005208d44768d8d027e0074011813721ce124c6b980cb078a03cc1e7927691db08f402d819f00f24a1c00e8023005204dc24486e30e9a1b1caf28d852c3a032c94280f31ae635ec47683c523d60a248ab8389050e35e2b0ecd850922448aaf2c5c305d555269568d7d027e00aca22841f1b1a126c89153699b1609646ba5287a50e0adc014823521c235ec972c2bd1af94ab6014823aa1ab36246c1842921a94a1e6bb91b5858e35f286ad67d196d07de86a8c9f03ea07dc28d8d87005a006481980b7086632dc12f90a4a1ab00b420d508f8592143c2f492e49fff068c3688057035e0b0c6bc86cf00121b6c16382bd1aee35ec87092ae95df00dc479d2a91ae922a602c81e500f606bc1248351211e446c6b890db11e60b0c6c481a31ade041c87f87178866361a286c3bf1b02010c6b9849101da14346c396810b7e13146c591530c9a35d46bd824b008635cc3268d7b01b619046c682bf0912454c6ba863701da016c02e81370e2e35dc4608d7900f60a2c86a47178c9a35ec3208d8d057e454c6ba80ed115114366c583bf1b021c5c6bd80750a191c5e8a98d7501da12441df8d81008635cc06d967f0e2e3ffc11e825f1aee0f2c4548d8d0c8235f426281992b261694af287149153010c6b983cb03c2036c97d871521b61c2439682ed2d2216946be819903851c5e1df8aee8a1b108c6bf43bfaa9a006c7fd83df1afe3614939842d1b0d0ae684692ce8277010c6b98d6f032e4a1a09bc137196e04ec6c080c70166406c0d9c01b206504de09b8d85027636040638828801f003c6be41af81b2037415c413b826e361417581371b0a02ccb3a41379b160efc65b80431ae604ec6bb8c9f035e35ec15d80db026d06be06380b3018a099c3268311098a3facaf04137827635dc09b8d8904ea22a403c80091ae206bc6b78d7d0e2e0d642864137826e06cc6b74137836235c46be813b1aee0d6409b850d8de204ec6bb83bf196e454c28648a9877e32dc8a98d75027635dc02c81930dc6423409d8d771afa0d449b74227844e35f238bc13b1aee064c8da43bf9afa362c09d8d770326031c05982c7077e35bc0d781b3035635c46c48d7300f2035438b8d7b0c9a0f1445487030386169426248a9827635dc02c819311511c5e1df8d6f035635cc06a81af1ae201e40d98d891b1604ec6bb8193018e02cc12383c7255a070c2d284c5027635dc1638059032618dc32087171b1a596c39452ad877e35bc0d58d7301aa06bc6b880790366362409d8d77058e01640c98703115309d436d43bf827635dc1ac82c7032622a41df8d7301aa0012454c13b1aee1bcc8468249027635dc1ac8d8b0326031475293692236035c6ba8d791af60a7445442e78c8a131213ac48709060b9c6c0413b827609d4956510d818e02cc262427584ea43de06d80d7057335cc0218cb684eb09d41e18d7c84eb04ec13a872d0da255242e18cb684eb09d409d90f727f635d47f08d7905724432af4c06f1b11552609d8d8b04ba09646bd8d7501ae579a13ac13b04ea4fee12c8d8a84eb04ec6ba8275255b35ec870c25d1b1542ee6bf90011b010efe0d581a9077d09d613a8cb7006e0d3c87b819301ae019c367874903be35f21dfd6711add077e06b83c3057a57a41df82890516077a13ac5c30275077e6bc83890ad904ee09d9699196d04ee956813b035635cc06a8055036636240d78d711afa43dc0c980b3018a019c36786d30daa1b4487087090d8e4fec11995cd03be07ac6bc8d7521760b0c13a8d7b0916))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c1688d771af635f428687c7196d002e0888d71002235bc94380f7003a008c09b800b1b12067400780a11b1a0e3424f80cb00de361494291411ae64cec6bd406f801e002c6c480a11b1a0e34037819d002235bc94380f7027a35cc0cb90b08143002c6c4800f022235c420c8d81002e00740508d7b22823614085823d085244f465b413d8832599c6c0410b801e002c6c4801d022235c40508d7b2282361420c8d81021635dc2f4806f033a00446b79287001a065cb3a40a1883236040858d770bd2002c6c4800f00de06740088d6f250e0074011966d001a065c0f08d72801f06740858d77083236040088d6f250e02840cf800f1b190286064819d021635dc20c8d81002235bc07b80a1035e43dc6c28d7b0a620b44166813d1b1a35e437985e90571067e0ce810b1aee00446b7928701ee0b546be8d7903460d64890400f8bd2003a0cec00b1b1210646c080111ade04dc282850b1b0e06740d7806f1b0a032499f419d883236040088d6f0a16361c282800b1b120074011819d032e35cc0cf81e1a0620e2a0cfc0c9115506760088d6f021635dc1aa80111ade141494380f7033a36341c686c4833b06740858d77001636240888d71083236040088d6f00ae4a1c00e85e9033e1b7c3f990db2cda08b46bd81e1228235d46c28429207d067e0058d89003a008c09b807d1b06125c388419d8016362409b80c90b45042e0058d8902160b4c6bc807b250e0b3c6bd90f7002235bc02b8d7d03461b6c38180c901ee04dc0ce8d73078e42c40d18505222e166a0cec10b002235bc064800b1b1210646c0819d0a0a142c4558d86833b042c1678d7b21ee00446b78d7d03460b4c6bc807b09b1042e0858cb70052170c11a410b88323604214800b1b1201bc20c8d81002235bc00e8023026e361481884911ae6032c0cb80ed196e042c282850b267e361a085c4191b0200446b7928701ee42c403e84251b063fe46bf406f803a008c09b80cd035e032c2488d848017002c6bb80290dea35f420c8d8101ee00446b7810b034a143c94390d7071a01ba005c6e1033a35ec20c8d810a5e36342f4819f002235bc0d2850f250e03dc37b800b21ad067e20c8d81002235bc07b82cd1af235f41ac819f111514be1c6819d1af60b4447680111ade069420c8d810a1e136694380f7216106760088d6f034a10646c0850f250e03dc87b819d1b1a42c41c6c07b00fa35e43058d82833b43dc0088d6f034a10646c0850f250e054e2f4966d001905460d28004801b47b40068412822335f408881511af504461c68d8d022235dc0088d6f033a4a1c011813705a223b40a99685000a32da0a9c38d1b1a10646c08499093e124c297415182a243dc1c68d8d022235dc0088d6f033a01e420c8d8100ae4a1c00e8023026e136436e87e50ece14142878d8902a61c46a7880ca89b310646c080111ade0074011813708ee11ec0658d8501da4a1465b87c71ae5054687b838d1b1a04446bb8011029a55dc6b784191b0204dc06482d51afa35e41ac8151090e11ec6c48d850b46439426c90de871b04446bb80111ade0e346bd90f70e210e3638f80c9083236040888d770bd200446b78137059a35e46be81e52d260d6484785050a160e346c48d87035e4cfc6c2471f883236040888d770bd200446b7871f06aa1bda38fc0111ade04446bb871186aa0e3620c8d8109120e3237bc4191b0200446b780f7003a008c09b80cd035e032c6c28491091a36243eb8d82822300a408886f5a1ee35ec16790e1046904460a68111002235bc37a82d3059e35e46be8d7b06a6054237ac079002235bc0ce928700ae053408880ad205e10646c080f7005204dc11d8235069e579486b888b1b0a14142858d891b0e124499f411188323604008801d004600a409b84770912121c6c68d8905ae08ec065832d02221364a78438d802235bc0ce8079250e03dc3624151883236040088d6f00f2067407b928721ae142c6c3850f1b12015c371874d0dba1bd40a8838d22ae058c8ec83c1228635ca20cc419021635f2378c48f1b091b8600883551add159e1248d768a6300446b78023026e03cc6be911306b235da28fc3551aed106620c849b1b1200446b78477034a123c6c281af01ee4a1c24a8d8300fa1b121c2cd890a3e1c5a0cfc6f1259d042e1c28011821600446c682d11af60b5c6bb82451afa0b546bc91ad021600446c682d71aee041c6b88d7d05aa35e41c681e5250e067c38840118a621c4408580111af60b3c6bb8d7d059a35e42b38d8106a21f7a298c1071ae2042c0088d7b1afa0b346bc838d059e35dc0f29287033f432413c40118022159c6c04011802235dc2988cb704a2041c6b8810b1afa0b4c6bc838d033e0f0c87b871f26d1067e0838d71021600446bb8d7d05a635e41c6819f00f214c465b805509120424128839b05b60f0c8438aa70d7636141e78ffd1b1114c60838d71021600446bb8d7d05a635e41c68109073602d400b91af1afa010c6b983c721ee0b6c38f8d7504ae0f3c5534011821602d400b8011047a091c89d4011a1ee14c46c4848b033e01640838d7100f24a1c36f87570dc6423409b85671b0217a497d87f300220d3c20985050291159e08580c9083114c6015856708fe12246c285311b01159e87b8d7d033e041c6b880790216032401591871b0217a49b1419f820e) (ReplayFast.packedGroup 6 0x4dc0a2852d04ea3622003c00b026e001c0548110800f002c09b8007069e5a3400380110a3d001e0088d77044e36140378043196e054412382bb04561c3c36787190eba054c87b842b1b0e002c09b8067000e59bc2098d730a0a05146b781a51b1212444554153801604dc088c1112336054a037c5e900dd054e0a98481090e360c0cf8d8882a7089c6c28151002235dc15d90f702a601be0378d8c833f089c6c28491008632dc212968308ba1302088c151002235dc02181108023010c65b819f1b0a32740cf8d85002203241c641af857236220cfcd8b00220b4c6bc807b1afa0b5c6c682b702a2010c65b8c9f033e360488f91c524960fac6c18485035e09649bb834f29220d6c6b781a30d8506be6bc90f7008632dc6ba824d07861c720cfc0111afa0b4c0a890f705b6067c11e8259078657620cfc01105a635e416b8d8d035e12246be80c902a243dc16d8043196e01540cf81e31aea576413b83c70c6e13620f1c1eb00a2562c9bb41af8086143465b419f8086094465b401180c204dc0cf8d85216e360c0d780111b0106be0cf8d8500c204dc24780cb004e4712008c19f1b0a018409b843b0022362424888c1035e12440218cb72d0613120d7c06f1b16191c3084011833e361403780111b19067e6c5822d02a2010c65b800b026e0ae46c4847d033e36340fb82bf047610cc1a783891b0e492c6c1807d0d860e2a0cfc137093a0baa0a8cd7b033e09e46c281511aee0b3c1614151808632dc12482791b0a35ec0cf8063008632dc09b81511aea06bc6bc82c503c6360c04280cb05a236346be847f1151078e0a88d75035e35e413c8d85008632dc23c81e2858b09e46c28043196e11dc0f1c8a91af906be13c8d851af6362c0218cb7114618a20a8c2791b0a35ec0cf806302a2010c65b8137035e1b3c38781e325fa35e46c6849d223106be0218cb7035e441a13ccd7b026e362c0cf848f0a3a35dc6c5864d033e123c0378d8d026e018c88c8d79058a0294456844b02a207942948d7d08c2118c6c18d7f090a0f6c21e87690ed6436c39092cf077209e20cfcd8b1b02067c237864d098602940218cb70a52118c2864529993e1ae2293c4c3014a406228ec25d059e394a286c4251afd13666b98043196e10ac26285cb1b0d11be1168d8487b315cc200419f9b02010c65b968f0192030c05e813700de44b4b3c8d8c82a3010c65b819f1aee05446c083bf8bd23634037968e82a3362c0a88d850c9a123c35e84c51c9a17d20a8c043196e067c6bb81af071a126c24e8d891b1a0b242178d7f07be106c2198d870a4a05446b7438d808620a465b438ba5fe35ba176c70d0da90bae03180cb004e40ca0cfcd8b04ba067c8938d84833f362c12e8137059e394c0cf822d9b02089e02182ea833f0b3c16186f08087010c6c5410b845a056a021c0431ae6067c6b78057032e042c6c281af044e08f4133825f04ca35ec6bb8d752cfe0f2c1aa936f0e2a436c846902f0e121cb484884d905da002425286e2844f089c6c6838b1b0246f400d80708717042cb398d84844f089c6bd83bf1b02042c6c2838d1aee59b41c543bf8216361423f82271af659fc0d780431ae6067c6b7819700ae0f2c1df8d890b56136438587030d8e1b6c47c807b001209146bc911d1aee0d3cae6422781d601ca085d67700de36340cf8d6f008635cc2868d890916454c6ba819700ae43dc1ec810b04be089c6bb410b80de36340cf80ed214a006c7fb927902150f66b3f90f700de36340cf8d6f008635cc2868d890916065c6c08ffb0a1e0064022846f1afe0f646bb825f216a0d3c11b419f833e36140378d8d0a1a59e226cd0f70eb5067e0218d730452067cb3b4419801604dc0a2419f833e59fc0218d73083236041e58d73035e12840058137028a14942968d890ba611f4429884f213510660218d732cf6360c00584211afe01740228dc908f6016c0d78137193e0f2c2138d87207a4bdc0a28d75047a149c28e95d503f235e20cfc0431ae6002c2d585ad033d0e2e6c080431ae60e346bb966b0bd235d497e90db0e5a0e2a1c6c5c32ce50e2e1e588f88713069c6be42c39b1609740fb8234857349cc38b428b849e23ca116c38923d507869548d75006e03bc6b980f31b0a015406680b50452093c6c5806704ba1b4411a92af0a5235e41618d7c833f361c87f8d88833b35bc0d19110827710ac21890ba821704ec6bb40a1a4961832037c06f1b1602842498641016a18d2050cd7b0c82124c0508d87021618d209ec4930c69042e87b82b705aa0b5c6be8d791aee0d441e182452236436c39682e5051635d48a98cb7086210ac6bf916d1b0102863208493098a130c6bd90f7026e16fc2e58d891ae609d40cd83cb021635dc02c8245027a028416a8d7d1af20d4484b82c281430284065413d80ba017c088d669196d042e6bd90f7026e018416b8e531182096411e95d8814b130c2ba84c4814321e42ad85f480df362c24986412019004635d8d7c801f32dc05280a9015600440378137001e0b44896406f8016009400a8027010a360c24092f31b0100460309686801f35cc65b8d7b001e11dc09b801123e218d2008c477026e167a007c2d71aee1f1c6be400b826e008c00e802b002235bc20c8d81022235c400584770912121c240847b1b1a36246c18d8508923ff444e8d7329de)) (q (ReplayFast.packedGroup 6 0x4ca40d741c1835a07023a6c67d242d1d262ad84fc8e3b1c7499a4745abbe1c1427e4737829e522a399c621239915ae26692c10ad6044ca61472f87861f12396c1f708091ca62bb96328db31b6492747218cf617649e8471f8996520a38ed3a10bc11c661d787ee8e2f15d49f947158bb217aa388c55127a506760ce8fc08e1f385c26185cc8e1b3f841ca470b840e497a381c5e30e6e1b42173c49305cd1bde0cd81990fed1bd61d780891fda0a6a379c5d927161bc675f8d248dc7184c30682d50c691b8696f863a8217189408546dda9124a544df46db8af213ea2b3c4f70acd1b662e6946f0b9d0cce19991ca8a7314e407f85328dab0a140fe46d1863a0e7c1a141538652054c98046cfa9fa0d1a363c55b0d651b1630c8ff48d871e9c6924667840e1eac39994028ccb0ecc8764663a29a464a330c37112b5148629095da8c7310447e646298bb21a5c33145e98ff61d143c98661071d170e2e18a0b073a28222e1c3a7074229122d0c0632a69167633e9242889f352c2278d488b23365c73f45298a3a14a455c4567809e4eac2034531803200a4095452f816a4fd2296c1971ec514a61fa8ab48a3f013c8cb451d87f22ad2286c91b138604544b444d981c6027224ac0d726ba0f2c8814489831a011c0c544879fa63eec2178d68890b04149d744838b2e174c247853a88ff186c8bc447d8746484a23cc10102b911be08081a902b91176023809888b3472c20d443d97422eba1dfc3bf095a129c62343bf877e321220cc6170c360c4a1dfc4ad09522db45898c4b189a0e3610394d287173cf412482411a290e263329018870b00b414382d526ad0d76014801704350d6ea5685e28567186c13f82b285a712ac31d42c58c3a1642161c61f0426506215ccb8515222b6c7508b86820f4c040838362851718cc8ce4279aa860d2a13bc3ff2689088611091ba84eb0c841a39231042e04fc01742478cf24af2116c621056908ae19091bb0fd60f441b0804d255508a62b985d4844f12a465641f78056006c09441f3810a125c94c41e398de161c64141e198e232120efc37b12d5070681b85a0835f19b433a8362834710442f8419f834e39520cecd4d085e355a0a9c6810d3e4c7c83393f706c60f4433395412abd054612e83d0827758841e8413799424e4a088c61f0c42130a085c5d91109033630b95eb0c1902ae079901481530ebc22c40a7875e48aa03dc3a116a101be1d3958e8087186c13f86128023085c093834a801f188496a400d868e0d340818047030e02642bc812a801755a41da83b91309002616886450625001e31a84990c2500060068d6f236200040048d7a800335f400380f31b0a003c6bb800b001a35bc0218cb7000202ac05380cd15de019c3678fff2635003e8da80008017010c65b85670002010c65b8d7d057a0a2c6bd4009a5ca000600380010012003c94240098002010c008800701ea00246c1800b015100260068d6f0086121424180088023000400380f31b0a003e0058d81008632dc23e81ae801700346b78007008611ec24484871b0a4a14004cd8d001e3622000c007016e010c65b80011af603cc0378d848003002c0218cb70002093412381111aea07ac6bb4001800e03340218cb7001a35bc6be81a300023a946bb40018016010c65b8001006e35d40f58007016a4fec1194001801a35bc6be81a3008632dc02a8007019a42140058d7d001a35bc03d8001001235e40088d7503da0444453810a8223001c05a8043196e08f412382331aed042e00380cd0086019c65b40119afa010c65b8009001a35bc0d18007019a0d4c09b400b9afa00446bb813b021635fc005807b1af207cc03e8d83000e02c46fd8d7500120d3c0068d6f034603340218cb7022235ec09bd091212a579a085c007008632dc0858d7b01e610bc6c2410b827601e46b88009069e00346b781a3000e010c65b800b026e05449428d73078e424487a86f302c61d340854151808610bc65b413b801a35bc0d18043196e0d3c08886c31af50446003804303c232da037c42f1afe10a42ce8d8080230034111835e801b001c00680f31b0a10640218cb70866361c2928c9c801b10640068d810a4a361c0218cb7086604ec6c2400d808632dc6bd80111aee1064282800d1b1214841ae400d8576010c65b8247000e121c006819b2d15003600380cd008632dc1df800c802335ec20c8007019a02bc0218cb7001604dc0a186a106b6094400886cf228900460088d811af6362c3a481370016050c6be8007016a4a946ba8043196e0d3c00381df04525a2a008c1370016050c1ad84190d42001c05b8c9f239640ca003c00b026e001c6c0801100de126c6c481a51ade04440a2406f822201bc6c280071b02010c65b842f0db10446008806f1b0a001c6c08043196e04446b781a5070904460378d85000e36040218cb70a4a1c5a008c06f1b0a010c65b8629000e36041ef80071b0240cc6be8151002235dc15d90f7008632dc02a80071b0212546c1849b1b124a84394806f1b0a12746c6863911f901be0038d8102a605440088d77057643dc0888d8300fa010c65b805500de001c6c08247200235fc01c908482a735f424781370346069c0cc8d6f1b1235cc29681c08223001c054d24b1b0101be0a880111aee0aec87b8043196e091c037819d1af901be0038d810016) (q (ReplayFast.packedGroup 6 0xb6c4328e8b0aa618fc9cb87c29007200c2b291430186030488d83071d52018c02e913c90071c6491080c08e3321ac88d80c1210a1c6498788210d1e450c17c881310060ebc031805d228207fc1318859285220f48a288510aaa15cc6b987bd199648928a2c5532199450688d80c1210a1c6498788210d1e450c183886500c6017c00e8013069a0d1c095866f2242593c2c0904910a142168a0886a8e33018402f835f10d6200c8a290850fba450c060911b05f2204c33c8718a2cf02fc05885cb03a9446e88d880aa2b718642ba9224a2af17649ec51458a96210a8a1c3d1018145068a0806100be0d7c410514186de206289ed307033944ee983913380c601749858e3b1c66109466a50d7a1ae018402e8f2f049234c288dc86b00c2017c1af911a8ad311342b4512d824a482433a84fca253004c00f91132192086a842d0850d51449e0608013003e449c9124eff849e092477f512787ae0a9c10d512380261ae415391d2a243018c02f932ea23b0e8c39b511b86ea208288bc61d2449444e009801f0439435e030805d04a2435a888c4251dc9441e0c19204a2070d9c2c0959900064f8487bc8952625224603180610042004c3408e4d21ee0b142028859106e0fdc98c88911e851c761fc85d90e3943fe88580c0a1ef03040588061060e17cca7b457f8afe1ae287ac675266d438609295fe9fe7026c0c44f29824a3662285c50b1ced08b604a822c918b1e042ec8ff2912b018c030805f115248ca43dc1252aa257fa418c67d27990306030805f06be030441895ad10d50306a868831118a208406085f3112903060608821018618d44328831076a21ec42f4e6386aa3ca243dc0610c4a21ec73150df8bb210442f092591a4942ee00e80132a2e04aa858d5a91ce52316356869d10be231485d8820918b018c8588f950822231286bc2451a39357e6968d5f1a6543561228d06a193187c91250bb80c2017c736c35306a239b285ac5730b9942c6030805f1cf339e479f5097ab5239cc1a88e66a123142c73a508f8cf64e42846d42d15be0ebc514508794320eb457150858d1a1a3c46248e387ee238a818c8c91aca56847e24ebd80a2474a70ac60d0c260b54af64d5b87ee45da464c8c91d7a356a6f9c3af205132de1d68cb69b6b17648184d998af6140a535cd991be505a6535816902ce3852535c00102ca36d2534ca6b0b1a29a2830cee31d6e059471c4dab81024a8a6cccdab02d605946cc505781d20f5a7c9c39f15f13a3e7dd8fc908423f4a65bd59b022a32da12bc25721d139be1a98f949b2f19ec33e8c6a9b2b3f942804aa7a922415a285c50b0a1e14247c8450b9f26142c7cf4a43878a0f2c7374a0387520e8c5cd9133154d03ee07d8a0314660dd45304a0386e20df452140fb93ee280c1b989fa807700ec07d45919b2e16446ca84531d1d416e127935ca07f17540d685cca0631ebc3b187bb0bca10dc12185ee9823010c24c92028da32e443688c10a0330e8c1cf8a2ea003269c1bc896a9fff10446d14cd9aa6e35b20cbd60b19de065c66c427d8c36177413e860e9ffb3f843074ff58b7e12fa7f6c27f22c13f6e108834c9f4f456c0c84f638a8a271272cc5d9040a1792201c355080506960cd81a51cb108ce85280b5046539e61aa8e7894130e7c5044f5b86de257a75fc91d022a25aa08bc1ab07a643ea07dc0fb02d2045a754c0f309893a9633a84d309aa5334904435b874e0b74101835a9cff0fec9ea92da9ca714fc08584a1084e174c70bc5810de5369628385091ce5367e238934d08d5028e2a19045014610d26cec5d9196536362a384cf0b06459a0fec5dd03f9362e4b2854d12bd362682d923c9adf35bc3ed4d87895618fa6c2c1ef0439360e00a95ee9b0312b491f4d7f8056006c0984d7d9d52265a6bccd79225135ee1058213005d35e61d983b9146535de06792c29ae33ff46b84d75937a04544b14d7389a2493a6b8c4d12006493a6b7c77d2581355e4e3891f022a25b26aac16b11b135367f3929c994332844d14d4b934e24e41bb896a9a9312dc32b47c58f8a1dba5add24116b52f1eaeb850096b72d6c5e34d4793c6269c0de891c996f470c1a14ca1926a0ddc4b34c9fa15627aa5a8d1db073e0eb45274b418aa62d02525ca4b144e292c1d18b50821b04340af4511899e16342884c9d8a864e02083c32d020d320e1b6866098df1a4c9fc4c4d835a469a623c89b28b91d262b9874885cf03cc17343898aea0e225a4c28916910026079800897c715e4a6f4baf8c3a471a59fc3012b752c4e120959288df05e42374aef89a258123e9c67d0fa52ae630b9546956b0eb49034a45802e3672505c6851b3d23f630b8f5a91f355d443748f3aa125412476c3df07d2140246bcb3f17c52306026906080db006c015806d028522b62ba85d4836306c4080817f02b922a63369374833b06746a6842b084e108c6a5419d833a22a4218842d1aa922a67d384331a8d06760ce8fa8914f15cc2ad85cc914719e43f790710ee21964659488b8aa64b1c3cf87a10f561f749d48cb2910b0b6c427c4a10c7d1d963b28fda90531b2c16947f38bb252fc9d092da8fcb103411188d68fbf19ec92347d78d3a50d23e3c61f23991f1692a95828ed71a6c20885d9044a17ba3b4c30507a91d761fc90548eb7161c1dc90d28eaf1d8c3d1474f8992) (ReplayFast.packedGroup 6 0xe845ff520b874a2d92600cb0d07423002904c3ad2605481e2a489cea35b0de44b44b8186f22e0257ac3c50b61170e2e191ad07460ebc57a51f1805a006c10d51edaabe0d7a8f5c2d729ed476e268853c83f707ec30851d9a376570c1b051c7838a0f4a8e1c0b3016e167a8dad63512cd46c68cd802e95f70e9c57d51af8a9624ba8a2c1272289200e1948803072d46b61d485c2a34f18749f5519d803e1faa6b9caef1ae5466eb0184fc9ae710146b9518792be15144b051698202057a8b3c4cf0b1a44728a6c329273e4c028a2c11f005d450e2a289c08e6f133c2c68736823b0474001514183fe08b289ec3a9075a2d8a89dc13f10a144ce25b822d001e502c4404db1875236c2895c6b709f52f2ea36836f179544a60e89127860a0f5a891c323068e0854890c397246a446e080812aa233204c010511387e6044caff51038956236a2f4c3a30772417c2c2814f0bd1352630e8d488db313442b986d8a1ff15546b946d99c02155436c50f7896e22b2873c3a12b1d42b630e93228e87053c3a190aca1af186499150bb8aea4afa85bc0370a591f1e27a834886d30ca43e38395072e4abc9ce8368826f06f40448136978f19ec9584479821e057423c8bc6a10b014440950838d0615ec9265051860a0bcc06550238d6e0ad2177c2ef05f6032a7f2c1ab0291330e05b80c703a50bc60ab82f091bb02c430a401380262374226845319853e9e02f818e9f37160c2d9444188823aa2442c88511013d06136919f04d53ab6aae94509d4b0494aa84e8ba2a243ac8f24e419a4220dc06580e723c937ee298834a9b2b039404e435b8bb202241ad4003800636526d5c0031b552a9e0018aa69183000c4604df780063a926bdc0031af5372600193e88cc7000c3314279800609e20f9c00303e509d60018274890b000c2424d2180063d02145c0030515335e00190b69997000c93d4cc1800637ea632c0032bf523960018c6485e3000c17848d58006439a44ac0031f3521fe0018dc890d7000ca9348658006550a42fc00329dd2166001953a90a3000ca66433180060cc2424c0032231210e001929a907b000c89548378006482a410c00320a1206600190228197000c065402f800600ba409c0031fc9202e7178e370a1e37da401d55f06c51ca62ae90668e4b1a149264703840e1c0a38cc003018e57847a0462984a23462264c62122f1113ea03916886cf1a1416240c38dde0f5a060c27f284a010a05fc6770163000c8a64063800653d2030d2db27424f2a02fd283032101760d4817903a500861fe86da803f000c0909544803b03fc0a24013889e3302001c01301821c6400f8003003a0d34367855b2442468200ec0030e32393400180c10e320074009802100ba156c2df812f1032210c9839601107a44cc2658ead067e0cf419c9517218e55b416d80870552204c14d885910be1c9c314405d804216040018719003e0304030906720b219b4421805d0e9220f4265805f283a4c4a02fc7191032419c410831b0cfe416442f868710ca4e2c3fd87cd0bb2216202ec003018200740099221025100860018719004219b4009801d0182017439481290e9220f4756806310864c642a18e3c80bb1c6434f801f00c20174355826d262500860018719003e018402e801d002641642ad812f1032210c010805f10163bfc66b833f1a25017e00f80c100c6018402e826905f24c6442c8813040e3c7a010c58d1091000e06083d30e32000c00f834706ce160489086cf069a02fc05888e50aba21ec0ea40038e325664356871906ce160400f80c30162018402f8021003a004c26485f3098a000c3928895025e101c899883d1032208442c83f9067e21fa264c71906ce160487b8002803f1c64401801f1c9a210a00fc01f100621440ff871900c6017c1b38581106e21ac34e853d224213241a481131996235441e84e30f021ebc2f388589997007c00e8803106e004c38c83670b0221ac8908349025622462be959e90d7569438c48378e321c94421401f9006210c38c8e4d0e4a004c00e812f260e030c058801f2206131410f91331d5a220440c960110be216446a833d2721200e40185050e3220dc2ad95a4906f141438c95a50e32200c0ff857310d63a8c894480399961c644018d211122200c720871901823a2c82c8681018602c4009801f0436149c40583d301821c64340801d0026073c2e3812b244a448c31090d710ca12a441b4e8b8e32030472ec6ad1cb7098c1e84e419006030400e80130cde0d24910812a900714144288063003a004c001812f1cba3ab472d88031c824c6471e4e418b9644ea401c71900c6200c35593191c81397638c80c10026545c2bb81cf218e321c98e926c9cb71c649839059002600740978681018602c400f8ead2266459c88990ff0a4e087a675c4251e89332e38c95ab06cd2146428853f19d61c62428c53f01821c6400e80130d6641643378803039e21441a4812b0ae6332c89485f899971c6429f81ff1d4621ae060885f10b2534c4324851818214fc40181cf0e3241643369241003a004c0948749107a150c421480381821c6482c866f0d66419c40190832625200e060871906920f5c13191270d6e15cc85d44038806396c72e471981821c6405888030d0615ec42881cf0d724214092887b1f4e0d32428c85110d6450c060911b060e)))) (q (q (ReplayFast.packedGroup 6 0x35dc6f74edf891e3aa26f5d1cb20565282697c251049e092477a4cf9a3a2172c1eb4cf39a1a343c2108d0a99b7336c68e4ceb88523bf266dcd190842346a65cc2490e7b1cf421784291e851cf66758f4a806b00d401980008e0f34b42108d2e8dd7106ca9a9030832f1cf4383819688af115c37584212b52339a375cce506a634ea033c3870e7e1b4c0338d7701b237842128dda88af115c6798d1d0e2634fa0e1c42f084a3a1a0cbc197070e1cec3758cdb197203440e1473d8e7a0e1a677ccbf080e00ac0958e5b069932fe0278051069932ee6bb8deb085e377a65cccb9197e463465d4cdb99b633e48c68cee8343068476f553b8922173a8e8c0f323a154de857901b024e0d32a9ac5cb07a554ce27b948b87fa522aa93c9e50a8e274aa86c57909aa1b6c27e83fd023e54269058062aa0b438c874834ca9eb12fc0ce52d79cb617e2968c0c9016e40dc9684c71a0fe43c41a392d70699078663881e098ab129c62a4c799d524e6c1eb41e198f216340f054ef8936166a0eec347069201340ee54eb87f2527c99a54df816e1072a66c04f22e600ac09554c9a06e4e6aa61c69f04554ed69da834ca97b19f43ea87af07f2178432e92b2a95f4f5499254a78952529aa56c5d91cfd529e1fa8411014552962a588469ca7394c21695fca18315d49f784b7175e40fc8604de78a962732613c68b0d1a309a226c44d08a6379a9f3c1ff0bc94eae1e1863c973712e42ea48d987e62362518ca311735427e9f393aa97fb01fc05780bb062a0ac25afc5e105a7197427342bf89560b4cb2882990c7e56fc15f819b213d04ce8eb81329613134436d4a5796be0eb452b4aab86ea2aaa57dcb09073a2bea13cc20f04f12c265fe8b08a917482c1a4548987e6044c6cc546f874a0e9c49e546d8a9626b2a28c54b12254c7698e8348a887278425589b4a86f159429954358cde15947814db1938a36c448e542d80e643ac87194a6a83b57348ff5419910221fc007540ba3ee049475e887a910b22141164ebf9d7e271257bc39d074e2bdaa01cb0507422fd29fdc4ad18954fe610893f58c3e0bf40aa53f3859e08ea7f9c14924ea56e405981ab1fe54fae342950294630ea41ce8a30a7cf0ea41d38a06a77f4f9c4844719818a1c620aac2af056a3f84ade4109828e05240848154a5bf24649df89a287d3106c1f484faa41719d490545118d261442333c3ab0ccd44b61d092dea0b715ec8964037806e416a6fbc89b1bed31360788c4c9b2f19e46cb4be389a62f8a9f4c18309ea04b2441c67f11054f7633d87eea0f30c8483c53d98cf2510a24ac25109294f4630d964aa79b0974b215213a42627ba8c7c241231d37b6a2f8deca797517c47253b5809e468260fd5b92b0e051a5fbd50b074e2c1e2a8899a95f32be458383a117ed2be61d3839d15f12c6658c83a7183d3a960928ea529d94ebe48783af12854eae51983af15d12e6e5cd83a314654ea6994939f874e0ea4483539d931215144c55397a72e26141d1890ea72f0ea41ce890ca727152c52aca5513154e0630f95f2a6eb1884047961ea6d33e546a284251f154a2e94586a8a6c720dc0c5535d87f20fdc4d5533f89261ef299dc68500225292997c3f91779301e1fc83f7180d4ca62a5899c8a3f1a1428f94c9232d4c7633a8be3241549e644d92bd07fa21ea905c325228a09dc43250878cf21fbc3b886c90fb61aa432c868f210e25d496d8972a10f1a3c4be44d58cea1354837c4d300c52d5e1d083ab16ad2a2654483ab074a29f27f8c2f904e13e4e1cf894096cb2d9456b83a116992d961d58f9296bb482ca1b8b6496034f7456b83a716b921264248394949f52bca5e4a199602293c1d08a1896030e8c1d78b009ec753ac4ef47cd899e1f3218bc2a5062d3a7e0a395b909aa4cda568c14903560f4a50ecf6313a128165688a05074228726ffc97d076a268a0dac1d7036936b69b991ff02ae0a0c06542c381220b0a6cdd06f1fe131de30f9279167d30069a8826e95ff30041d3839d15fd2ffe6ff8d9b1b5a3a7a586c3d107a607144104afd95fa2ffa0f1c1e30b0a31da50aca15210e296a4fdd2e513f60e9c4f94a5d961a285c1d38a5c961b0ea41d78b0ca6334c6498dc3ad075627ca98cc9f5075e29e2099c13306912ff61d08bfca57b2d2410a820d003d3c0e33a83270a652d261a3834d0242219256fd2bd16a60e8456f401f90ca007c1a44ad3acc22d247818ad2a6270d1c1a48e2986ba38a26fdc3251bf52b461d783a315a14c3e93c82aea6170fd42ce53079c0207dc6b94b678c42473a587cb0f074e0e945714b0f961e0eac5b35303a9e2174297fd5dd13014bf6494837312494bee492836f12454a8643291450691421e1d78b0a9807300c1ce83a71601300e58783a1180528b684392a1075e28b2972c3af075229f296fc3af0756287296ac37313452bf61ce83a715f94b3e8758270a587154460f52bf90a248da95ec39f07562bf2958c0b706254ab69229608a5570b4413752a5aa2a04aa951c67306c54a8619a83ab210d4a7617c90c6a53715444e252998b1a415294ad3b512bd4a1e95795330c1d4a161be8904a5071a84abd527b923606f44f05279a7660ac2921c4f30d7148fe2c39582a4574aa41e85143a286273250ac3a70752285290bc919136602244a75213938615144e74bff9616) (ReplayFast.packedGroup 6 0x105c322403987e2070c39e860300720d5467982c107024dba275ce5b03d3065c34281e9069a13ac30b924d2be613d427c86cf0bf62faa275c19703d20d340938347064a19cc3378675237640b446586850bf213ac43f84f70e76457470a85a10c321ef48e883d08e771a1430d92511bc913ae0f485f927ca0d1c33a81970e76493c275473b83d21cec81685f927ca0d1c19286730ac6456c67c90310e83105c94b841d2aae185239dc1e90bf24f940cb86850c36494439d84eb849a52820f4c1970d0a07a430b924d09d613c427c9235069219bc3398327064a330486c8e1489d707a40cb86172be61a1492684eb1e8a1bb635686ed0d6513ae2fd8685032e07a48d186172be632e486c91f10836067430b91a30d0a493435584eb09ea48d41a4867311fa3854af69073089107a60cb8ce90bf237ac6e3915d1d32014477a94dd06ba47c49b2915b0c3202c43098741049a3fe40f44dc7832e17e46f58e9900a21a1430d820f235e494439d8dc7069209346c184bf0b4207a60f48d689d331ab4359866f09ee0d226f5c5f9032e33a43428deb23a645741ae91f11e8a456c2b995772aa6049c8a2936501621d049a1954920623a648e88d36a68713bc35181eea3a71a1430d92510e7609343e3d4b10f8d37ae2fc81970d8e1ab43599625097e19bc3358349024e13d423f936523e21d048184ce9832e1fac1108ce90bfe37ac27b91af0442537410d93650c321774a7c86131ff21ef28d7c19709ee1a1430d820f24a20b5412684bf080a35a41ef81e89bd7065c67485ff235e47c420d8f4522b637ac67c9030a35f065c342861b24a21cec5f54ce98fd6419c27a847f2985339650c9420838733940e18ce8a2bb48ec18f4deba49e19b482c85732aa60d1408f81270d0a0d840f588131bd617d4abe94a510dd3d3e4e9858d13b933a66748ce69e8f1a8cad94f458ac62faa7a1cf431e9e193a7a1cff72af932e6323864d29323d1c1eb40398e7a32e401c44618d7a11841f84f31a47621da77ac05109ee474a6f2c347064a0d3409391bb205a21dc9508ef50d9e17f45f594f907fa379277ad5930ac53ae620b90309d3346bc49d4e29897e40c25f5c6b317d5379625f87bc9b8f15e41fe8c7b25412fae12695488f8f16647ec473b8ac61ab48bc86ed8cde1f1a1c3c2a707a10dfe25384ad136d0b5627c83fd18f64512126c5a92a4d065e3428197049a0d1caba834c849b46340cb40678802101c1f0861926ae00ac2ed861305aa093201cc3870e7e1b4c1bf80671aee00e222bc61b27610936143812b2469065e1e8824d1e8608f41e08335060e0be41798197237637ec9da8347205a0d3433983272ac2468400d8031008e1d0411d826d0bea1a94367855d2a6a0f4c376873d00ce115c39d4741882e511430a4197849a3d0c11e83c1066a432c12a8263032e15844798e991eae3bd41aa8740832f093413182150d5a1acc9c2866f22b60d24200812b0056106c0cb86eb8b9640c20cbc24d04c64e14356866f06920854095810122b600ac20d84010b4a1a9412a90cb1e8608f41e08335032e1bac5f54d19880221fc8db48dd8986124c66b80bd11b91bae2128ee91d721ba46f24645a52e1852173c4bf05ce4d5a176c2ed1a3a10c47a242ed886610b468c424daa0a0bb412693e511e615849da9544849b0f44126830105da1bac32292972b1615843de46eb849a0c0430b86ea85db0f446e38e291bf6093430b920507ae0d1c81686432ac20bb2714c3d11c52371e12686170602371c79885fa9c53093430b920507ae190c375ce29246a0d2494982ed8ce6183a126d59f22ba37ec8dd86eb11e6158412693b51f7624b41fc893484130bb4104515da2ba4cbe1919235009a04ac08096270735001e003860e9a9f353c9a18d589b234cbc5e0403980720d546c8515d8bf24574479856103fe35a4ad2825104923dfc9548f56ab4b24ec4938905126a0e8c866468f9232247c48589110d1e50a2abdd16b201a001c2ed902aa2d7183c30880850161457635986ad0cde0d2402683d30aba04ac2e3847f06b9426e377834c9e43013c9524f1d9a223c842148f1c9ec3013c2034f4fa88a1ef27a5c40103393d1e804915c9e6355ec82c4dc78ac215742e391789a53584c7bc4beb9dc63adc6ef86e91aa1117e22f8bea9a3f34a468f4dc5809a45ea694cf47085e3d3a1bfc24922d60dfc39f86d31aee37142178dc68593034484d42c185820b246944d1b9e6234742138d1a9e6310ac2198f4a9e5b3cb412282491a653cb668f82511e6139a6734835506a239d2734ce691e753c9679584251e59336e16082c9058e3d8239ec73d19b509366b48f2528a609348788f7eab431a24a14559f8bfe1bae37595998bf21aca375c5610dd6564e1a3866f11251bae2b086eb0bf2562e356957b8cde4c4a375c2170ac215742fc86ad0cde0e241a48401025600ac37554dba9b6101aabbd07f07a155d6337867300824a92ab4c6a52aa323cc2b095499f7635a4abe842f0d7a3f4aaa3c3df0f7955166b48fbb2afa10bc7e98ff70056006c98a554380a2100420390bb29b55506015801b025553be8d0834ca94335a47dd957d085e3f4c88694ef22cb52c47ec4cf1816a03140ea4cdf86aa3a6239dc37f22d61cec66f916519e14aee35285f4a31b452495d4f43983e0c840ee4ef59ad2)) (q (ReplayFast.packedGroup 6 0x1c4c6a24c71a01a4994063814323b5198e1a3826d064a08ea1c3c40120610b0668782411a39045e08b8ff083d30d1c1c5832521e1045e1e880f903d20d3491a8349252619cc08b924b1ff20a9c309411783d20d3407c8349064e19bc1e8803909a21a1467481170a660a9c92141e981f217f41e88c71097e00e482b866f06460c941a28877228a0e2c33183df070e2fac7a98d651f6e1494160835503d1415e07c83d1024e047c2fe84bf00721a141a390571ff2083c97991cb07be148c5f54ff99c623fe282bc0f907a21a14674811709f246a27f8c0f91deb159495c8ef48cc7047c268853309ee33a208bd4dd19d103e601c80f90d3a1abc08b83210b2307741b1411781f200e434e93e10d5e0f44180931322ba19d4193873b022e006c8f89314822f0bdc18088212066347a07cc03907a20c1c18080f923761fac19093130d421a142688dc481f30f4418580f9018e393a07cc3d1060e0c0417b830b22ba032c08b80f900720f4c2b288432b464c4a07cc73b07a20c1c01c84d106160c048ae82f70196198c1a4866f1a3e492c7f8403588a21644009803501f13fc61a48673246a0d3494991929efb32fc2d04d1f822e0f4c421853c8cc70f44183830105ee0c2c8ae80cb022e00e468f8685024e047c1e981a910864dcc7be86631fe13fe68f890329fe314ec72185fb20613df6805924d09ea14ea331c663206600b4ab04d1f87a20c2ca4c8e4e85db0bb468f4f79a30654e429d4f47a29e561c0a14d299a523d1c21884331ee53d1e698842d1a5934a66948d329e8b551c2034eb99d723d0e2b28bea9e5317542e780f3235612442614ef58bfe37ca0bfc39702fe1c9275cc4d121c1062693e81889d3327a41fc89c49c8713dcac642cf859e4b9a718c0c9016e0c42121c243197938a67cc842f1f0d384e28d90309c231ef48bf8bea83430684abe41979c22065c212842f1f1d38467c28e039a7610a47c14ced858233b26f9c4bf1be533e66d18cbd084a36840008cf902ce380a6f9c401090d37ae30b865682334bb437140f981f20464aaa4de5a61a38cc2128e3a99ab10bc2148f7099a7334c66a445188a2390c7184cf99c2210947094ce98bf638a25f5c48715772aec218842d1ac92aee6a884331f6d2ade30b8e048edb031c84c465588d6492c81843d5870e35947ce8f7d1d261db47a94387870e129c2568aba870f2b242548ab68307452484d40398072060c8c6834c8073060c01c81210dde438c893901a830700e4910803907aa060c2ae887b1d3247dc72d857b244a47dc1c3940a87ab060c01c92210ac5060e1ea86cf0d66060c96b43d58caa33e4028803917d6371c20383df07aa33a26e3c89b024a522a67cc655197e00e482d83d517d6101c1ef8ce98f7a118c9914beb8caa2fac01c4ce5a7e609c25f5c8b50802360c8be812520b6421427e4a6b9a663de42148f768cab00e491080391e5223cc1ea8487030600e479488f307aa55f42478c7887ab17d40c1c183007229ac1ea8655116a226c74c91f72a6617ccb2694dc87ab00e42b0856307aa226ca9943d5824a55b402581cf240a57cc1ea8abe94d7060c01c8beb19ca049482d8a6b09f933960c1911708012fae0c18039116b15ec2be84008307060c01c887b0cab48842ae43d5a4da0f520c1cbeb21b2060c45a86bd17fe0c1c94b865497ff47c420d48b597d600e4359887b11e655f20c1c18300722fac359887b11e6489430e91bb068e0c94abe86bd1f7622d4479852907162ffc878865497ff5974a294beb83064ba49124183807215ec2bb855d007215dc2be86b70306559c0c190d917d600e42bd85770dba1adc8f88f4283074b2c0c183490cde41642fd418397d600e40c183d7240a19348f8841b03392fae01c86b70d0a49ac1a64a6b89a6014443ad1a30809090e535824317fd0b06749842f1d0507a655183f71539065e69e84211a7d00e60cb80392a6e54141829056807307a496581e9032e00e45f582c1197e21d446591bb068e40b41a68271055a0c942d088652ac213dc179830507fa307c3de487583d2065c160820d115221d41e84cb9923e27ac6f98954915332fc04283e1254121d60f4820d058232fc43a81970d0a22a415692a1005632e419186a3199532e60f48875032e00e416082f3060a22a4156820d197e4a841ef83fd0bb600ac5f592930c2a307c3de853f0c460b6c9328cb90d124a2c6724cb99e9e443a60fd5e111b922a60f482f304aa08341608cbf0072065c3f58c1f023e13dca7c92932af618646c180b10c2a4cfc31a42c183d200e416091bb09ab0d1c138826d064a0bcc11d42c187a207a410682150072065c18282c1010a105c9508447088a130c81842c183d20954106821500722fac43a81970d0a22a415684d52542176c1f882c11e8e5582454c7eb183e4a4c45491e907a522a61908365115219ac96682c107e24a8260fd1ed26012fae1088ff090eb00e40f4819727ca1b1c35696251d32085410684bf0cda19ac43a92a11d720fc447ec41d0e7740dc1e94039807217d2275c5990c8a52c47e840398072065c275834d09ee1b3a322c37f13c612a44d84039807217d21c0c1c907ad00e60f4823d032e0f0419a86a52c4a13ac8dd8347205a0d343678c1f055a19d43398325024e13d42ad84bf25420f4423f917904ba49b4ab080390583) (q (ReplayFast.packedGroup 6 0x457400680390d0a47dc1a683471692046c33a866f027207a420a8b0c83d350dc35681d58c9249aa09cc00d068e19bc1a6811b22ba47dc01c80f90d5a17e4006803922ba2d241798305027210548e382ea827300341a3866f00724574816834d060a0bcc19295610ce619d41e981c5229e032c29e8497093e185207cc66f0cea4ae42b294371dbe3df42fa848681ef453c6b0408f8aaa43fc1f18d72801b0f4401c808f0d420c8400680f7045643fc85d933a81ef1a8419091bb03ba4aa41b2408f87a200340478039060e0c048ae83d3039220842cb86d90b2e3d1c34293132b46171c926408f801a00e4726808f01ee42ec10895770bfe03e41eb8d3703923d1c09c84010a523d246388e82827315546b881b30f7903e601c800d1c9a023c07b82110bfe085c85d8685054e49441e992250d0a40242e38e1081ef0f448ae80f701f20d243378675011e003401c83d303923d1c7fc8d6081f300e4006834922520bcc047832710a219bc33a83d30392032c7a384151ac103de07b808f068a4574006803907a6453c72685ff23e24c4c2aa8d711ae63fe443b40f7811e457413182f3001a44a411e804d219641fc01c83c107a6453c0e480cb0b2e1b64095802b01ee040420393730eaa4a4c07c86eb0a7503e628287cb0e2633b409c90951975023e1e8800d068e19bc1e9867500720d348a78d61205a475407c90bb05fe1174342808f059e19cc72685ff03d206cc9528f210a5200c46ef8eb71d0635447c58f4906a2033c8a341b38aaa43fc1ef8d7281f30f441a683470d0a023c33786751c624574339800d00720f4c8a78d611efa43fc0d992a4811f0f44179800d00723934331403583ba48c2006c0390d0a023c34e86af001a1fac1108321254a0774ab7400d811e00d400690d900721a7435793e126260c8c33986751e6218743428e152496110c07c83d0801b023c01c86af0d3a1ab401a85f9001a33bc0ea400d8992084431093b126ea00320eac039011e1a7435685f9006a00e43579123055a00e434e86ad0d5e1cec63c83d319e218d41e8830504c6210c85e81d5069a0d1c6fd90810cea19ccab0846d250214f2047c4d521b2023c01c86a10642164404791bb09aa484410780350c4200e435083210fd61a142688579023e0b54abf83ef29920b022fecaa70a47176c33880b10aca4a0a26ac08f091b00e4350822a8157186463d80b0811f0f4424680ab006a0c1c180915d2496023c1a6834921963df42fe846c811f12341808307006a02ac047942f09aa013429185fda3e24712291d24b29b611b226ac0ab0072023c26a448d87a202ac04780351dbe2304291834d0692432c1938f7d08da0f9c428848c8a4700d404780ab1dbe492c29190cb009a17f2460c01500fe02142fed16308d9148e01c84d5868e19d43378386891b17fc7a140ab87a2023c01c80ab091903e617b83011a3e2082055c08f01564b2c18080f9068a4c4a246d435069111063449176863f38c475440f9807250d41a340ab811e02ac2fa8347069201340958565257200ac7e48d69080e4caa055d4350071023e01a80390af2445c05580f9063e492c246808f06923df467f408f8072492c2bc91170d0a049c08f808f20664bcc10792d0811f15e41fe91f1082a11048ee808f0a4d12362bc831f00720d1c7be920b082a31e4220c61908d50c7e91d8abb063d03e605580350af2445c01c84d10d0a0ab4a8695330a46340408f80f911820d148e540f98bea1352055c03508823cc498e84411e6200d42bc9117088203e408f85fd0072134443b94c9221a050c2469533200602ac1e7448da99215e41e790cb1d5238c424691dc90ef1ef4a99903087df07bc6e28ccb0cee230431083ef08d503e62fe803909a240b41a68347119621dc093866f0ce60c94781802f2a6603e255dc62118f5110601a8579222e00e4156950d2a66340408f844110a217d41e882f3060a40c488690150286335c8ed866b2a9d1106156950d2a6600e426883470ce6482c2fa80f987e20f442209030806b00e401a91bb06421a8407c86af03ba48ac1b240f9807200d4350832104421fac8dd868501f2472c55d954d0aca4a940ee902095770c8435086852396134408f81ef25e50b061b092a9079d03e607c85f5006a1fac07c84bf19d1045e160824f04923bf201ac03501f2045c55d4c7186aa2492604c12b02020e5a55dc0390edb1a744494117822e00d401c869d1cb9045e01a80390d3a1ab407c85f90d5e0d348d0801b068e19cc6fd902d07a20bcc17c82870e76403486e403581f212fc1e8811705e600d4331821504c6159470843878aca468400d954d20661db429b4035870e492c1e88117055a03e401c868509a231c4106821525420f7c20a83eb006a0c8c28d900d2256183201ac3d1022e0bcc1568305070e00e4638820d042a4a8420a80cb03260fac1ef80f904c6136c92582f9013a0b6c25f85050d0a0cd455d8beb0a3614941a28c09006a26e2638c3d1022e0bcc07c86638bea198a604c6790d1232ac3ed87e10d96302450c9070981318fc25684a9122e5614604438781f212fc638838701f217d2638c0f9097e17d4638834919d340c472187bc98e3045c1e882f301f217d4331820d055a0854950802b0072134417c84bf0d0a19bc33983232bda40c46608c710c291c4e6938d2319ea) (ReplayFast.packedGroup 6 0x3e146e8935d242d064e01e8215041a03d400685652572064c36c8865005e0d2408092b90aca027c0eb839700161f7e95b95f88db300ac09592350db1064e01e821501ea15940c986170fbe4ae41068067001a075c42188650692075446f91c51ef2068418488a283ab226c0ea8263114709643e5489ba0260994a9e8e8e908700ac2ed812b069248d4337828f07ce3c0a3efc68503ba291433a866f0ce60c8c43281471e060f9c70a419381ea4ae42b284bf0bea19147e940f5807a064c30b80f501f2404c13280ed0cad1bb69cf93ae844327ac96a897c81eb064c30b86ed007a085410692a10bb6204c34280f5064619dc3518617239e0882376d1790be61bb2110d235001a00ac191815d2c1e1a142ed870d2932088428d83df17d6098c42187de90ef19ec9e148439a520bb40eb875928b51f7e4d089df136227844a683a70e411d661a883c312e10886015815d2932583c389853b09ee176c1f8843b0e7a070c1aa897312fe25ec474897c81eb064c01e820d042a4a842ed800d03ae0a3c4548445013e08342ed828f07ce11140068617005608544098221016a0c2414380f5180219048b5422180160882147c61715721832110c5db07e2065c22384c0819b21fc55c80cc832700f410682152542176c0158813001a1a141478221064619dc3ac881303251f2e76784eb9cd225c20c9c02b028e16640ae80c5018e064c886873b0f9652c43868635083a30049ab86ab09d6191468d8d631d22239c7bd47cb849a158c01084ea84430854006802b0442170c2ed8685068a19dc2cc8687001652c465a90d28eab09342b186d8851f003401e820d042a4a84015828f06461d543acc0f9016605723aac00d007a083410a828f06461a1440992a10bb619dc34e85f50e1a00ac137815d0e770314059831282bb05741cb4713aaba0e5a147d2a100560a3c110cbe3013e002c2e181d702be08846d7890f123a246432282e10fbd0e1e6d795f8851f4a842ed881303fe1a141a286770d3a040e2fa81d700163b6c6a392df1cf649ec4d2403d801a1a141a68347205a040c33a866f0ce600f48d093b500820a3c30b8e1527c2159495c8387082e002c7c386eb9a8210947c84387a7c20e1ca1b46e9818a02cc063828721ba08ec3ac8268851f00f4006902d051e1574373c6dd0db3002c331c59929623e7a147c03d069a4684020801b001a40b41a383250ce619bc33a8103051e02d405b81b48b23002c0cb428f851e050c2c885ff8192165e18994b28b23167c819853c851f031406381b5850e18d486e403d868e0d34081902d064a45140af81270ce619bc33a800d0d0a00f430b8e15088e111414795b90b3206d46e48591016a18cca9b860f0ada09a22c8c09f050e08ec7a085f30ac6165a147c685068e19d4339866f205a185c70a900b069a3c0c27a924c807b0d1c1a68103205a0c948a28127001a00f405a80b3016e0a1c0a1859f092e027c2c894b10442002c6ea8f5f051e3c422cbc5c303ae09346de8ecf160a25544518b0a8b2319cc33791db07ce0d5e31a8614807b00341a3834d020640b40af81270b86075c11e9537012e002c2c895b90b3252c465a8eb31baa350c7888e771db200f40b380cf228e0d5c85b93c312291646357834d0a53049c1a383250bea33947a04527a7be1d3226ac9d313ca271c4f589ef0fe626e224bc67307aa2192246d2932af5001e1438006890f286481488fa88bb0f4412a835e855b484c15643efa59a2a9a1f1c5db22d640ac31a43d5888a46da185c599296237c46b68ef30dd23b0216ac5db0c290ab664592c118d9088649f8907128225342f4894a81f342bc80d8041069900e630d82b4801b00e4006901303060f5a01cc00d069a1bbc1eb800d23920d32006c00d2442003407c87eb00720c2c88390c8807303e401c86a1001a56c419082210d0a0c2c9089197055a02bc05e852705aa0c7e2fc931e855b03e4110832100721a8400695b10d0a0c2c8cb921105e6472c2fc931f05590c2e24680f8855b15942fa81a081f3003491080f883d343642fc40f981f2436401c81e901f23f5c8fa85f883d303e400680390d0a07a400a8027015e02f4156889b0a4e17fc2038eb884571fe46f741e9801a03e417991f503d208ac1eb42f39692083c10b801e845700340e28f4701f200e4016802b003608ac458941918ca4d5a115c4d70bfe1a1425f8ef5024a0d2433786e71a6e0f520f4c0f923ea00343428dfd1dea47dc15391cc83ab3d145f541398cde19d42cf853c81f30f440068039027207a407c8307061608ac1a4812129b607547eb85650d0a3ae40d091830afa46aa0eac0f9001a08ac1a4868503a908ae006915d01f204e418391f1161a031c337867506ba07a401c814304563f5c2b29579286d08ae07c83230cea1a1417b866f2bda19cc32186490c1d03e68ae813903d2003401c80f90692048411594db063e1db416a42eb83861cf41aa897b130225f49c6897485ab17fc75c422b801a00e495e82631fae4ae42b28df30c32111417393572cbe45b43de40f982720b548ae81e901f20c7c1a28ebd0ce60c8c11591f1252646f430a42d582720d148ae81e901f20c7c75e924b04550b3e63082c187ea312a115c5f9206103e6193866f0072098c35680f883d300342bd812510f6519c1a48cbf1b8e0c9c18b8fa68273)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e5c3ef8d9700ce491c4f84067a48e4a6a018c09f00620d24337905900620d3410a820d0366019c0068031069a0d2410a8865041a027c0d9803d0d0a03d4162800b108623cc7c3810da6ba088207ac00d03fe03d40da800b0d1e04344798f871f42088412c83f91cd225d2086d5a30bea043480b90611a8a10c47d041b5864e00340a180c50e6d03d62fa8bea806306ccaa08531001a027c01e8f61006239343598ea30d9e0bec82c81ff04b2098c33580f503b2330c29781b483b3128482c86871c9a170c3e5800b183607642ba84650e1e0d5e9ae902883b3173c2c086c10ff61ffc6d886cb0dc23f8c312895081eb550420d8f61033900c600681b32a82027c01e8685070e00c466185c908c2076407886b9082a3fdc0d086472296130a018c387001a06ccaa0809f007a00c487b937101ea002c1ab85bb22d21f7c4798415a38a14ea1abd0f70d0a3ca48c0953d034103d600681b32a8214c40ee90990ce60d143744031870e00340d99541013e00f417d80310aea16ec24183568063003404f81b305f6002c1c395410a6200f42d2868501ea12e429a80170062011c10a80630cea14a411e8ed71cea350429692b7082a056a29ac4b92a824684095809703fe0414080868f256e14a6479861909df401c29a847281eb003404f81b305f60e1caa085310226170c01e868509de005c10a80630a5212442618f2901e914a6ad188f30b4d13be1c395e1026600340d984ee890723cc24190330a750e1e00681b32a82027c0ce8387198640ca1c3c09f033a06ccaa0803d2a9a174a04fc1b3013e3f6c10891a100364ed4006803d0d0a0e1c726841b0b22186c99e4387801a00f485d853f06af4e5c1ab908713d50d5e9cb9087297a271a04fc1b3001a00f41c38cc30b96027c1a68349041a08541ab8e4d083a019c006859086af11842e386750d0a19cc33785cb0a5e330c2b08d610b420d5a230c1ab1e8d0d5e8a58f350a7e49342e18539032e402c1ab40f7a06603da1c3c00d0b8614fc0d9803d013e0d341a481ff041a0854193802f070e3934005875508c215d408683f322f240a42348daf12311186726800b0ce619d42e1853f0eaa15d48bc84610a511d56024810d0e1e36bca5e8910870f027c1a68215001a0e1a39bc73b0bea30021c3c349069a002c086837f00920e1a04fc03d0d0a027c392c575229511ae0059368813f11ac01e8e4d001a170c29f81b30dce027c023870f0cf652f44dd8989137a1cdc488409f8226170c8d0809f03fe1c3c33d961b298a1fc492f865d0f06138c4e1470fa42e273448c899113ae329439b46e795ce1e44b0d83b18bb217846ce83f9180e2ef41d88c1488d706cca6686e7007a15d400686850c324cf42c8924b08d51b9e0d9853f001a044c2e185a7a10e271c98589b88a73421c5d444efa342027c0ff85f502cf002c76d8dd71d6a059c34741b3836600f42b99214836700f427781b321ea0d220d9c4ef007a15cc0068685023e049c2d384fb0a7210141ef81b319861b9c884924d0e1d1b9e8a785731c9a35c4674924d0be9198e7cc8d4108523e420d9c03d0ae613bc08f85a709f6049c29c917d0d0a06cc92684bb8baa173ca7884ba8b4f19d483741b3823e13bc01e8573001a1a1472690ff0a7206cc005924d0bea165e6a28f9508563e8229cc3fd2a1113be01e8573001a14fc2ad84ef069a554c0ff83f30b86508465c44ef807a15cc39284ee8a53164493985d089df047c2948345007a156c2aa84ef024e1a1405886a30ced14a601e855b0a5112eeaf084c301920a1c46e403d807a48ec4128855105a201c2f4884c88bf01fc040800b1b5e201a20ac0c50b2d0bee298800d03ba42641a282e7818a02cc2cb41d581da03e207ac269014302d411d403d801a00f4ac482111fb6186c33a866f0ce60c9c191819327f203d48d093b50036011c15a82fb01420754005866f0cea0b9c29986dd0cc50b9e20d954d2b450756adc9099226214e2081ce291a810286006855d020602840ea9015238a14f20eac46d24961642050c4bf0b2246f405041038aba00342929099221a164207ac03d2b120c8c33a83251fb6049c95082110cde003419386730c36075c07a8103028e16643aa86b1001652c40aa866305ce09742d38e6b12f5064e07c90eb01d600e2081c53907ce105437140f5807a3f6c30d84f5244900f607a8103092e3a8c07a8103007a08540c9837f069204ac080802b03ba0834033800d03ae07541cb875483ab4ae424b821506fe0d2430c820d001a1a141cb889b03aa4c9c46f84bb051e068422f9180892f15742b2869d27c1040e01e821503260dfc1a480f5025604040ee8619041a019c006849702060e5c10a812b020a00ac006889b0dce1a7429c4103807a085407a819306fe0d240958101072e003401e81ff0205125e0958105020200ac30c855d0aca1a741cb889b0a7a40148e190af0b210dfe1918865070a125a0c9c0f503260dfc36cc5f327090dfe0c980f5007a085425f837f0db2230420d86dd042a0834033819d04ca3a3a460c02b0256228ea7e83488db3064c920837f807a064c10a80f5041a1a142ae869d0db221940178349020254542eb8397001a07fc2e184bf03ae531496f89df15ce0dfc76a489ba06646f492580c903f51b660068215005604ac91a809f041a019c25f800b0c8a) (ReplayFast.packedGroup 6 0xfb400d800d0aba03f41a2806d0d6e51d4756844081fb00ac01682e701fa50ea034c3e100d200c209ccdd71f3a114c7c5409f8d1232ac83887db15fa2be4a03809e80db111c2ed802b005a001c0628143027101a643d84bf0bea15942264009801a00c400483e300da15f46e692bd07be01a2036c009237a00c400483e3005a0fac03693f9051d01b6004802d0ee600c403683eb00360f8c24e800d0d0a105431a900d0dc6107406286b70c361a7404d80f903b6472c1f2826880db17d40168773003601b41088f4080db17d4018800907be21ec01687730036127425f85652572119401f806d070d0f8e04283e725790e163ea859d25661ebc47540698c3215f4abf941500bf4af42ed8039870a0f52004c03121ae00c401c80091d464f843378349024a125a004c0090062017cac4821100d247dc200405f882a00c41f18cbf080222d4aeb8abf024a017ca3a43e38072105407c84bf001200c41f1819c882b02d405b863487c71a1443d855d00d20d1c1a4820d042a046c0ea92cd082a4af20eac0b10c12180405d83e280d319d43398068819b1b2481487fb045101a61f892cd257900e6034821127ea01a410880390062064c752840129e901a6018803900d203340ea44838bb60a3a0eacea5080206840ea844c819b3a943428641257210040ce852d01f20d341a380b5016602dc08d86750cde57b40a184b880d301a406643e5868a0642066c03100723a9425f8401089901a601880391d4a002425f8f4b04ca03e41a68347015e02d4034811b0cea19cc19292bd050e34641f84039801a00c401c92bd019a08448fb85648073020c00a8023015e02e405d80bd188e4ad46e6855f0d6e18d4872933300710336241801b005600b4018856510f60f94066449f893e0b5c955449f8c6a4ac46004483806200342b28563024a15ec6fb85f506923ab4337853d093e499431a80b523d5110644e853c82ab2b9c5d481d907f21102004c0090c16389c1088499201a186c0aa40098062021495e83e110f6006c24c860b00123fcc2ae84ee813f2bdca0140098d0a181c0188085257a120c1a4834707c221ec2948565013e14b4320800d001218cc46f8c008a5b0674132844c813f126431a80c5013e439429d452987c21052241c031010a4af400d866f09063c0c7f9860b07c221ec24c84ef8dba12e625c84bf0982190407681a0897300340ce844d21d6060c133825f04ca3b3c7348dbd15d1120e2418031010a4af41f0887b0932125c31a80c521c9120e0188085257a0f8443d84830ab910f621e83b917422fe20b3cf9d02ce3e52241c66f0062021495e83e110f60fb4015802d0c0e14f40a180c50c06125c003445f8aa21f543d7845f06e64b0c92f8c2088cb3844af1826e88c30ea450d444d9d1e11347db84271f59117e5de8bcd1b3a2f3a226c42d08463f1220ac69d25c10e1e2008e8f1fa63eec7ab924b089a337c6c8430b85c206fa17dcd45055f3e742148f94836b592415741b3836606d463542299826325c61b950f1929079e5d4855103b3546c1d983b5173d070e13893f304d906d61fa83f918a106ce1fb83f9188505761d783a714c104ce062873b1801040e2ec89ee81fb0b9c2cf91c30bfd03d633892cd102500f61858ef307963e0201cd653051645aa018c00d006203e48758183016601a401c803d29de099407a86b3020500f601e8031030603e40768229007300c407c8069007253bc108803101f202cc0068069007203d409994ef04ae09940ff80ed016e43ac0758183007a1a1404f815d1c9a1ab420e866f069255048b98ab70016019c85880fd02cf10847c5415d81ea040e09994ef03fe059a07ac3232241027e5228142807300c407c80ed007a060c2aa8573260500c601e800d00620c8c81692352b12083410a8039013e1acc75182631812416433683230e1a48d43898113205a07fc91d8573228a13ec01083f311520f7c82c866b0206330c297908b0c6a185413980f51a360574033835519c610ac739415d82ba1d644c0897f26d625f207ac0f50cc5040e82c86870b9e17542c084a1072e05343e581030366179c0ae86cc836724644a786fd136505761a883531cce10ac66e4103930225fc729897c81eb39a453583c315d22ed45198bab0cf6029a04fc031064648d48168215007a00e42ad8c0880cf26044bf8e7b12f900e60188323246a40b410a8c09007a1a142b9924d006248d408f923b205a0834191803d0ae600e410a881309f645141ef8021001a019c661908b0bea1ef2033c5730baa57840ae403980620c8c91a902d042a302401e86850ae64934018923509ee00f42aa80670b9600e404f4067806248d427b803d0aaa019c2df9271013f17d48184067806240b491a84f7007a155408f857306461c4c0068039013e019c0ae409fa062065c0e1825904c60d4c39e897112ee1d641e281e680cf1a148a595e0807348d491d902d041a451419186850d46472a018c03d001a00c400a8023015e02e405e81d308be04ac2b980390ab639342d185ce807300c40068835104a0dcc4374031801a00f434281b3013e00c4ac482111fb64fe433a866f064e46849da86cf2a82011c01c800b00ce23ccad1954d0a65019e0818f871a8210941108f9126ba3fdc310857509dd00e636791a1008e557423091b90ba600e425082db0016)) (q (ReplayFast.packedGroup 6 0xf7e8dd800885d70024190834703fe1fac089800d0d121aa43ed877d07be0baca1043df8f5601be2f1925f0cba1df4271806e879700340048321068e07fc1e5403186420d1c10687eb0242046c02f861910f200c401c919c87970f2c57e90710d16279a1e5c3cb0cb21a2c57f94c487971aa483887db0f562bf492f8afe86ff0dfc3458a5d28410e1e2ec85ec86ff1aa43ed87ab20e2285492f8a5c80bf00342be8dcd00bd0d1630c91ce85cf0b9c3f7415d82ba2c440ae8460864f075c96f8cfd0f6a10bc8884325870a50246444317a0965202184c88507e64c92037cb1b00de3082173d3bb05d50b4e16992da836306c41cb42d99a8a3e2c2178f9c85ab032411d42219ce2338c2128e72842348ec8a292be83cf0e1c16a41d5a52e1af43274183a496226c016848282ab14fc8e0824c827306ac3a24133a07e074c2ea41258bba00c207ec12501fa1baa04fd197013e1002092cf831a7610ac7c3410d8ab6492492740fd8862108c69e40f99da60f2c7b440a181420ee41da8bf481432e741d98baa813f101c335803880d34f0423940679af210f47ff8790806302c40ea808322d500263428031001215dc9268069064640b4386923500621c4c00680092a02046c089821503fe562491d92bd28ce15dc34280b1013e028407c95170d8a03dc2008395050618140338125021a098c09980fc824b306c092413394860f2c73140fd9cae0d5476340a1813e00c40349235023640b410a923b01620c8c00680092a02562495e94671c9a17d41849357080203f405088df04c204e47b78edb07962662050d02d08020c8c386821504de51f4050409f806201a491a811b205a085491d80b1257a0c8c00680092a02044cac494670aee1a141ca8283013e03e4a8b86c501ee1814200810d04c604cc93886bd0ba104ce20083f10cda416429f812507860f1467d8ecd084a3b2a092c9a313362664a5689a4821b1ab4600866d0626537c1f840f980d20c8c018800d2b1248ec95e94670bea1a8c2b088f30612147c7dd93570219027e0348323072a0a0c0189235023640b410a923b01624af4386800d001254040ff958928ce1a1472684d70bea19dc184868726ae100405088df013e113429f822126ba45dc77183c513510286ac4800d0d0a300418980b701e6384c232409fa51e146c2e94069801a00c4050834703fe002c0348155257901a6006803101420d24092800900d20d1ca8b86190802393410695890bb61d04005857701ee0854342811b013e1acc099816107be40c207bc0f90306237c981409f8bb618642008e4d04c6099412c809f07e219b482c81972bc205841ef409f804e18642bb92d9088e180c30286ab05b220dc25d4069806202841a48125001a027c2fa8068813f00c4050834902360d1c10a820d001215dc04f92bd2056020403f92cd031a19c433580f682ab219c4318e7b10b9027e01880a1068e0d24006812503fe56242fa830902aa4d5c2008f8b0366365c04f8bf708bd05560f38154814300c433992cd257a006c00485770422028207ec317013600fc07e40a1868a00c433992cd257a006c1938325001215dc00691f701425744a8b86cf06fe1d0400582e71ff603e40c1930285cf1004ae8801b05ce05840cb83df8b964ab2050c0a100610ec631289ee868b00c433992cd257a006c0048577042200c40048e4d014319cc96692bd00360c942fa80a084230d1410883271f4e0dfca3a809b01660582050c1c31e82028407c4309801a0c221c3c3a1074e30120bfc9a9073a265a034c8f30ac2002c7d0400980620024191923502fe00c4004923b257a0c8c0349467070e1c349ab87130b3252c4735897712ea25fc4b9897d0fe625ea1c3c3e10d0a0024191803124764af42ed83df28ce01a49ab83b10e1a48d4389839702fa4ae425f838687c31a140048323006248ec95e85db28ce0f7c2b243b1801200c4191923b257a176c91a902d28ce0034342826304b217d41ef855d0dba0ec21efc4d727f90ec6389839702f21f2a175cb1925822c92034c03100120c8cac49467001a01a436c82eb0613105407c849e85d700c434286c500620024a3380690db212fc8168401082a0964132862324760c8c3898dad093a0baa034c0310d0a1b140048031064656243429467205a1c4c2b292b900d20ec4318800906461c3401894672572159400692350e2648ec1cb8e691b5a05e41848ecf175a2eec5d5871117690ec63628df3097e00fc12b838680d300c40048323246a05fc2fa40098062003403492bd0106005401180091b9a1adc8b542d596060e74588406980d200249fc828f803600ac01693570c2e120c8b58447050e558405a952e83274d9c83a406980124d5c034406d8bb217ac92c85e280d300c4004806907c600341f5801b005600b403640fd816a3002034c01b005600b40048031001a176c034806d8c1a0b5435b861b050e02d4062809b02c25152034c06d00d200c41f0887b01fa14fc358869d0db903f625f806d00620f8443d843b206203f4108819281fb12fc006816715ce076429586e707f20e841d38afb26fa2fea036c06907c201b4a7a82650d9d01b603484bf07c200c443d83ed001a00ac29f86ab01fa01b47ed8113032e2b9c0ec879107f24f541d840fd81f2157405991c3287501b634280690d564b6401883e110f6) (q (ReplayFast.packedGroup 6 0x365c13080f72a0e27c41d3829681ef03dc1d3828e81ef365c17540d3819a00f434280f700120c843f591bb0d42034c090811b041a09641f780b10d5a21ba07bc0cd007a00340b880f7001248443f591bb0226048408d81ff041a0f9c058821127e2079c6cb8c5705d71f5429387af18da497c6354211880212fc2ae87410a5903de0b880cd007a00343428577249a002490883210fd646ec08981ff03ba079c07b41dd8d3e08443564171819a56c4004413f89524fea082c3b113e103360668323205a0854106923b0d0a041400483ef016204de09f9230820b03348168105246a083410a813703ba002209bd23b023e204c058941b00110416066902d0646562491a811303fe00f40068171020a00f406683232b1240b4006815d246a044c0248573026d05c66cb81b302ba23cc19283eb18d504160048685019a493401e83232b1240b4024800d05d601ba036c41100d900d61908034819b041400480cd0d420f7ca5c80d2820b05c40f281130012033400692110b8614c419383df042a034c095825504b20412193c03d00120034ad780f681eb02c407a417180120334350800d2422170c190803d0d0a079404788af0226047c09385d70bb61774058840525e640ac05780b90b3e130480d93a5064e05c44d442298d3e0c841b094b907bd03de6cb86c90faa1fec3d7822907d6497c9b640cd81ee00241ef80cd03bb1a7c19081dd29720d92066c3df03fe03dc0049211001a170c01e80cd0c2e060c0048401064207742b0835f04ae09640d040cd9b2e1b243ea80cd0ff61ebc9b6925f045103de0049211001a170c01e81e50226586407b861727e257cc09b40f586c219dc11780f481ef07940938009023e0f9c0588321007a1a141ef820d01ea19dc34f85f501ee09be61585990ac609347ec40f780121a7c2fa9211023e5864190803d001a15cc07b826f05d70954175426f84de1cec81d4231845e08c400341718cf61fc43ea86ff0f5e32cc6278a63181605c462443eb8fe21f543c187af0bca19742ec84e718d90f2e63f8c6d0a82323a09bc1d7026d0c2e6d08e0d000104de4d489551372247c09b89e485d705744f88955135226e448f82e109520224651924685cf0ea41ce8a50851f2c5459a8b1f295a2cc2130cc372a5a30ec60c94ad184500f601e92110011084612c8360807f049c88c9144807b00f41a28211007a00fc1b3923b07be0854106800906421a9434285fd0d4a084401e803f06ce0f7c004855f18ae1f1c190825900dd00fe01e83df04220024352803f2346017e069825904aa352402f8215041a1fac082812a807f00f41ef8215041a002401f809f023e1faa04fc3e7007100fe01e83df042a084400483210d4a1a1404f88f30ac2430402f81dd0b32459412c835e807b0024190803d01a600fc037d1ed072d00fe01f80092b6200f406982110c2e00342e195f30b52508201fc03f001200f4069800d04c100fe352800907be00f406988f3007e48d4089868903fe084430b8679001a1a14a8186a90fb61f743d5877d00de0b9a130c6a511e61a24376907081a70c8481a403f84220f7c1068215061600f431b86a5047a09844798561051e09bca7b803f016a034a147c6a5042200241ef803d041a085418581e50ac2185c0c1868504ca0baca81811b07ce2144143828e85d70c84146c1dd06bd0a1e320819c84c3098c130955081a70a1c069403d87be085410682110c2e00241908637001a095412c8257051a56c4024803d247657cc95081d70bb622bc2cc94b11be23e047798fa51ada00cc15e8494807b0f7c1068215051a0024ad883210422003434285c3007a1a841f785db011e1fac8a282e9aae2508201ed5b10092095c12c82550c2e1facaf9800d2b62075c11e91690b3252c401e428d87be095c12c8009042a0834108861706421a94342828d247648d417483ef016204041cd860905d50ba62009550851b1a141ef821500120c84106828d07de096412a82110c2e1a9408290790162540c0579530820b1fac342832107de176c30b8023020a3814291428d84220f7c10682150616095c12c956883cb1fac00440d39eae37bc7b38f7f01a6079414682e88617410c2048cc109050bae12a82590ca100e60588039005d084600482eb0a7e0c2c1e591bb041a07fc26887eb023e049c00695b1064219e445781250bb602c435b8211015e13ec2e183f32ae2121c09984a1205232b431288f687970baca5283df042a08340ff82eb001a002418595b12752204c1e583f32052379a1f3c0b9259a0514ab743cb8a7e493c7b194c50bb20dfe90389e0862f3b4492d430b85d614fc0048321001a1a1418b923b205a48d40ff820d042a0c2c1f784850bb64a0c058430b8d4a450ca969507143a0c2c909431785d60024190800d0d0a0c5c35083df03fe083410a83ef0bae176c1bf92bd10c621741b094c50446496c601437f8d0a003400482eb062e0c841ef820d042a0fbc2ed85d70ce200342e181ff00120bac18b86a10a7e0dfca62858110ba44ec29b437f8cf20dfc36489a50ff64e2c4d3437f8cf21b243fd837f1992264a1bfc6790d921fec664938b132904160829282862f1a949ce952d2a0e2874909950f0c4a0c5a175c3cb05d640b40ff80092b6200341bf43e5a9e204ca1f1d227024e00e48a2822f0bea3d021f0d3d70bc5) (ReplayFast.packedGroup 6 0xb96965809d05a600241ef85530012027433c87f10eee2db448b8add171e02245b683f708110b4ea10809d07820b4c1cf83ad0756245c965836505ca14f4523436599561f8c3d287e10d960024516887110e60afc50642e599561f8c3d287e10ec61f6c3a987ab08a90b4e65587db2842002433c82d306ca14f42a442d3892a32ac3f187a50fb23f9c3f086cb0fb61d4c3449421001208f404e83c10cf214d414482f905a622ec22b8a4b0a9e021cb2882991b0e12ac2c4862b23e6116c06d858505ca0f6c21f87670e5514d665587e30f4a1f843b187db0ea61eac00484550761125686c942100120f8a1f7d3bb28410b4e0048630853719e435487db07de501c2a4409d8a6a46ec33b809d053646d433c849506f624ac48283ad0fe21fbc3c1877105e256041fd811505a5125629a91bb013a19dc14d849512ba0bc48da95810d464f4a24ac535237602748da86412b021c444ae429ba36a0a6c1bd931b124218cc495429ba36a19e44b583e3127a248c4ae89090d6a0b7c10180890e4e0a6a04ed1f50a6a46ec1f1809d0d3214d48dd868f07c61ac424a809d0cee1b34a1046d9a2ce252a283d38b0a0e349236ac9ed0e16254a366c6a528a251b483d8089040e17d46df468f8a6a46ec1f185352376027434746c18bb250fa358c09d0a6a46ec1f186b122865082358c53523760f8c358409d8a6a46ec320812d0d823be490b800122520272360c53523760f8c29a91bb0c821ac6358935d2842503ca8546b1ac72508233bc53521b246ec96586770d621a0c2b9924c8d631814351d581230e1514b1f46778c8219da34ccde728411a3e61994208d1b26cc1fa89c08cef0f8c9f695808c8f248c4b48ea1127919062aa93068c6328b474b8b508a6b14d4305c00d0c0114d629a80090c1514d600494e90a6a18c4178836f12e624fc319c207218918c629a8009284214fc9838c328a6b002429a860ba3ea0f8a29ac0090c160dbc4b985350c0d182e8fa80092c721812304c36f12e5181e7ad89748c0b0f8ca10460381da130a1a0c02b068114de65585370fb5180688291a525f514de29b94208bff13f48cd872d09f501eeaac807a824b176409245dd8bba1b522fec0092a09134e004941c87ab176c1ea402189a600821dfc00d077d170e33d90928b771a4c3ad45a78aee4d8a147c28f22dd16861808c768b2324241d189588a9f1f6c3f088290a932884ac28b4a8a830eb41cf89f880070fcc00142b391760acc03f80c08a7b09fc9e8801b284a010c608844889330eb41cf8a4c87330eb41cf890c85e31a0c29e40c184fe03041cc959509320bc229ec61b24a1136645d8b5288ab367422a4495a6e2136424a809c8a73189497544558aa64b1c25383f70b0a161c22a87e7086914de47783e68a6b15441fa851a8a670de44b2452daa761752295d2eb293a14a631195a68a4f46b44d245238a964ca41bc89608a3f30941bc94628a3719e436487db28e61aa2277c4e9268235d448a44c18d1a1a2c5c08c2689771a9460e44b9a8c60dec031449f8af6005c0918fa6893b06ac1af44958ae617442ea855529e1121e502912d075a2822241c32b04691186268922923361182232ce0115de13442aa846183ee4a0c094445fab02153cb1b8b7283bf077c49c44538aa62592220cad507422d2a03dc07b15b91026254845a87e32b6c1d78a2487df288cac28b4c87db03ac15a43eb87da0dec1b783ea87db2a4c1ba8b4087d7154c550428b83a20a2a1f3c3e7075a0eac50743e795ae0ebc511436586ca28821f1c3e3075a0eac48343e3927a0ebc48443df8aa60ec61d88a130756289a1d8c3af07610ece2a98b8c87630eb456e4365875e0eb456a43278e460de48c34325887a0bae208879085cf124c6cf42c5801a05c2156c92d1c1224ba14bc93506fa268a143c28703410a3e004868522f509e626c93710ba90986a8f822baa3a5592114c0092c8900be13c802e842b1e24953421192fa0dd449a420d907e0afc4d541e58012502a0eec22b1ad105c60b8837d292905c600492fc824f1534a5e41258d320894acb8ea081ff133456040f7801208dc9bb961681eb0fec9c840d380220d1c10792a0819b5384499409f8aa62532031c9330a9224ba02fc97906e2267a01ec2e714c20e8c60240318ab6419a004c009045200c201accd50e0d00c606686850d8a00c400491bb042a1fac19180cd068a3022018c03500124844031803d019a017c0184063819a00d400492110fd646ec090811b041a027a01ec0cd24f200d6031803d006a002202fc05f237500f603180d300124844066803d001a1a141628c571b2e170c0eb855f0b3230ac77789a9078a53fc869406383ca049c08f80cd00c6002435080d3001a48442e18321007a1a1407a83911202233446988ff11e223d434883b310ed018e0049211019a0c840f2811f024e0f9c04f802d00c5034e0048321019a186406981e501ee0f7c10a86a1025603fc1b140f7864222bc08f81270249034e0068009242200f40f280d31b2e044c2e189f10fde1fa43bf8fe7055a3d3c9c540d3819a18640049211023e049c1f38125013e08341f140cd81a60c8c81680cd03ba0022066c0cd01a640b410a820d064648ec95e8685001203dc2ed8aa681ef03340699467205a00f41919589246a044c0ff800d01ee185c9f584d481ef)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3d586890a36113c92f854f18b6318c61086651819018e031837d1849071e35281c70bf512ee012801504390c9e524932d14a9071e0e3832725764364099c2fd0c3e002435285270bb21a2c2608575096e164431184bb26ea0ad4116813321d614fc13486a9044651e225dc0090a4e1a2c2ec81ff09764a542a883f91fde1aa2260c0090d4a187c94687112be64a5225dc009239a1192193d1f500120c9c25d847d252a240c8fc444590b204da193c345064d0f56417883321110c9e00486a508fa4a342a983f70a6d071e19383d5253a0f5429983270982111426080090a460f542998327200214f416d8cab0fc21b2c42781c68a7b002494a822d03fe5682260c533064e15f4341924d25750f5635283d50b520c9c29980090e664a541fc92bb05fa1304293822d0d5217640ff8fee8a670c9c299929d00121a94946800907ee148c29bd1570a4d14ce29990d9257514ce3528009251a11f4a58888a888b0bf48994327a3ea0c9a1ead0d90be90c9e00486a50a4617d426085270c3e0bf42ec832707aa16443118cab1fd21f6c3f085810f561eec9f787170bda1584111835f2bee40948f496950a7a09a21eac3270012149c2ec86a50982148c97881d70ac611f435487db0fc21f8c3be87bb0f4a11141ea929507f24cd4acd8960888b088c12f85ef0822570468184290b6d0f5635285630042106c2938523296216647e394d91ea90c9e00485270bb2148c04e81ff07c10a862bc83d507fa11141508472833f0b1c0cf43098d4a130494a90010a4e0c9c22786a90bb20f8494687db0fc207fc3d586cb0611141e3db87fb0a0d11f629989a087630cac11783608127186404982c90c320ff4222965e84f7011420341c790f20024440800f08860bbc0e3827a85df02542be92670762063213dc83705de09ec458411d8416084c08e8d7a838b00340e243a3812a18649d8857d0746321a22ac02110d507160b892210c024b2c0e283c108fa4bfcb0a817102c632ac3ed87e10fc61eac3a987630d961e9429b845512b914de1b786091046207c15f41c5868a0712294c1ed04d111f62a99614838b05c49108601259605c41e986010afa53cc97f852919561f8436581c507a10b4e65587e10d961eec3ed87ab0d12176499294470c4a10842f541c58c32071416d90510c7a413c16943bba4be078a0c0c46d03024d121d8c10118e50e8e0e581c50c42025417c93b1116209ec0658443282a003c46a935726c103060608fec85a7110c169438f805a4eda164c2851129069e8ac8c8682e3069c0b89077034f0e8c1a283b10c1505d63f887970d6a1d1c38086c90ff6053c88e847d071e15c40ba81a707760b221d8c0090a6e0ec4294c6a517950ec629b85dd074618640048cab0fb61f643c98fe70a9250841f883b107ce1334294867329ad152617c827f1176386c1ea821311c914de2ee83a30012152429b85510c0d1776004867b23ea121c2ee836f12b224243a189628bbb0024243867b0d6a1ce4243895712ea25bc49f890b063a081c08a83428b43091492d4591896e4ef48d34285850a4f2a2a4c6210aea1ae42a0c669240114a698b8529117d0fc61f883ad07e20eac508453d87e64f9a1d1c3a3001214f400685488a7b1a941d18009013a07fc29e80fb218a15042a78a028b13161c533454f864648022a4c54906e62aaa2a4d49717550a2e0e4828a8a831a9407d909f06ea4b9229ec00d074510fe11491fe87d7497c6a687a887470fac1d1860887d70e8c4ae43df809a45c409443b3a2fa56d21d1d077087e02740ff83a3075a43121d1c5410a7a0e8c04e81ff0d120fdc1d99176874702740ff925f0f5e1f8465583df07d60be404e81ff24be1eac3e083a30a72292c5c7827f1fda481407185a08a8314f42a082f107c51506344809d03fe0fdcb1c91768a7b02740ff90c4887f24241b7890a87471a241fb855322ed0cbe89e83a5145109ce19785dc848f10ec1398612813b10fc04e408f86421a84342808e813b0274855824723760e8a29ac3c90b6d0e8e04e83a3143e14f46cd43a3887e0e8a28dc99906fa24aa26cc3f90a350e8e04e86a507464a3224ccd6f195512560448dba88af4a1448743a3874610fe8dd824687df0fec27343a3813a1c8429342d38c461832123c09d048e08aa162d44708423492123c09d0d4a04ee00490a2813b0b4c04e82c5237646d204ec2d3048e0b148dd809d02760dec4ae413b95160eb44fe409d858a46ec12383e32c620b1404e8247027610fc8dd837b07c6115c5a884ab092a0e8c1f78b54892b091c16291bb087e0dec04e813b07c6115c5a884ab14560fbe34494470c4a0fba22bd1bb2c62292a21fc2c52376091c1699319087e14f42a0443fa3764c644fa83a30a7a2a1a09dc2c52376091c04e90d9090e4c0409d83d287df10243e1424785a602741f782c52376436414483c127b2091a204c5d90ee21e9c9d1925e848f19e436487c10ff6091c1bd8964848f2b244068809048e24da1f7c2d30cf20b148dd87ef0ee2191c1bd89210e1624da162c2d3058a18021edc3990b210d9610394c485cb00244b242d385a60024172908d05f20d9451483a309b10d9629e849885cb02741f782d3a3ea0b4a123c625288e4b249c58fdf048d0b4e1698009013a0f7c1698553013a26c433c87ef0ee2027417294bb1299) (ReplayFast.packedGroup 6 0x6f484180930942071c83e8b8d05a62e3a0e3cb8725122e220dec07b02f632ac10187da82f732ac3ec87870fb61eac34486a5040e06f40e3925f29621d3c4e7407b80c6007c03d8cab0fb61f843f187ab0d961e940bd8add15b62b5491e8585053206dc8858ae282f7058c03183c1003e253440a8811128a0afc84186d480f715ec341807b06524c040ab8159195640ec3ed87ab284205ec35084d1284e02fc2eb8123284617820bdc06329621664aaf83d107a6117412e817b07760a546f8407b803e486c0318cab28421f8c03d83a108821e945a78585247a0a640db910b16ad0a8649e837b1241080e8738958837f081c08ec67b28090376194939480c706fc06e8009023a018c190801f128624a4376820305424c4ca5a90fe8543007c4ce86ed0537152ca1041bf81ba002408e80630642007c0df93130d420c84105c68509a22bbc70081df823e02fa0dfc37d001224bc2a5801f273e508208ec0dd0642002400f95b1068e1fac0ff8113009a44dc08e899b133e2c1c24c4193928624a475089a4823b0df44969035125e1514a68893680c7018c35080dd0642002400f91d8816344dc1b0406381ba002400f867b00c632ac3ed87e30f4a047422b80b12c82250a058c67b2c8202c208ec0dd0012018c65587db0efa1eac19095b1068e1fac0ff8113023a497c4d2411d86fa0ab206ec01f0cf606fc4a180dd252a04744ad83ab040e1fbca62902920a6197c26f8342823b037400f811c81bb064c00f81bf1286037487f83f32822256a0c9c1bf0a46064a0e3c7ab0cce444c77d41bf803e51bc0df92950aa213620dfc01f28de037433d81bf21fe0fcc9c88526837f007ca3785232841064e00f89432436256a06ec47d0aa6064c4cf801f128611f41a78689195650842c287e307420eac7f487f7208e131c3d288b9116e56fc16580dd0dee479a0dec7ab0cce3bec08983f31a0236ca0c9c01f06f251bc2299420823b50849cc8b0081630df453f8a81247e27ca01fc6c30f85007e08e801f017646ec00480b90642008c8cc903a803f007c08e90bb023a003401f811d2376083c0ff87eb009a0c8400486850a361a240588aa70bae178c3d787e119562c1c1be8711125902c635288f31ab5010e0df862507860faa01fc01f023a46ec10787eb009a1a140e38573254217f40218621007e0ff499e86548087047400f800d0d12002428d91bb041e1fac0268813023e56c40ff80b1011e356c006853f249e0fcc454902900864e4a00fc11d001a186c08e91bb0fd601340048685003e020c011807f010a0b0c5fe8193037a15e498841bda35611c20c9c01f023a46ec004868903fe146cab88d5a803f04748dd820f0fd601340c995b10236007c991811d06421a148dd87eb009a02c4a4881ff0012113a0ddc20f05424a820c9c11d0d1246ec3f5804d02260c840c9911b244609d43528c57064e41c20c9c11d0012115c8dd820f03fe1fac02692a11026176c505806307c243342ec83a91349047608e819324420b1408e868903760bfc0de9581025a071c0c9963103be15d48f78ca9193607fca1441dfab02154414d41bd85e2064a0dcc3d303a201ca0c9c11d21b206ec16d82f903be06f4345819308be1aa43f086cb28fd064e08e81bb05f206f42ec90d903be0b6c0c986a50af6189431e87c10f861eac3ee85e119560fcc0aa41938372047486c809d03260b6c17c81df037a1764312863d0f821f0c3d587dd0bc232ac1f9853f09722c2422f4193823a436410581df037a064c22f82d28327047486c820b03be06e404e81bd0af20c240c982d2861312e4169420b8372027431082b5038e4b3a0dcc11d21b2082c16281ff03be0e3c25d81bd29a214fc25c845f0d4213442bd919b0371084e1098309088a35ea184c62105410b168fa811c8417047410582f903750b0e041807f0561082e0ff87cf037a534429f84b90d42117c341922d09a201446c241bd926e0dec4b441bb87a204720c9c53f08c105b60718098826717bc28b822329a9047608e816d0d4a429c2938133200206ec94a8551032506ee34590ff07e61894169932502161ea4213879b0e2906e642c8316823b11f42a9852720ea1f6c08e890325290476352852708fa154c83a87db0f56367494686210fc21b2c2ec88f9214e15e40dc80950376400417e822d03fe04742f241bb895a497c94f863e83731a94293847d0aa641d43ed87ab1b3a4a3414490a7047a4bc40dc91a3200106e62a990750fc61e943f086cb0d1612b482485b70c7618fc24581b9037a06ec31383d4823b0fcc150811c82db05b429385d90a46082c35290a7038e0bf46a494172519082e29185270bb2400483a87db0fc21eac3dd86cb058a4c920b6c51f08fa1a9485381c70a4e176483a87db0f561df42b18cb3251a082c94a816d07f20bf499a85e52282127a105c6a508fa149c28f90750fb61eac2ec8cb3251a158c3f086cb11f2429c2bc802108363f24208830920020bf424f82c308aa082c116449f83ae570477843098bb212b492f85e11fa618fc0ff83f305b609c446f850282db147c352855f0d120c240eb92f1025a41c4778816d1c910246048849e800707fc10582130006179a1ddc59907763c9a1ccc321004602e474e429b8d120a6c1cc942084eb0c841a3820f0fd6550413a444f8d4a315c65587d91fce)) (q (ReplayFast.packedGroup 6 0x4c7c83388910a7e12fc20083c107a20974133835f0a4a563c3cf87c1297a1cf402c89bf041a27120f7c33f231d06f66f28cd28073000c00f80390012355c95c89c707f21672048c67b0fde414c04887f10f0606f422b92c11eca081ca9f40aba572159405541af816e110c17381fa8073036498f80dd00720f440a0825d06bd06b60a081ad035e48ca06ec00301b21ca462b801f0cf607bc61580dd09aa15f43f887830f2e271c2b589dc81bb4b2c0db872918ae30ac33d80dc83df1ca42af8c57001204b46ab85991856391a09bc1f70835000e00180d90d5e054498f83d3206e113c0d5813682a3471c98f815103f9000e1a2800281bb1b2483287fb19224e2c647409197222cb410386d0800f0fcc06e4003800603640488007217e4c02003d2cb23ea031c06286350012001c35b83d3035606bc1af956f045e15b486e83410c29001e31a81fb089200b42ed800681230364001803987a20f4c81b90508007036400f80030d0615ec04886a109a207bc01c82f9042608b2048c6830af6493413740038af619ec341924d0fde1dc400485f500c658c417c83cf0396024480d827103fe000c08981bc83fb544ca3441f980120c6209bc15106bd02ae2fa8e48807313449078683249a00e41968136807302aca13803883df0cac11781ef03f207f222bcb8b1916303c59485d90e0511563bc836284df17d413744538b3230ac7ec444fa0a20f4218cd22108c90c26103806c852b1f043fd829482ab1a7ca9240d982aa4fc418c8e4d0d5e113c06c8308866f133419b4309937e0c244e2444f93c2049c4e1431982aa1a7c18c90590a7e52f2162c2c526490cde3e99341066e1e043d785e48633055434f93f1063241642ad89c3137627141bf899a8633055412cd3f1089e1664a58825913c626841bf89ca84b317649f880090cf6114c184896b13a21a7c34084111b1a0c6419b845906c23c7c12c8fcc88a719ec4ed92631391113e4f081e30cf6273c4f683fd8a8e41b20aac01f001205541fe89c682ab05542b98683249a055422790ff07e6155400f89f113de17643488625264a1ea47f3879b271634941c385810fc9113e0aa801f13a627bc34b85730d0627742c6924d0cf627c4312912e8337066c4b64155803e05544f780d9138d11166be8c0482ab007c00489ef13ca1c84946857913ba161434885d90cf61fbc3649391298a44bc86987a70f3e0fcc316862f02aa48f48358199078a12bc21088cf11a21b7c2f790db16250ffe1fb87651b39048e010886b07fe048c28144418f521eac7f387c105290ff633d83fd172e0fe49c843fd87f20f821f5c5d90b850b1616287b087c319ec81487ef067e1dc43bf8b5e87ab12a4a5443c994ca2dea1ddd01916b20eb4528405587f201521d0c3bb15ca0e845ac43bb87560e7c581439198da2dec58f83658bb20d92184c4ad061103661fc908e800b03643178004871f0fe4580437f8d821eec3d387ff0f860a52193c79f0ff60b2a18bc5870de50c4634886250faa1cbc70743098cf60bfe3128cac85d31e6c36042d38a9a1a44208858720a90b2e2c38af521d90b163c184e4852b189414a42c3a1a24c9215fc6930b0e523c9e442ad8cf6167419f83848337531419f874c80ab12b490e8903271a15343af879f0f8256fc21c85b70c7e015406b83c9033650f2150c4a7243d0a662a684cb0b0e41a214ad3ab259109567898f15085233ca101cfdd18aa32420e3c67b20524e4419f8b96837b19ec3ea87af24be04745cb406381ba018c33d87d50f5e037492f81bd07ee2c5206ec67b01ba4e4459a41bd840e177c6598b6e81bb19eca089391172d01ee5b08b0f16ba01be256810a80c70fdc629401f8d4a007c031802501060054011807f015e02ec037821b102e01ec8dd90a7111204bc06e92c5013a21041c880011c320c44705407b803e018c0378015004a086c8dd81bd00f6018a0dec01f00c60054012806f043646ec06ec063003e01bc04082a12602222444c9571219901be0318009103a007c0318009102e0204980889900de0374a10406f80de018c004807b8d4a23e49628081260219ec2328847109a20b48b3880680df018c04080092602007c44c82e880c7018c00681bd00de58e403d8063037a4884037801f07c61a9c33d87f10fde1e0c06e894b2cc6251c266811d09ce0cdc2ef87ac81bb19ec3ea87af040e504408e925f09be270a037c06300f6007c037922104320274049c5730d06452a037c06300f6007c0de853f2442119403784870ae619ec06e80931282252436c890680df15cc341832900de0f448a58255013906f603d8063003e508491083e282f7081ca5540dd92b22584484916712c5027e33d90ce80f7018c006807b2c5e027c4b2807b013e007c4af896302f632ac266858501b905ee49e89590742508204fc07b003e486c4a3894b28420cf424c4093840e5044a67811c80f7024c229809300f6007c1f1809f0a7e081ca08811d07e6044c441922d06fd024e03d801f0c0901ee03d8093003e027a049c07b08a614fc1d582072822522408e407b803e01ec1508cab0fb6024c10183ab2841024e19492692602055c0ac92af207501ee031801f00f605ec3448cab0fc61e940498add15b648f42c281b72216538a049c94b129a1614a1090471f261284049417b80f632ac3f187a502f6) (q (ReplayFast.packedGroup 6 0x1a7c82c853f0d5e064c4b0895b12d225644b18665207254a20c9c00302f219ec1bb899d134a26142ec831d1b1a267a0c2c0030d3e0da400190d902f2248c00186af0d3e060c82c853f125e19ec4948937124e24c419385d9063a1f320c1c6910d262b120bdc7c1270616da0b2c39f131d053633d814d036e0f5c16d910082a3500457041458cf60e1209ad3351b6a1e0208bc321022e05941a5835d02670d848cc8363018a051208bc3210161036608b80d90d3e054482c853f026604d44df89e107f2497c3d887832682275209ac17b0cf656c44d0894d122e0b7437a8345136104ce0a8800302660c8498983210d3e02c68dd87eb024202c2099c11702a21a7c82c95b10d5e04cc9cf83212b1e1e2429f8363298a04d432c865d0bb252c428989ce82670364357869f026641620bdc69f20b214fc001817b158e176492f87a90f621e6c3c18183157a0fe4a4684e883072b1c190869f0d5e2b0c34b84111da217ba0bdc69f20b214fc001817b030624841d3818483072ab455883f90326497a0bdc0032b6227ec0bd818283271ec49e287ea82a3045c06c869f0006416429f81930336071c0de867b06ee0e9c0a8895e837b071c4ad899b075652f20c9c69f20b21abc0c981bc838f250c1bb893c832714fc00181790cf604cc1bb946f057e2582099c53f000626740c989a50d26161c3d485d908221e1c3cd8132837b000c5448179125205ee357869f20b214fc001817a835b15344cd419b82f22a240c281978a9a24b20c2c67b02a224b20c1c003125105ee33d82bf125d05e649989a106ee259208bc1ff2376045a0b2c531003b0d8c1b09697003901a603484be82b350e420041558d221a4c62d415187f20e120a6c67b271d036600680d8828324cc497893707fe24aa08bc0030071037634f8cf1206e42f41b1848306bd036698f8153000e185c0c180d9112247341e8864d260a000c10c80dc80a7419c340818527d2014c0a040d9800e185c98f81530d020364357811705ee190c9e681fb025e2084221857e828321649fb412f82820d7a08bc3d701b2001c30b815303060f440d6911481b3001c30b8153263e000c10c90670d3e1a042ae812f02a20bdc321864d260a4f340aa95ed0c1e49348e792a309ea16646ca91df029a045c1218a0101b205642d58a6882b33bfc689414d8b3205320a8c12f07ad053610c94b1007224147628e2102ca3aaa097c00319e202ae34f80ab046a041e24e81fc815700a4195845480c7018c05540dd807210049ae825481b33b0c1248cf6815734bc86a8d0480f7397c78c4063849609041278d16807305ec49082051279009e0fb88ec800f4c7c2fc8003803e000c4378003004e008c00a802500124fc434f800720b24bcc01c40078006001c004946b113247d4a2e8d9a800f000c00a800727e20024012802700464bcc34f90590073156c00a8027080e008c09780af0176406c041802510f2307c01c88412ba2205c40e935d043e081c12a4007800e4fc400180230012005405c80af03b6392c09480bd010a01fc013802525e613140318407108211b4228883a80c7001c00180bd017209642cf93a4800f4fc400180bd004e008c00a800920ce40cc00392c50ab604a42038841007302bc00a901b0176008c0418879183e06f2003c00300124fc405e80bb010a020c31a86110d6e18646c1800729e651240a84007817202bc7274003803e0024001800725964fc403140078006002400f80070072018ea1880632c621112031c39d073e2da201cc00700061a7c01c8e4d1006018a01cc0392c62001c00180638012294a02cd25f0c4a39ec92d87a90f560b1c7f387c1271618ec31e858b1ca900e6003800300122b4c194869f072e0d8caaf807b0d5e0e3a003c01f0006001c004803900b20be4b1890c7077501666db9221286628ba01cc00920ce48840a9848702e6171c23f4007a3ea000c0038009003e36dc1d083292602053401c8b91173228bc5728b9702b2055c312903b1716088c32d925b0f7e0a4201cd301029a007c1d5833b165a2cdc59a925f0c4a2ca432d87a8800f000c0048153090e224425f8009090e419c98f83c1003e05441e886af04ba098c1338b6508020d7c1fc852504aa1cf40cb833b231d000e00380d90006488406c91f50072007c06c8003001201646ab80630ae64c041e98345039211e2031c0091aae044c03183f3211e27ba031c57300121404031866d0ce219d430c823106c101660048059025a00e4001801f0bea32a4392806280b300e400f8009068a018a01cc00301b2488406c91f500060364833855b0782002400f867b00b23afc286958f0c4a1a443f787b71c1e1dc401c4059a0ce14fca5e8e4d20ce156c34080090cf6016416d872506ae1fbc36487a70f8202ac1038b7928fe2dda02cd0670ab6054c004812d1c9a19ec1c0809106ae1fbc3d380ab00b215b40fe40ab963a2c6c3608b1681231a043924059880207fc1038b6b174500e692f81ef070d001e96580d88007036496580d900720374001801f00b2001c95c85650366100410184bf1f65001e06c80390006037402c801f0012001c4e389ef0bb2071c26f84dd0335001e06c800301ba00e402c801f00120e8c04880072602055c93486a1020e0a0c30c80ab0afa0024a4d817908ea11cc8938cd6812302441c8405982c6) (ReplayFast.packedGroup 6 0xc4f440ff84923d3207ac69124ad01aea94878f00d5007e00f80dd800627aa055c0ab0006277a05fc003236902ee00190aa816312b417f40ab895a007c00180ab172a154c9448b928157007c9dc80030156154c4f540ab895a02ac1d593d905fe3252055cb2f25122cc2047c54d0b0e327414c930910021e243c584af094631bc876877d0f4218bc92e85b1022a4272041c58700ff16bc92a938a80d720043c587a10595008e0018ca0803f000c00f802313d2259c029c67f134603d44f3402380064fc4650401f803e086400f8e5b263d007e1e9801f004601ac0a991c707a22084a1c840100a5010e021873c80a74c7c321864905ee4fc49af8681249a4f340fd844700a501ae833855727e20f4417b80aa8047007c9f88022808709041248cf2803f007c18f402387a603741e8401f803e0f4498f825d025e419c2ab81530a7e000c1e99115036e007456f88910046318464082cf281100f683184ad13d1008e83290630b0a0efa00fd31f07a2097408383d2803b19f433f8b74800f21fc2384003803e001c4378083007a46ec0ff87eb0242046c01185770006007400686a10642001c342801f249a02fc4f885f709ae121402182f303d60c3c8718d36807b0074350802301060c84001803d04164c4a01ec3210c3609d48dd80110376023a00ec00301060074ad881170cd646ec0ff87eb0242046c01185770206001c342801f249a27c42fb8043007a083c05d806b045249a2035c61b00fe34dc8aa915f00d6370203fd563091900f62bb8685249a17dc0909137061e00f200ec14d0046020c190800300fe186c8dd820f003a19ac94395f3051901fe0a681030046020c19080070d0a000c00f91bb262607fc2b9924d13e201fc021cab300862b3203fc6850ae6493418785f7009a44dc01ec5fd1a6d008e04180b12376083c10b87eb0046121435083210d0a05e404180b12376083c10b87eb0046121435083210d0a077a011c083016246ec10781ff0fd6008c0818321000e000c00f801d0cd604ac2af8c57007a01fc2299203244608a4321817d22c101fe0bf807e807b020c3f5811323760c8410b81ff22360e5c00f8007007a03fa095c0832376040c003801f2b6205444d483a9123d02c604181030642000c0aa86a10162040c0aa812b01060c84001931303fe001c00f815d01060c84a6285d7115d055600380830006007c0aa95b123761fac0ff804d02264d9493481e701fd0556003801f02ba0554ac787fb13ca274c4d48665132d055600f800701060574816815183fe01fa0a6c7eb010504ae8dd80828207003404140ff8cf653143f7865d0bb21dfc63683cb09c502ee30d9286815f19ec3f4409f863a1a4c0a784cf21de567431187950f321eb43a385d723f5021658f81151435020e0418007003e25b2041c003000e429c01190d90006001c00f893b040a25541d5807f8206531202ac3ab037d003e440800f07e610ec9be4023800e007c01189f1000e007c0a689ee8047001c001801f1275001e02a80b900461a7c0018007064201fc7268e9c80ff02140118015004a46ec10d87eb0256003405c807f01063734ab992a92a950216357869f0731001e02a8015013e000c25d80af214a02ec0428083004a4c7c003823500c619243218610813f0154001880e80ab1a7c02a90590ab639343408003000e045c07f809f02a206f429f83f909c21e043bd87af0f0e05540c9818312c254a44b4418386ee39644d241519c9a000c34f90590ab6045c29f81bd02a20fe427087810f5e21f415c8e59164d05461fc84e10f021dec3d7878710fa05442f285d912a1054610281512a522b6204fc0030d3e015472690590ab6001c08b80ff0a7e1a040d689bd02a6027c0aac61f240a171c35c409f832e055404f84cf1375055656b8b7116ee3a847329528813f270c4c4831d02aa027a08bc321022e1fac00e820f237503fe02a8e4d00061a7c00381c701fe416429f81c9032624dc1fc85d90306138419b877b151e1e1ca9441c98d3e416486c855b0a7e1a040e48577249907261fc84ef0f021ebc9928a951df62a0a0e3c69f20b2156c001892c837b133426589c8835b257c1bb899a832f0814b1d41939262258c1bb899e830b0fec1f040d9a7424cd2069c20529d5015606c80d300aa1fac8dd820f042e0c8434f86810e5212140bcc275023602fa0a6c6910c4a10243e1863d0496168207ac3a5062101560a680550d3e034c82c800302f206140c9896912be14fc4ad83f90d0219ec0cb895d094e501c07a879f0a69065ea6393bf09de36244b141938d3e416429f8377133626941fc8e590f621e0c9a0899e830b000c491869f20b214fc001892d07f252f419e833b27aa179a0a6c0d921b2015606980d90512000c0a681791a9601540c28d8b06ee06b20c2c1bd06ee064c4cd40559a9605e44948197030a01545464185874a0596a5e892c829b034c06c90670a7e054c0a6896502ca26fc1fc82ac829b000c833853f02a606140a6896b20ce14fc0dec19312bd066e959865d178d0536102814d138a26541fc839f205105360a6839f1312064e1fc8903095a1d7cb088438830b24cc1448185151a2a5c02ac88700aa52f20c2c92d124e0e7ca5e40d381b2000c0c283210fd6034c01683210d3e1abc00e418581b21a7c001800706d2061400190d902f2))))) (q (q (q (ReplayFast.packedGroup 6 0x80449a41eb88ce044492241e981b644920f3c5cb03ce1b1425f41e7892e4f8433695fe83b705ac850959083a3150c99041b3a4a6417a0d0c003042105b60018977125e076c1b8800d1339035606a917481c727344e789ad137627441fc84a9021502160098009216a4fbc2e9808522be426a042c401010a038a09fc663034204fa071c5fb08022faa04ec00902fd004e9f790b50802174c9f785cd0d6e15dc009809d036642d45f58287252e402c07186430d4a0f4400193ac81c72fac321809d01c615447d883d100062d6a009c5cd0d6e42d49f785d3002605b40d98401010906ce809935b22bd0216042828682db4fbc2e9816d11c20a2c946416d83a242d49f7816d0366004c0ff85cd0aee355ca4f81e72ad60fbc539865d075a4f6c2f241e78792079c3d987390686000c18d8bd283cf367463641d182da42d49f78b8b16de2dec0e884cd07de1e043d78d9d172d05b60b68b9483a342d42e685771aad05b685a801303fe17342bb93ef036629dc6448c6b075a133408a84e70f0a1ce41a1800306362fc2009d3ef216a004c0b681b30802429c2e68577216a174c0e8812d1aae01cc7198e35086633420a6c14d212105b62e9808527de42d4200935f0339021692092968027004c32186b30b9a15dc9f780130c8642d420081b3025a355c71c4013a7de42d420085cd0aee1adc2e986570be606cc0b680131e2e079c0ce91e10dde0ad482080851c69079e85a93ef036610042e68577237a35fc6ab8e3482db195c2f981b3080205b414391bd1afe355c719416d9ee63c548f086ef056a376c0b68e3280274fbc85a85cd0aee1adc32b85f3036610042e98433084e004c7b8819d1e26478437782b51bb238bc0b6c293067e2b92009c5cd0aee4fbc2e991bd003605b42e686b7237a006c9f7900b216a06cc20082b503ce004c68594fb18a1079e80e85d283bf000ca7441dd92d60dac4d341db925e0db44b041c989ee31ca0e3c1f5072906f67f0861f261d06ee00c95f0835b39b473c41a1886610ac7c74085810a2b920cbc1930f524c920c9c6250d2a3f9c3cd92c906a20e1a0c4cf1d1e3610cc2138d0c830f255c3308922830703a4b2c40e381c64eca0bfc00304c105e60c8818d0202571a0bacf37049234ea0b4c003214505765f591c5034105560f6821f00124d920a9c2c3271504ee09d951e82a305444a182e305ba254a0a8c2df05ba269a0a6cda50a1504fe69e84271a7d04ce30f915500e60c0c15a412b8012438c8aa8073246e0d2c05980e90311047e4e2854313a1040e496892f0a8624a44978927126224ac496839d099e520a06fc41d083602dc06f4027804e106a04dc5770d0257448a5809a80a758ac4aa401f875a014a007cebf0c4a1432001c00f00062172007c1030d42003c1908361001e040c00f80030012047c00681170d5e4abc095861f219209d48dd818725520ac2095c00f001252dc095401f803e040c350800f0012000c4498116825f24e449082e11251040e007801f020504ae8dd800e823f1fac00741038012000c0818117852e27aa081c32100121a7c08b87eb023e04cc8dd401f801a003a00ec6250996104434b8f3320aa028c3c0877b0b2a12c43b187bb1fce1e1c21b81a325924e1c28a400f801e000c650800f003e000c00e81e9263d01fe1858da3084201a60b48ea702d2369c703403d807a3ed2029c5850b1100f66a78429085e3eaa011c1f725e900768da89ea801f008c001800f27e2327a007c053001e3934011803c801f008c007801d007b000c64f401d80a6000c4f489df027e1abc4e0854d13ce01fc2c289d6801f008c0018c9f003e014c357800313be27042a6801d007a4bbc9cd800f13ad00f62be80950c420bbc643888126ea01a200ec9df1382153400e92df007a44f41978a5a80a7040c00190ab00a6436400f41038206014a035c54700d5014e0298003004627a44e68c9f006227044f3812b294e26ca095c0230006007c0298c9f01571a047f540538006014c05584bf049a158c2fa8fd3027e27a2055c00300a6007c64f82f9049a158c0558163047a0a2404a857d116208b40f68123190e45242fa81dc80a7000c02989df13d226cc255800313be27342a389e90b0e01fc4f340538006277c4e6854713d21a7c4f38053290a270464e880080a702ac2be83b10246000c4f38003139a277c2c389e9003e02ac04a805300fe06dc250934709ee220206ec587017712b403f40ab8046000c4ef89cd25be151c029c003139a277c2c389e90b621e747f3948513cd008e8fa801f8046000c8558003004646d40558023003e4884001868909b60f0433c85a5211a3be402989cd0d42259c42b885b1232275c8a684cd13220c740ba40ab8046007c00189c12442000c02981f91399014e001908d0535008e00f8003004639344f5402380a6008c00189eb003e488400f8003006227040a98adf20ce14fc77c88311399014e05d80ab01ba000c00e93f1000627a452786c900a62d8c14a8b92820f189411340bb803e02ec72680dc817702ec081d3f101b902fe8618d95009209c205dc01f000602ec910908c817702ac00180bb13d6007c00190670a7e488400e8ef913d21f5436580bf106216741fa8c44817f319c29c8c3c8177000c00f809113d502ae00f8003006227aa00fc01f017e007c05d92cb0156) (ReplayFast.packedGroup 6 0x12432b96572061012686c86b30102000c2e284bd2192048417e81bd29ed007635686870d6614fc36395110896038c00e8ff508961af4250840100921634044841128963a647d5408993860fd47df401d8896038c200801d13b600744e289ed1d32104494c401d889612a404489c113ce0fd400e4089a6ba3eda024c9c913b226f438e89d6800302f400089552a221b1c4a4894712a251ec3c087af1b3a253a000c44b017a020402480bf0002027406a89f101e627ac183808908960fdc0839129203642bc0228db8820f002413883b31bbd03ce00480bd00a503560248009017a00040298089017a12a447189ea800302042258049017e002404483af0d8e580409680010a1a03cc4af836b067e266c08380d481e7020400486c7025a022400086b30a7e54441d781150e3e258206ac6ad0d0e1acc29f86c72a22012400480d52596271206ac0d512c225a41fa84112a46415206ac31b07ea32da024c3af017a0124079893b01aa1b1c3c1892d0cfa1fc2079c1ff06da03cca8886b30d8e1ab40ac853f28c21c7c4af40f3817a0274006896c8093022422580f3017a020433e804912761b1c496404982c201246ca8ca68093328c0248cae82c3094465391e1193103ce04483af089602f404086f50fe20b6c3c180d504a20914079816123c2012468a41619b7e095c66340f39a6e45546e140d592765444363892f28f624b205ec6a5013a0034040800302e2077a05ac77b1fce1e043dd86250d7e0d442f840818b4a058c910809d2a2202f40d086b30b9616fc20e8081056e000c0628149016a03cc85780d482b305b4004896081ab5834001816102ce0dc41b58159001205b449b880d01a9059eb06882312ee03544bf4161ac1a267441980d513490566b06896112d2206c06ac41119b23f3477481a50b260352090c003030d03ce910809d00061ab43378347030e488404e86ad0cde0d1c05e86b30342172c363857701e607bc13840f3a44202743568081016a02f433581a1059a0bd4806927f0985032e1b5897e8103000c05e9221013a1acc0d086ad0cde16fc2e58577241a059c04080cb016603cc0768e41180207ec0808121068e071c0b040cb800615dc05e9221013a068435985cb0d5a48340b380812a221b1c20e866f0b7e032c0ab81690322237c0ac871908c611aa0acc09d0006192c0ac8c0126a234dc54c936882d343ac0be84670692130c32581fa82cf063424480e703d5040e0018601285625b205ed22102d2059c25a80c9017a031c42f80b700060274a8886c70d5a19bc0d38315047234dc0fd9517068e0d240268103038f07741ca41a782ce15dc04e80030d66172c363868102d212d406380b7019200246008313034e45e40e1826d053e0aa40e38dc082d3059c05b857721d642bc3f68073226a04acab6809d0d021acc36381e702f1059e05b80c90aee000c0b486ad244219bc0b3839522f23f840fa8073083253da0fac169244203242bb9179016e10640fa8169244203240b3951103f648d4818955b24e2363a0fac00302d21ab491080c90cde059c1ca8fe10aee45e436380b703ea53dc0fd8347197e0776151936482cf05a491080032a2202dc06481dd02ce4d446008d3715320beca7c82d882cf544406f87ed1d16059a0fdc00326a23004a8c41dd82d21a042bb86b902d2032491080c70d0215dc0ee85d126a6002400195110d8e07d40b3841b01be00b40e182a70fe9059e910800302cd07d605b80c902b2102c18941dd82d2488435980030d8e15dc2e0849b03ea00240f781dc83eb031c05b80c9017a4d5440c831482d3488404ec09d02d107be8758178834306842bb86ad0cde5444001922103de517c1cb839502ae3f842d185d11a42073423782cd246a53dca8c41efa4420684a88841d0006077600582fa83431b1c2bb90eb03421bbc871800902f10686356866f03423a2c0ee41a18aee0684a1641dda1d655b4a888003083a059a0d0d0eb0aee000c8f2818f035203a48a4870d109209aa0b3c00b02cd05fe0ee898082ef18740bb8169274e05dc0b4800312ae320c49193e10d3a3a8c29f868112b62594ae787c50d8a24220bbc00312ae18744b4896707a20b6c17b8301060e08e449e80390432248c7508125044a1ecc0f7871b0c9a33ac129411b878205a207dc009034100de10081f5006e046c0bf8925041a39a201bc1f503f6080454c80371a82572c0fe403783ea07ec1008a991e7600dc7b5820b1d9e24a201bc1fb04022a6408981f505b600dc0db914f23aa39a473a8eb1153628c44fb90a9079a40bc3a886d30df235dc0bb4037845608040fd8a99066a07d479d8ed7006e374c6bb86d30e7e03ec734838281f72a646e991df256e03ec3fc9241051243ec3824037a19650bc7878289041200da105c0d70576453c8ea8e750e963ac2100c1f5041608040fd800a841b49040a3420b841607d4ae584ea841707d41058f2d21723b3a105d0f303f607d400582019e7609246a040fb81f62ea495b41fd9cd224920fdd235205a0134b1391fe83f329043128a3e83eb05fc9bb86cf26ee4de40fa95cd03f63d740fc95b704fa08da0fdc1f5153208dcae6947083f329e453d836b14f907d69bc81f504a2093c9bb8f0a83eb07d411b8239003202d485241f59a66092c9bb8d10830f515c0c341efac463c020f6c94f12ce)) (q (ReplayFast.packedGroup 6 0x21405d898e812326440938085131e02442c39241131502460a0898901222654042921d131d05060f58031024e05041f981d5130e15e4afa8113099201544a041d587ee0506042898f131a1614048899502a6264a048c1270d66049c0f580310be6009c8338140810b07544c280850122294a0eac00d024e0214340803107b60eac2bb91ef1281024600481e5004d02160428091024d02164c3899107ee07ac01881d5024e1f54a088941010a186c054899483d7002400681e7004d07a61ed800d272d079e4c281e580060dc44b741dd86da009a0eac67b132106961b58984824f265c001812712dd05061b6896e824f0dbc1ba81218062002401340f587ee0f52055c0ab01b30364726894881b303d44a380d907f24c944a840f5810a254c2ad895101ea0ba43d4932507e6492436d40f592a225141fb90de810b021400085f3004e000c1b6893e810b1a042d283350c3e028c2f981210602481466285c7010900e60318027926a03d401381e7125a24ac04481850061009e013893901ea24ac04489350206077449b40278112040c49a80f50d5e050401386172a2d009e07a81270a7e24dc49a86af028215cc49784111256022448281a5004e248401c821904f21252093c1e7126a19ec07a892b0fde1dc40ea808900620cfc09341d581ea02240188003124a0c6c081892b03ce24d449b85d91b3a39fc3d9892d0e7207741a1893903aa00e20d2c93503aa24da093d37b126903d604481e7126a19ec07a80390fde1dc492f893681eb07a449d862103ce24d4b1293a7125a049c49940898112435c07a4089801a24a449580f503ce24d40448933034a0794093892c834b079c49a867b0fe21e0cac787fb01ea203c17985db034a24943b785851261069607a8685126a56c41909491125a52fc497408983d603d4ae8893503ce03d40f28089125905960d28165126d069685680f482cb24d449581e70e4103d649b893501ea24b41fc81e7211d022628e808881eb00340d2800312760034494890501ea24d449c867b0d5e24bc0b289330bf21b1a0b2c5471b0103d6492800d125224d4357892f126e0ed40b289332caa161c2a380f483d724ec0f4c935013b000c04e41e783ce0034494839d124e0c8c1d392011241079e01883ad0756241449081e701e624cc34086c51256186c8e6893120ba24b20f3c031075a24141d589212ba203ca0efc00d0061077631b81dd127224c4267858d2bfa4e2c3fd87ab0f2615a499241d583aa0776357892e83ab187c0ea83ff12650756340925082cb24141d481650e4224aa0b2c411096e24141d483c10d2e14140ea81dd27de229c29f816483bb330c88441d5896e15d42ea87170a7e156c2c0875d1259071e0cc81e8837b0fd415041238af6048a0d3c003289d0276352809c834b000c115413b800604ea0d0c00328ad063600188d6830f35141248f3e826743a40994177a6ee3f8459f40a98d961dd43d78cb307ee175c29540a7814e091c05441518cfe504a097c151025d05a699287ab0f821ea47f386252592042c9c59331077a18f20b3c4a907ee236a084c34300060c6c4c1409d838a0272041c6a5020500c64b4810902ce1abc018896b02d22594256896128ca020a0b4c10902ce00c44b5855b12ce25a40b4866d0d3a493c4b083f321bd05a6084937f02cf257c0b3895d12ce0fec018896b0952042c4b441678212059c048818682cf04244af896702ce00c44b594c1243900c60bb803112be25744b3896902d225840b0d33527423672018c17712ba05844b28967009225a44b686910bb236742ad86af0f5225843cd841100623a8c2f78957044a248a0b0c44b02c2259a0c3c95f12c225944b4963d05a505f64b2816192ba01244b6896907fe05820b4c96712be0fec6ce87b10f0605a46c5934112c505a60248e4d12d901861fd85d9264a01843d5850682cf39344b240498d4a01220b0c6af12c104264b6804980920272083c50d082258a2079c09d001a040a042c5c90b7a021432940138b8e16f400940d5959e2a1453d8207154500e601c81ec804300848d840cd8006260a05fd01d0dde09da05ed5b929260422051c0010146000c4f280cd289a0b92051c01d0002000c356866f01460ee44c78395072e3f84aae81ac8147007405180010006513c356869d1396278435984110a7e0db449992cb13c64b243fe878b0a222752051c09300022592049c01d000200244998371001a2682024c003038a53a200ec01d013a000c4c181c512f9007600e8003000225ec3eb89770b0e01244c084ad010357f44bf404980060074000897b0fae25dc2c38eed0c2e25fc0ea8638803b000c4be8001270a0016001809d038a260a000c003017a00044c195110d661b1c35689770a7e25d4343897f0822132c00e9055208a16543c0877b0ec61eec3c3851512fa176438a80a3086e00142f7401d87f225f2000c0bd0102000448f95110d661b1c35689130a7e2444343891b082224641fc90550b1a2452000c001003a54443638049136a26b44d5871d13650126048801d813a003404e810323ea02f400089b912da0c6c0298093017a25b41d6867f0102355c0f840018002007402440898cf640a43f88bc703fe1e0c96e4049817a02742258081001a27ac1fb82f11aae04b42008e38803b000422586c70802007430f951103aa) (q (ReplayFast.packedGroup 6 0x16647e8401f83be0cd482c866d2442007c2b9806d16ce17fa036d0590cda007c3a4924f009e15cc91081df066a490409480292b6a53e42ff83d3017e01b44f380d9040e0622036c01f20b219b42b9922103be0cd42ff924f08c6473a009c681198a187c90283010b92004c32940618d6617cc0dc401f938648840ef800f20b20184910891b075a007c0df89b507122542030c1df248231f453a84cb0a86482200fc3ad0309003e00f800f20b219bc08983490a1a224400789b5003e003c82c866f02260d24286922100c2270c0de89e0803f003c00f90590cde044c1a486b300da17cc018836d126d01b608990590cde0d24018811320b219b427f83f3001e1d2427e86b7231253b400f866b0cfe246c4ec89ed13c226d42f494431326236c08c8c1112a1018692089cf001f1acc00785f301f5003e920800f00c24164337811306921acc33681070e9213fc1f9806d067a0cfc81489cc80eb01d40c183d6820f2dc4053cc5d0bf231648fa838d162d01b65c18b7f2b9e054a007c113001e416433780a6801f03ec7518061003e044c82c866d0cfe0c6c007806d231226fc0488c690bb2363462f406d801e03ec751806120b2044c3369241097e01b427f859929f2104432294b11f8501b64df809118820ffc634400f867e03ec751811320b219b499b922100c219bc1a486871222003c0368ef681f7009c0899059003e19bc1a4836d0061018607d813509960184910867d09b6007c82c866f02260d243439241063604541b680271d46246400781070bb2394209ac0612442490407d81151225018626d801f20b219bc08983490cd649048338061026a25940b08a8f044a05f4a958b7d0c2e0774adb8ffc83bb16647aa417d80c204d482c866f02260d244b2959902c349047518b8300de2dfa09ac061248204d475189cb139a2744037c3f900dd04d60ee801e80c3018407d801f09b6077475189e31d320b4a07dd0590cde044c053c3490061027e9bc83d080c31c7404889de803f4904833813502c2027c053801f022a28e45208061012228ea030c13520ce029c0b0801f022a29049208a3903f2027c82c866f02260d2407d868700c228d41c48309140d007e00f906712e9029e9108135013e4904833897703ea25ea04fd06712fd007e0b0867f026a044c82c866d2482419ca768749231213fc1f9801f17b228fc5e18bf317ce2f7c1d684ab1aaa3e6a00fd0590cda044c27e86b720ce46243a484ff29da058409a86870cd619bc920897b07e619fc00f8bdb14822f145f0809f174e4804579833f014d007e00f8091177d007e312867f09560bfc00f904c82c304d482c866f02260d24343866d2482419c5a28b470c4a05843a4918912ca2ce4ae7926082c3419c82c866f02260d2459d906720b219bc1a48b4524822cf438e8b42826b4164337811306921a1c359924120ce17cc0b08b3d168a2a145a1841102fa04d459d417da0b219bc1a4866d0e9246240be416182264164336924120ce05843a4918912f625fc4bb897d07fe25ca0b0d06702c207eca1c81f083f7419c0b08bcd179e49045e48bbd07fe26fc91081f183e228da0b0c6b30be64164337811306921a1c920906703f625dc08a86b30be64164343906702c228fc5e19221037a25ea0b0c11502c228f45e09221037a2f920b0c5430822132c33f85d902c20fe454e8db506721f420fdc115287227dc51f8a3901f6104409ac54307f204d20fad067012226020f8d0590cde044c1a4803120ce04544ba40fb9686045451e409d813a03ec02441ef8af616cc83581b70a7e06446cc808711b107b64b9897d12e20d6c49f41eb927207a64c08371134d079e00c807083cb014414741d5834a34b41248f2a834b091431441418c3e17cc9e740ff8a8e5482048c54701b900d672680351a521af48f18d5e806b39340048035012203fc7828f09084a3c1c88f8063011103fe00480ff00064ddc7978249004d03fe72685bf00060034004833502b2022412491f106ba3fdc0a38f2509a6002c1108f690a1e3db2048c0351c9a00246988d070b7e34d400191f106ba3fdc0a38ce102d900d67268009006a4a5c0488d071a7247c48c88d350d7634aa048c009085e2ffc7824085932207940428091024e03fc355869d0d3e264c4b7898f1316161c0a0899503aa059401885d903ce188c91781a483cf049c07f80850d3a264c4c7898b0d0e31bc3fe87a7269d07964c981410c2e26520eac16503ba00c20b2c00902ca089407b8f590a4206b20cac36b003903fe4c980ff032a07a44c88691131a19ec042898f0b0a44ba0cac99303ca261c0a089952872049a07fc1e5130e188c4c98127028226544c8861d01fe1e7c3d581950ca217cc0138ea1128243640f3419583ca264c0a08995024e03fc0ca864d0d5906563cf87ab024e264c0a089950c4626440f289870c3a193c2f980271d4225048fe81e681ff0754048853f010a263c2d785b1094212bc4c98141132a049c31189870c3a193c2f980270ca64f34048930503aa26449ab862f0c5a14fc042898f1056209c4c6819513121abc4c5841b0822166407f8d58832b1a441fc934126fa51dc3c081951b6a1b9420794e483ab02140ea898e83cb264c042898f13220ffc4c58091024e155c4c48085131e41744c64141810a263c0a081d58b0a26320a0c0910a7e) (ReplayFast.packedGroup 6 0x25f44b9940d0c3a1df43cf93232b06242a066c0050d4a03ea041c0050d4a010c0ef4005847a0334041823d0009020e00680828207000c4ba4101810603ee0218030800b001408b40e38c6e08f42fc801c81b315344ba40d5800625ea021c0d501c603641b68335047a000c4bf897d01f625d41fc8043127e0c040bb813303aa461403140fb80060db44be80d312fe1abc4bb83ff234625ca071c0d300060db44c080d9001e14fc4bf80bb0b0a02d206cc23d0341034e11e81a106da000c4bd800f06da000c726855b12ee25d4069897c81ab0db406640c3875619fca9094112b1e53142108214818316142c68bd480bf02d41b681df00bd02d6001897880bf000c02f40b18ab6003a054c0031851029e1d28a56812b000c1bd836f153d023e1b78bdc80fb0d2c5a491d680b30a8c0aa405393d602c44d480a7006221bc02989b900b20eac1d6839f12aa247c09380950181016605a807713e2029c018867f0fde1dc4ac787fb0f821edc058886913de041496485d90d224e2417f85ed2716010c0cf863c80a7029c01880590c36255405a89f10cfe014c0b3891e80a7023c053803100b2186c4aa83ab00a6112c05a89e5040601f439c8109022602a44e383fb25720512054c0a7006219fc5d881ee811f02c491089a880b301dc05a89f1016226a4053803110d202a41d583ad073e255448f812700060acc4c181ff13de496c112808f00b22792054c0b513e2029c018867f01521f5205ac0b113524b2c05381028163046c053c00d0275027e2349609032204040e440778006029c04f807706f20df445980091119029e03b8373013f027c006800300ee0714463836f1179027e03b8003013e230c45c83750012223a04fc07700060dbc461407d8cf61ad203bc0770006208c419807986d60dc4090407780fa21b4007855b107e003c29f8559001a01dc402816f2a2d01de03b86fb0efe00c408a84e30996211203bc07900ee2ad4018408f8a8249ba03ec85310da0034007853f00f2212c03e883f0aae2114267858321f21e543c5906910c101f6018807d00f2003c29f856f24321a0408a88050d8a0fd441c40758c4a030a036c3dd0902104a01cc2690071018687583ed2035010e1d58364803f3f94aed85ce80271ef4a7c8bea801f0034018801300ea029c19a90590cda1acc920800f249e13fc36d92f900da12fc0f0859903ee106c01e400f814e004c920811f014e004c03a8335001e007c910812d0085007e053801300ea490400f40439d3238d200fc1e10b323a647dc401380ea0cd482c866d0d66490483385f3016a007c00986dd09fe01b497c87cf03ee106c04f80630c9a010a009c01f016202d410286b30be601d419a800f20b219b4910924f0026018409682191c3a10c4666401f816202d410286b30be601d419a801f001e4164336924120ce023c910924f002604b410c8e1e811f0db40b68823103e25ec1ff808f12e61b6c4ba40b5816a1aca058c0d50d6501d635980b100ea035683385f312fa0db449a40b180ea029c4f44075814e02c4833898121b20f4483392410d6602c42f9807529f20cd410c80d50c9a0622058c6b306da02c405ac5f3004d02c61b6831b003e17641f980a7001e24e405885e50f661ce41a191f50756029c4a940b1803e17641f9833b178d029e00f80a707e602c40cb9241139a02d42c689d6816b02d492089cc816b007c9c587fd0f4e1e2c058862520b21a1c0d1841101c63492058c0a707e6007c05880b502a6042c2c084a10b9a42d42ba8400816b419c4be40b1814e0fcc00f924120ce189405888a1264902c65eb809117c902ae23184be814f02ac8339059001e029c00f8091016202d2061c6c9112d02d63368be52442493c51e8bcd075a150c41840b1803e104431280a70c6e416434386b320ce0c2437985f90b1a47d457640ab814e18dc00f86b32482419c2fc8bd723ea0e3457540a78c6e19fc19a801f0d66416433692410156030c31280b5012201b4053938d01620eac8fa8b208187462c35940b5a482419c06c80c281570cd400f800f0d664164343866d248203ec055806d137e02d463a80ffa1fa0cec05740b5882202d407f406da60a01b2057c193015d03fe2a193e281570cd483386b320b2007c1b680fb001e19b49209221249e02aa071c3550cba1462055c637066a04b4013919501be097c07f8411139a038c87e8207015503fe71183551bf103ee31b801f2482419c06c86250185036600790590cda49048339297082a067409e849305a20b5c26283cf01fa4884927835306a204b47f28df48187030c06c8fcb1f7a10946b540d981b23ebc2158d5281b3108c2188d5c8187106c35e841d017e00ac06382ed02960d547428e9b085a3a5205fc41b083a00b416a406d818613fa00fd241001e077c00f80bf1d46036403691f5166501b692081df003e02fc751800f01b203ec33f806d095a03fc4e7406d9d4647d403640fba3ea2caa06cc3ab01b206fc64640d9875619fc02a8c7d1926161c1fe40bf83be003c83380bf00aa2fb41b68aca817f007c0ef867f2482419c05f8ac7158a2a9406c839f0b75036605f9059150619bc9008aa8817f077c00790590cde419c05f8bed15e2081406c9201174903661cf811c817f0db40ef406d803e077c92083ad0756285c5998b231122151c2c384ad097e)))) (q (q (ReplayFast.packedGroup 6 0x42010c05924920082008c0590af615cc2bc80f707e613c48be801120b21664337869f009a07fc10e85f3097e4804028404d80b2416434f857909e2004407b857b07e6003c2b980270d6e06d40308fe1007200c416d867f008617cc026405180b2003c0eb9397001640a4a2d89de808f26744d089a7062e268a010c0f7249e13ec97c84ff0db6010c023805900121acc01091e104ca099c811404780b23a8c25f4021826e067200ad05900b100468cd85730032005400b8021003603dc00884ff0082106c023401180b2466c028804b20460b6c27c80270af615cc00c8015002e008400d801120b1013e7e18fd10856358a008c05907e603dc007866f0d3e0044018867f03423a8c026c64501b6029c1d69246808f006c027804d008e067481184bf0c9a0572083c00b0b2d04162ea95e1015d040e3b093dc820307cc062873481f70fd42a6934081f3187496940f78d5e0162034cda9197a10cc03440e3a85a1da43f640af8b9e14b42d1407580b2488400480b12c02038c05791f507c601d49488003138a270c87e8974815f002401880b12c02038c8fa833b015e01d207ace3f1c6e1084722407593d201d44f340af8006081c49f8953015e2542079d35d0d19038e2f9800081a303440ed40658c320192002c0050e61036e001817e804315e401040d988824c9206acfa31f0e3c3c7b58f3b047e3e42069c43d064a076499c8ae6819f17cc02c40cda7c2016201ac5f3008500be06d80348023004401740c38aea01fa05acef91d7e02b619f90fc815325f41b589a2800f1004028913f0aea188400340a79226133c48589131232246c18d869b07d5028645683d90ba9012602481e4813b0124199409580921162049c0490d89023e0248dfc81130124a814083809246aa03fc0490d7101ce024941f051d019606481ae80a70654018402780ca267c4eb807f004e014c0398043092e003a03fc053001e155c041407380fe01cc1fb89db0216276203fc02700fe01ca041c9c900e6009c4ea89d907fe275a03fc4a709523212013d221004d01f634e8077a7c2010a039c053004e22444d7406581520156002812080a7014c001805500ca07145ee406580ca002400181c529cd01960028095001a2a4202ac0050006014c0c680092995009e0358027006202a44cf4027800601540138171011d009e013805280ab01ac0138b8b02e22e12013c00f004e156c29f89bd00ca52f44eb402793aa003c02a8557137a0014013849713b2276c03789d680ab2724035803113aa01542c3800f0a7e0cfc4ec80bb13b643644eb80c3129501562c3800f0a7e276405d89db21b2275c02a894a80e319ec03a406b80120014044406580d600140328009155e0ea44ff406b801a019603283ad006101961f88a25014e29b453790d914e20ceca6940498d0a1a04024805280c718945f7405f918a3cca02cc09d00a5010e002802680771614afe403583320af40e38709006900de03b8168806b01dc05640058006001407b8082800b001401b823d0bf10016002803b06aa090401a823d0006010c1c58e612b960d340184043800a00ec1a88245030e404c7b7403b800a00d4001805900ca3cf469b81ad00be3b248a78e2500860a241528dc3019e00ecaae8eae80870164032823d1e7a0864006804280bf06dc1e9804380b2019479e8d37047a00dc1878035030e010c0184059806a00c402c8d23047a000c02f95cb246a002c79f405f835a001202cc00d0105010e14e800323fe002a01bc083001a00141ba8053010610fc041800506e2268c00180430d5e266c1fc803720b215644d0853f001606cc02f4043934a267493b876b024a1edc4a187ab0efa43246ce9335133215e44cd4037800a0dc44d280430106000c4d1823d0cde1a743558349133a49dc01b81251836151c4a193811341010e0028371134a020c00180930d661ab434e899d0b0e059201ac37b0085001603585a5006a00140698030806b08f4079800d00d608f4001801d00c600d481680592a86519c2fc897f12164e041b381ec80b3018c01a806b047a0164086932f205901660318035205a48d4026806b2a2e01648ff406380d6393411e800322aa01cc9af91b325ee01c487190e92692574c059801b025601f403f890a806b0034001806b019a156c08180d5006a42ec20080e3001605d201ac0d5006a018c006833500d639340ac8003047a0c3420e800b12fe104406c4035816a01ac06a823d019a156c00683351c9a0564aa180a103fe040c29f80030d26163407a843b006a2ebc071817505d6415207ac33500d639340ac858d000646fc3ca878b03a225fa050c00d0006033407c81e903fe035411e806b0ab6040caa190bb01c605d40d28ae701ea028207cc23d00d6156c081853f066a39340ac86930d0a000c30f805f267a45e49d395430b1a16e401e840d20aa038e1fa8d90806b003411e830f025e00d2066c00d00060cd40358e4d02b208f482c866d019a493c74f94f9001625c44bf814d027e104462680d926f203e2066c06b20b219bc19a800d1c9a056411e8003019a040a06ccd3d04923ce206ac00301ed03362a180370691020e11e810080d7020c00286a50086000c02f80d5019a1abc0ac80d900d625fa06cc00312e1033602f808301aa161411e80e3000607ac066810301b241744b884cd0006) (ReplayFast.packedGroup 6 0x51641194035939e2f9c01c85470b69008e00680f713360fe401a833d0335003e006805900d6010c018867f004617cc0a08ea3001e028c02989430a7e26741d595208047003403580310006036c036804706d625fc03880f712ee1044011800d00b201ac0018031008e0dac4bf80db00da01c407b89770822156c18b81a680e3000c0388974808f003403580db006201b44d28047133601c61fc810a808f003403589a501b6000c07b899d0822011c011c05f00463f0474385092bf9011e0068059134a03dc4ce84110ab6011a036c00d000602a2032c9d12bfa273a02fc01101ee53e41f44055801a016407b855b0ae60f944534051a6fe0162026c00d133601341b58b7916ee2dd420893310bb21bc2026c00d13362f445e7837f179901267268058806f003402c899b000601ac72694a28067000c4ba800d00f2266a007c07d00b1003602c8037008601d4006800f092e27a402c800d0086003c03a8497006e271402c806b001a00cc021800f00ea125c01b8ebf00aa14fc1fc84e90f021ebc77d91f512a500de02c804300ea00cc02a800f0a7e012402683f9006e066c1d68916809b014402689e680a3010c03a84ad13bd0136019891900aa19fc1d682fe8093010c006803300d601248fa83e68093010c03a800d137e12b402a867f05fe270a020c3f900bd00d61fc94ae8067016400683d3039e06dc0b18055001e14fc04980490aba14140138041247a16143cf87a10f461e9405d87530efa1d84365815101e60164256800f0a7e00349a08035086a30fc6c3845b0f72035c019808b0dae01b2020c3d3039e024c03b804d0c8a0102026c3d3039e00344df809307f20b02020c05907a6073c00689bf0082003c2ae8027270a024c03b80550a7e4d043c087830eea05444d8894d08b60acc30d827f010e1db413182b080971a4434989ce8093003403b89c507a6073c04981b700ee278c0138059001e14fc91e879f0efa03ec4db404180060f4c0e781b700ee0154042839f008201dc4c0897f00e225f2020c055073e01044f089e301fe277a020c05900aa19fc007853f20c62244322403d90160cfc03d403780b212b4007853f07f248e43cf817a806b16bc3ab8438801b003401a803d006e4d3402593ff01ca0f3a006c00d006f47d4021400d80b2003c01e800d0162010c96584f3015645e2006c043006e00349658952801b00dc02c803d07e600d4007800d016203dc29f8951129e25244a683e3082212b40818434806f000c02c8037008217cc07c4041807a00d400683e300620fcc0208059016200d401e83f3001a00c41f1867f01ee503c4ef89cd24c6279a020c67f13d2409c77d403780b2003c00680310cfe00d41f1803d09da02c407b8065206e33c44558fe52596191402080730d5601248be823b009a009c01b805080e7016401e9151006a02c467880f70d5a30043379621072e009c0428021029e3aea032c059001e0034018867f006a0f8c07b803d29f213dc1f980b10a7e442c322804100ca01cc20889d11396440c4d6407383c627b44f092e31369019671d8de102d63b92020c91b122624749318916807b01cc020805900e600d40588083008617cc01e84bf221a4d1433a810f072e016405880350be653240328ea9079d019602c80b10be612fc2bc8035299205cc032403d80b2009c01a80b101ee23f401e408380b203dc039800d006a07dc20d80b107a6010c2f994c9004e00f62cc803c80e701cc1eb805900e6010c356866d006a003405880f7060a0c1c04190eb233e037c80987ed04ee009c2cc84bf0c8a008407a8eeb1bd25724791408380b2010c18386ad0cda02c407b8091004e4d142cc84bf0105024602c8043263e47d401a800d03760f7c0e1407380b2010c8fa931f006a02c407b90371fca070420e83d1222a0c1c8868027007a03dc0e0802704b6007401bc0211cd500d602c8037006a15ec05880f70d5a19b428080730122038c1e981cb0302009c20b8101007b008401e409180ee01640398037016203dc0138599010700843228fd480ef4b2c02140738af601cc04183d080e701640588069812612fa01bc0370085010698283d0806f009c02c80030af602c400680f70042166401880bd00b2003c35593e107a247d444f82631cd60144026403580b215ec8bc80590af603dc01b931f017a02c4356866f29f2010c3b4934b259602ac0208fe1003a01a401a8353055d01a600e8395010a0ee46a2406199ce0d4c69e404180b200dc98f80f70af602f40d6801c806f016400786ab00ee016407b94f907e6003405885f9047a1da4001934b15a25834018804107a20be412e804d00a200dc4ef89e913ce02444e64037840e254c01b895080a324fc103897c809b100c4be898129a625fa020c059001e15ec35584ed23ea01ca010c58d004100e64e7858717cd00d674684291d25008e00895b9292613f2008c05900221aca010c5851395004602c857b0ae615e407b86b700224164336866b09fe010c00485f3004612fc20d819d0082406c05b84490dc5004602c8011006a01642bc917d09f2416433783492b6a15ec0078a1f0cd6575c45283f30d6e0084022934b10fe1054306402180b215cc0078579097e03dc82c869f0cde0d242bd81d7004e00c432280db0cfe029c923806905b6057c38680388023016401084f91146)) (q (ReplayFast.packedGroup 6 0xd4028866f016e01741cb4035802213f43368051023100ce07b811d00d600cc01a84a1085a0104001801900720092020c109006600d4219805f069e00dc84b825f00c100d6019810900be03dc00380c9023a01ac0079017006a0d3c01b909704be08ec0308431003205340128353096645f473e4035800e003c249811d202e017c07b806b000600dc01a814d1f2e273c3128008806b0474035809b0006001c00780270926047480b805f01ee00d45eb89e70b1a018c7e740358006009c07b8035078601ec072858d2bf900d60018027002203dc0db863f0f821eac01a80510cda13ec1f9932512fd00d63e487a50f7e3f9c060938b006900ce02f8007023a3e44019800f202e124c7e386bb1f9500ce02f8003000e00dc019806b023a128408c8039800642d404d897d1c2e25fa01bc01101ee04e2019ce8906a63e42017c42108220062016c4ad137e2f540208be48017006400583f9006d00962a38031003e009403980f501fe02c2012c3a506d62f948478be6803f2fa41b58046803303944e7800901b2002a009c5430099002e0728bd706d62dfa004c0e500262f6a003c10b023a107400c800b000e036c80f86dd003e06ac0018009047639a44bb897f130203744bd401f823652c402740078016006420e810d002a19bc00f80070aee3a0200fd03f035215d41cb840101a5001e20e800b00320434004811f047601ac055883d01de03a4134819d000e56d2005c01100320094001801f203e10747f2800a803f006408e801f005a517c007810702461912016c011004b049481f85a2803f006402a80a880330474078939b2116029400a866d003213ec23180c2803303c408e908b273604340168093023e36ac00a866f014a007c250806b00320e6c7f0812d004a39a404d807112fd009608b83b50066150c4bb4019823a422c0498109023a405c07880a52736043400f841d029a422c016802f004a0054337806b023e04a46d5839b1fc2006489a94592b6a09a200cc9cf023a03f48a98018805f04f4049811e805b04749cd810d01e2029400f9017083a002a012c11d273603c484581110185002e035803100160534a4380e48033035400c8f9708463e3200cc06b0c4a026a004d459001200640ce844d214a404412f8273026a01a2009c36b17050026009800901d603b46f580cf03cd004e001800901da003c0598025076e004a012c0290216052a009c013001203b40348009005a019413d4013802600240168065004a00bc216842704f63b72017c0650012004c0168ee7084209ec7704025801203ac07080290166004c07680e7005a00640128331011a041c03285fd0262042401c802f084209ec02d402f9d12378c71e8f7700ae05ac1e3802f017a129407c4039885a109c2d68038811b1754b038396807306642fe80290032040401889bf020e04c4046810501a238bc12f8038820f00b40128019059104164df8199011a03447158e23078e0d6403940d18332034408a962d1b9642cc0e3408d9cfa364c6fc913908960232080c5430a8e26fa073c065001203b405b802d04f6042c81980d381a601a202dcfb31c6a3ea47ba8ee11bba016c23d816b005d01a69e380691f1e108c7c24069885a109c7c14065801203b40078011002617542fe800d813600c4256810e8013002401680190509002600480b7005a40cc001800c8013000c05b802d2066004c00c8043019e002407b801100ca10140ce8105097d019605980130086033c00480f70052052c00880b7005a40cc5cd80270b36002c010814d020e0192004c0b7005a40cca2c819d001202bc0344009816e00b4819819d01ce02cc07e8009002600a400c815b026233e40934013805a02dc009810b083d004e07480f1020204cc07b8012826751640ce410181e203a40ce810128b1013e0278107820e35642138d66820f10cc7a8410181e203a40ce8101005a006443a85f8820300b408080b701ee107c07480f10026067400c8405019e04340838415002a19ac93f410781d203bc7f08528820303c407480b7005a5164819819c815f516401680190aee005407d8101020e02bc06980fd026617540e6901a8267006400a8101015e51640168577020e03ec06980fd026604740498602826702dc80d40af805a15dc00a810701f619bca2c8029004a006409b839702ae02bc0e68837203604cc0ce4137850251c2083d1c5020d04d600a80fb01a504ce2478491018e02dc0168025003251640868143203614ec07e82c901a5041eaa685cc81af038c1fc83f501ad0036006810681a700340694067801a019a097c00d0649036e00693588137003406d405981360162096c00d1bfd04ae0068cc282530034807405d801a0172093c00d1af1049645380588243003420c411f801a14ba08ecea300b1002e006800a82370034ae24119801a4bba08bc00d1835043e00681a6821b419c02c410ba4820162084c6b300b1040e355805882031a7c02c40fb8d3a016207cc00d14b103d60068c2e81cb00344ce40e3801a266a06bc00d182d02f60068a5e8177003461a40b1801a30b2055c00d03a502a600681d6814f00344cc4091801a268a045c00d121d021e00689a6810b00344d04083801a269203ec00d187101ee0068bb680ef00344b84075801a2ee2039c00d1765011e0068c30808b156c02c4039808a) (q (ReplayFast.packedGroup 5 0xc408780210076005404140018002001c02285a500d6010c05180050062033c28680b5196100162d280430146033c00f4001800e0114024806b0086004c00294f90002033c2b394590802023cada80090b96003c00c806b0062002c2148d09067e333a005ce2d067e3c32004c007008a0014200806b0aee027c04440058092001c002800b00120002005c6bd24e6363a004c043019e00140248007002615dc022806b004a16fc01680310012023c03f819101e60aac01e800a801301ac018806d000e01ac00980310086033c01284a1008a002400d893f12ea01dc1fc9440803701ac018801b00d600c402180cf015a007a016c043019e044c00fc007008a012429f806b003d00960038045009201ac007800b003200c4026806d07f2380a002c0130086001c02280490a7e01ac01280cf000a044c00fc00b0062013403684cb07f20b144bf801b86d6020a002c01f000e17042e580430092004c2bb804500d6040c067801b005a105c94b841b012a107405f846d013a11dc013818f01e60e4c7c48d3b1b9e3cdc7388cdb0016163c002402d8086033c00385c1008a012429f806b0059006e02180cf000e07342e08049008a14fc035801b005b002c018804d00da0fe4405833d2812009a00dc41b0036016200fc0130086007c012c0070b96003c0e680491192107405f80c929ee0484044401f800e172c007804300d6033c00cc09b0952024c05383b512e5004e0218577000e011402485a500d643ac06f80a3006240f4067806d001601341fc801302f21704377803c8027001c875804500d645442b393470801001e0218003021600640728013000e020c04884110bb2189401f863a8033001c009806b00620e9433f82ff0195005603c8080802701ac08e809a800f042c003401180a6020a004c06b0135001e00184a1000e047403580250012174c2ea8109115a005493880110aee19bc0ce91e10016099c009806901a63b3c0d880d700b500260258033001200c400f8625005e006401692c90ffa1e9c2f585d913bd00662168018805b00b405880ff00e500b61e2836b1dce017c01640098066012c25084ad001210442a38587006e00d41e2807501760d441a985d90bde1e3428b40379dce49c4777403580d249c4a2d4033806200cc1b58be7095a2fca019c07d095a03d2012c06b023a128400380a1001900660128018800f000c003811900d6047401980490016004c0268007018e03240958149013600c4057806d04760fe4734897f01b201da019c11d00d603dc008805f0066000c01b803900a219b427e84fb0dde0fcc01a8019025e04fc80b814c807304640034035800e) (ReplayFast.packedGroup 3 0xc0358007000200c403680f70a7e002c1b580230105000600380010292031406380b91fca56e493a80050316169c2bd855c800b00040a3802b0292031c20f8005002e00a46f68fe52b7249d403580671b5e00c4485836b011500160038001028e052400b80b3012e026431091cf01861572000c005000e14fc0358031001600041b580e28003010c00480fb019a00040068083010a02440378086801b01ac01880070a7e00141b5800b80ee25f44ba83a52979002600380010aba001603580f700860014067801100a600740728411001202fc0d640099cde3a32002c06b000203dc006809b004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34559 : (runProg 6 (evenMask 217) (s34559,get4 s34559 0) p34559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34559 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,(R Z4915 u114 114),Z875,Z875⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5516 u115 115),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u117 Z2746 117),(R Z7059 u95 95),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4099 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5066,Z1060,Z1060⟩,⟨(R u7 Z1990 7),(R (R Z5817 u109 109) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7267,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4704 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5232,Z1223,Z1223⟩,⟨Z2187,Z6788,Z2187,Z2187⟩,⟨Z3458,(R Z7499 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R Z4810 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 Z1416 28),(R Z5385 u115 115),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3712,(R Z7730 u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3990 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u114 114),Z4941,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1819 36),(R Z5612 u115 115),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2818 126),Z7092,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4212,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5095,Z1108,Z1108⟩,⟨Z2030,Z6041,Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R Z7298 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R (R Z4751 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1265 121),(R Z5279 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,Z6815,Z2222,Z2222⟩,⟨Z3524,Z7557,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4831 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1509 62),Z5422,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2452 u127 127),Z6924,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3760,(R (R Z7792 u52 52) u95 95),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4012 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z972 28),Z4963,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,Z5714,Z1898,Z1898⟩,⟨Z2910,(R Z7156 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z328 71),Z4306,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5157 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z6723,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7395 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,(R (R Z4770 u12 12) u76 76),Z538,Z538⟩,⟨Z1305,Z5320,Z1305,Z1305⟩,⟨Z2243,(R Z6852 u95 95),Z2243,Z2243⟩,⟨Z3586,(R Z7604 u95 95),Z3586,Z3586⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4862 u12 12) u76 76) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,(R Z5458 u114 114),Z1606,Z1606⟩,⟨Z2487,Z6963,Z2487,Z2487⟩,⟨Z3827,Z7823,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4031 u12 12) u76 76) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1008,Z4989,Z1008,Z1008⟩,⟨Z1953,(R Z5768 u114 114),Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R Z7213 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z5203 u115 115),Z1197,Z1197⟩,⟨(R Z2157 u46 46),Z6753,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4790 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5345,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6874,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3654,(R Z7659 u95 95),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5485 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7017,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3977 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z4923,Z885,Z885⟩,⟨(R Z1763 u114 114),Z5535,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u117 Z2758 117),Z7064,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z267,Z4128,Z267,Z267⟩,⟨Z1076,Z5075,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z5826 u109 109) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7274,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4735 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1227,Z5240,Z1227,Z1227⟩,⟨Z2196,(R Z6797 u95 95),Z2196,Z2196⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4816 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R Z5394 u109 109),Z1447,Z1447⟩,⟨(R u63 Z2409 63),Z6898,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3718,(R Z7773 u95 95),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3994 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z4946 u114 114),Z940,Z940⟩,⟨(R u36 Z1825 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2833 63),Z7120,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R Z5110 u115 115),Z1118,Z1118⟩,⟨(R u36 Z2042 36),(R Z6162 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7303,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4755 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5290 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6828,Z2226,Z2226⟩,⟨Z3545,(R Z7579 u95 95),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4836 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1516 62),Z5429,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2461,Z6928,Z2461,Z2461⟩,⟨Z3775,Z7799,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z4969,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1919 u109 109),(R Z5730 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2917,(R Z7168 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z332 71),(R Z4350 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5175,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,⟨Z3331,(R Z7421 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4775 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5327,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,Z6857,Z2248,Z2248⟩,⟨Z3606,(R Z7610 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z794,(R (R (R Z4868 u12 12) u76 76) u109 109),Z794,Z794⟩,⟨(R u28 Z1618 28),Z5464,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2495,Z6978,Z2495,Z2495⟩,⟨Z3831,(R Z7828 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4041 u12 12) u76 76),Z179,Z179⟩,⟨(R Z1017 u92 92),Z5022,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1969,(R Z5776 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z7223,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4592 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5209,Z1205,Z1205⟩,⟨(R Z2162 u46 46),Z6759,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3415,(R Z7472 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R (R Z4794 u12 12) u76 76) u115 115),Z657,Z657⟩,⟨(R Z1393 u95 95),Z5350,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6879 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3665,(R Z7698 u95 95),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5491,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7028,Z2632,Z2632⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3981 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,(R Z4929 u109 109),Z901,Z901⟩,⟨(R u36 Z1773 36),Z5570,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7074,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z290,Z4154,Z290,Z290⟩,⟨Z1087,(R Z5080 u109 109),Z1087,Z1087⟩,⟨(R u71 Z2012 71),Z5850,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7284,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z436,(R (R Z4741 u12 12) u76 76),Z436,Z436⟩,⟨Z1231,Z5245,Z1231,Z1231⟩,⟨Z2210,Z6802,Z2210,Z2210⟩,⟨Z3500,(R Z7536 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4820 u12 12) u76 76) u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1472 u61 61),Z5401,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),Z6909,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3733,(R Z7778 u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3998 u12 12) u76 76),Z35,Z35⟩,⟨Z948,Z4952,Z948,Z948⟩,⟨(R u36 Z1833 36),Z5635,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u117 Z2854 117),Z7146,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R Z5122 u115 115),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2049 36),(R Z6394 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3121 u92 92),(R Z7366 u95 95),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z491,(R (R (R Z4760 u12 12) u76 76) u109 109),Z491,Z491⟩,⟨(R u121 Z1280 121),(R Z5301 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6834,Z2235,Z2235⟩,⟨Z3550,Z7584,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4852 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,(R Z5435 u109 109),Z1554,Z1554⟩,⟨(R (R Z2477 u46 46) u64 64),Z6938,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3782,Z7804,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4022 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z987 28),Z4977,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1931,(R Z5741 u114 114),Z1931,Z1931⟩,⟨(R Z2926 u128 128),(R Z7179 u95 95),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4463,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5194,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,Z7441,Z3353,Z3353⟩⟩,⟨⟨Z620,(R (R (R Z4779 u12 12) u76 76) u115 115),Z620,Z620⟩,⟨(R u28 Z1346 28),Z5333,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2256 36),(R Z6861 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3615,Z7624,Z3615,Z3615⟩⟩,⟨⟨Z804,(R (R Z4873 u12 12) u76 76),Z804,Z804⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5470,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2504 u128 128),(R Z7004 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3839,Z7843,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4053,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),(R Z5033 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,(R Z5793 u109 109),Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z7257 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4644 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R Z5217 u115 115),Z1210,Z1210⟩,⟨Z2167,Z6767,Z2167,Z2167⟩,⟨Z3427,(R Z7484 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4800 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1399 28),Z5373,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2321 u61 61),Z6885,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3672,Z7705,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4901 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5497 u114 114),Z1706,Z1706⟩,⟨(R Z2638 u52 52),(R Z7034 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3986 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u114 114),Z4934,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5606,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7083,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z295,Z4192,Z295,Z295⟩,⟨(R Z1101 u54 54),Z5088,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2019 71),(R Z6021 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7288 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,(R Z5271 u114 114),Z1235,Z1235⟩,⟨Z2215,Z6810,Z2215,Z2215⟩,⟨Z3506,Z7543,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4827 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5415,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6918,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3741,(R Z7787 u95 95),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4007 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u115 115),Z4957,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5644 u115 115),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2888,(R Z7150 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4263,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5142 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z6714,Z2071,Z2071⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7381 u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4765 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1291 28),Z5316,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2239,Z6838,Z2239,Z2239⟩,⟨Z3570,(R Z7598 u95 95),Z3570,Z3570⟩⟩,⟨⟨Z762,(R (R Z4857 u12 12) u76 76),Z762,Z762⟩,⟨(R u63 Z1566 63),Z5440,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2481,Z6951,Z2481,Z2481⟩,⟨Z3787,Z7812,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,Z4984,Z1000,Z1000⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5755 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),(R Z7200 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4524 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1177 u95 95),Z5199,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),Z6748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,(R Z7458 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z631,(R (R Z4785 u12 12) u76 76),Z631,Z631⟩,⟨Z1358,Z5338,Z1358,Z1358⟩,⟨Z2274,Z6866,Z2274,Z2274⟩,⟨Z3647,(R Z7630 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z808,(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),Z808,Z808⟩,⟨(R u1 Z1663 1),(R Z5476 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3858,(R Z7849 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4083,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),Z5057,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),Z5799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7263 u52 52) u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4683 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1219,Z5225,Z1219,Z1219⟩,⟨Z2180,Z6780,Z2180,Z2180⟩,⟨Z3452,Z7493,Z3452,Z3452⟩⟩,⟨⟨Z679,(R (R (R Z4805 u12 12) u76 76) u109 109),Z679,Z679⟩,⟨(R u28 Z1407 28),Z5379,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3679,Z7723,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z854 65),Z4907,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1726 36),Z5512,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7046,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z4919,Z877,Z877⟩,⟨(R Z1760 u100 100),Z5518,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2748 117),Z7060,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4112,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5068 u115 115),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),(R (R Z5818 u109 109) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7270 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4724,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5233,Z1224,Z1224⟩,⟨Z2188,Z6789,Z2188,Z2188⟩,⟨Z3469,Z7508,Z3469,Z3469⟩⟩,⟨⟨Z691,(R (R Z4811 u12 12) u76 76),Z691,Z691⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5387,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,⟨Z3713,(R Z7769 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3991 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z4942,Z917,Z917⟩,⟨(R u36 Z1820 36),Z5615,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2825,Z7100,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4215,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1109,(R Z5096 u114 114),Z1109,Z1109⟩,⟨(R u36 Z2035 36),Z6057,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3069 u115 115) u127 127),Z7299,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z484,(R (R Z4752 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1268 121),(R Z5280 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z6816 u52 52),Z2223,Z2223⟩,⟨Z3531,Z7558,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1510 62),(R Z5425 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6925,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3761,(R Z7793 u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4014 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,Z4964,Z973,Z973⟩,⟨(R u117 Z1900 117),Z5715,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2911,Z7158,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z329 71),Z4319,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5158,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z6725,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4771 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1313,(R Z5321 u114 114),Z1313,Z1313⟩,⟨(R u36 Z2244 36),(R Z6853 u95 95),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3589,Z7605,Z3589,Z3589⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4863 u12 12) u76 76) u115 115),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 Z1611 28),(R Z5459 u115 115),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2489,(R Z6969 u52 52),Z2489,Z2489⟩,⟨Z3828,Z7824,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4032 u12 12) u76 76) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1009,Z5010,Z1009,Z1009⟩,⟨Z1962,(R Z5769 u115 115),Z1962,Z1962⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7218 u95 95),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,Z5205,Z1200,Z1200⟩,⟨(R Z2159 u46 46),(R Z6755 u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,(R Z7466 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z652,(R (R (R Z4791 u12 12) u76 76) u109 109),Z652,Z652⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5346 u114 114),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6875,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3656,Z7662,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4886 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5486 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7018,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3978 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z891,Z4924,Z891,Z891⟩,⟨(R (R Z1764 u100 100) u114 114),Z5540,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u117 Z2761 117),Z7068,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z268,Z4130,Z268,Z268⟩,⟨Z1077,Z5077,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R Z5830 u109 109) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7275,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4736 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,(R Z5241 u114 114),Z1228,Z1228⟩,⟨Z2198,Z6798,Z2198,Z2198⟩,⟨Z3473,Z7518,Z3473,Z3473⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4817 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1449,(R Z5395 u109 109),Z1449,Z1449⟩,⟨(R u63 Z2411 63),(R Z6899 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3719,(R (R Z7774 u52 52) u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3995 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z4947 u115 115),Z942,Z942⟩,⟨(R u36 Z1827 36),(R Z5630 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2834 63),Z7121,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4231 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,Z5116,Z1121,Z1121⟩,⟨Z2044,Z6213,Z2044,Z2044⟩,⟨Z3105,Z7317,Z3105,Z3105⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4757 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1276 121),(R Z5293 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,(R Z6830 u95 95),Z2232,Z2232⟩,⟨Z3546,Z7580,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4849 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1518 62),Z5432,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2463,Z6932,Z2463,Z2463⟩,⟨Z3776,Z7800,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4019 u12 12) u76 76) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z981 28),Z4972,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,(R Z5732 u114 114),Z1924,Z1924⟩,⟨Z2920,Z7173,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z333 71),Z4360,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R (R Z5178 u114 114) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,Z7436,Z3335,Z3335⟩⟩,⟨⟨Z545,(R (R (R Z4776 u12 12) u76 76) u109 109),Z545,Z545⟩,⟨(R Z1339 u94 94),Z5329,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2250 36),Z6858,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3609,Z7613,Z3609,Z3609⟩⟩,⟨⟨Z798,(R (R Z4869 u12 12) u76 76),Z798,Z798⟩,⟨(R u28 Z1623 28),Z5466,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2498,Z6985,Z2498,Z2498⟩,⟨Z3833,Z7829,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4042 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1018 u92 92),(R Z5029 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1971,(R Z5777 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z7224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4596,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,Z5213,Z1206,Z1206⟩,⟨Z2163,Z6761,Z2163,Z2163⟩,⟨Z3422,Z7480,Z3422,Z3422⟩⟩,⟨⟨Z663,(R (R Z4796 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1395 28),Z5363,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6880,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3668,(R Z7701 u95 95),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z7029 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3982 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z902,Z4930,Z902,Z902⟩,⟨Z1791,(R Z5575 u114 114),Z1791,Z1791⟩,⟨(R (R u117 Z2770 117) u125 125),Z7075,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z291,(R Z4168 u114 114),Z291,Z291⟩,⟨Z1088,Z5081,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R (R Z5854 u114 114) u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7285 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z440,(R (R Z4742 u12 12) u76 76),Z440,Z440⟩,⟨Z1232,Z5261,Z1232,Z1232⟩,⟨Z2212,Z6803,Z2212,Z2212⟩,⟨Z3501,Z7539,Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R (R Z4821 u12 12) u76 76) u115 115),Z705,Z705⟩,⟨Z1490,(R (R Z5403 u114 114) u115 115),Z1490,Z1490⟩,⟨(R u63 Z2418 63),Z6910,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3735,(R Z7779 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3999 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,Z4953,Z964,Z964⟩,⟨(R u36 Z1836 36),Z5636,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u117 Z2855 117),Z7147,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4255,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),Z5125,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z6429,Z2058,Z2058⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7367 u95 95),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4761 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1282,(R Z5304 u115 115),Z1282,Z1282⟩,⟨Z2236,Z6835,Z2236,Z2236⟩,⟨Z3564,Z7585,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1557 63),Z5436,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6939,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3783,Z7808,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4023 u12 12) u76 76),Z87,Z87⟩,⟨(R Z993 u52 52),Z4981,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1937,(R Z5745 u115 115),Z1937,Z1937⟩,⟨(R Z2928 u128 128),Z7185,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5195,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6741,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R Z7454 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z625,(R (R Z4781 u12 12) u76 76),Z625,Z625⟩,⟨(R u28 Z1347 28),(R Z5334 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2259 36),Z6862,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3620,(R Z7625 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4874 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5471,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2505 u128 128),(R Z7005 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3840,(R Z7844 u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4055,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1023,(R Z5034 u109 109),Z1023,Z1023⟩,⟨Z1975,(R Z5794 u109 109),Z1975,Z1975⟩,⟨(R u121 Z2962 121),(R Z7258 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4651 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1213,Z5219,Z1213,Z1213⟩,⟨Z2173,Z6774,Z2173,Z2173⟩,⟨Z3428,(R Z7486 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4802 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1401 28),Z5375,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2386 126),Z6886,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3674,Z7707,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z849 65),Z4904,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5500 u115 115),Z1712,Z1712⟩,⟨Z2710,Z7037,Z2710,Z2710⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3987 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),Z4935,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5608,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7084,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z296,Z4200,Z296,Z296⟩,⟨(R Z1102 u54 54),Z5089,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2021 71),(R Z6022 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z7289,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,(R (R (R Z4746 u12 12) u76 76) u115 115),Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5272 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6811,Z2217,Z2217⟩,⟨Z3515,Z7547,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4828 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5418,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2449 u109 109),Z6919,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3756,(R Z7788 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4008 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u115 115),Z4959,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1871,(R Z5645 u115 115),Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7153,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5145,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z6715,Z2072,Z2072⟩,⟨(R u63 Z3231 63),Z7389,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4766 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1299 28),Z5317,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2240,(R Z6848 u95 95),Z2240,Z2240⟩,⟨Z3581,(R Z7601 u95 95),Z3581,Z3581⟩⟩,⟨⟨Z773,(R (R Z4859 u12 12) u76 76),Z773,Z773⟩,⟨(R u63 Z1568 63),Z5441,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2482,Z6952,Z2482,Z2482⟩,⟨Z3789,(R Z7813 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,(R Z4985 u114 114),Z1002,Z1002⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5756 u115 115),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7202,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4528,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5200 u109 109),Z1182,Z1182⟩,⟨Z2136,Z6749,Z2136,Z2136⟩,⟨Z3382,(R (R Z7459 u52 52) u95 95),Z3382,Z3382⟩⟩,⟨⟨Z646,(R (R Z4786 u12 12) u76 76),Z646,Z646⟩,⟨Z1381,Z5341,Z1381,Z1381⟩,⟨Z2280,(R Z6867 u52 52),Z2280,Z2280⟩,⟨Z3649,Z7639,Z3649,Z3649⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1666 1),Z5478,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7011,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),Z5058,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7264 u95 95),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4684 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1220,Z5228,Z1220,Z1220⟩,⟨Z2183,Z6782,Z2183,Z2183⟩,⟨Z3454,Z7494,Z3454,Z3454⟩⟩,⟨⟨Z680,(R (R Z4806 u12 12) u76 76),Z680,Z680⟩,⟨(R u28 Z1409 28),Z5380,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2393 126),Z6890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3707,Z7724,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),Z4908,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R Z5513 u109 109),Z1729,Z1729⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z7050,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3975 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,Z4921,Z879,Z879⟩,⟨(R (R Z1761 u100 100) u114 114),Z5519,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u117 Z2755 117),Z7061,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),Z5073,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),(R Z5820 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7271,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4733 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1225,Z5236,Z1225,Z1225⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩,⟨⟨Z693,(R (R Z4813 u12 12) u76 76),Z693,Z693⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5391 u109 109) u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u63 Z2404 63),Z6896,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3715,(R Z7771 u95 95),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3992 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z4944 u109 109),Z926,Z926⟩,⟨(R u36 Z1822 36),Z5618,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2830 63),(R Z7105 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4216,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R Z5097 u115 115),Z1114,Z1114⟩,⟨Z2038,(R Z6065 u95 95),Z2038,Z2038⟩,⟨Z3071,Z7300,Z3071,Z3071⟩⟩,⟨⟨Z485,(R (R Z4753 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 Z1270 121),(R (R Z5286 u109 109) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6824,Z2224,Z2224⟩,⟨Z3533,(R Z7562 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1513 62),(R Z5426 u115 115),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3762,(R (R Z7794 u52 52) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4015 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z975 28),Z4966,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u117 Z1903 117),(R Z5719 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2914,Z7164,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z330 71),Z4334,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5160 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z6726,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3322,Z7408,Z3322,Z3322⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4773 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1322,(R Z5322 u115 115),Z1322,Z1322⟩,⟨Z2245,(R (R Z6854 u52 52) u95 95),Z2245,Z2245⟩,⟨Z3591,Z7607,Z3591,Z3591⟩⟩,⟨⟨Z787,(R (R Z4865 u12 12) u76 76),Z787,Z787⟩,⟨(R u28 Z1612 28),Z5461,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2491,Z6974,Z2491,Z2491⟩,⟨Z3829,(R Z7825 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u12 12) u76 76),Z141,Z141⟩,⟨Z1012,Z5019,Z1012,Z1012⟩,⟨Z1965,Z5772,Z1965,Z1965⟩,⟨(R u121 Z2949 121),Z7219,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4566 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,Z5206,Z1203,Z1203⟩,⟨Z2160,Z6756,Z2160,Z2160⟩,⟨Z3390,Z7469,Z3390,Z3390⟩⟩,⟨⟨Z653,(R (R Z4792 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1391 u92 92),(R Z5347 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6876 u52 52),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3658,Z7668,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4887 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5488 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),(R Z7020 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3979 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z892,Z4926,Z892,Z892⟩,⟨Z1765,(R Z5546 u115 115),Z1765,Z1765⟩,⟨(R (R u117 Z2766 117) u125 125),Z7069,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z269,Z4131,Z269,Z269⟩,⟨Z1079,Z5078,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7276 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4737 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1229,(R Z5242 u115 115),Z1229,Z1229⟩,⟨Z2204,Z6799,Z2204,Z2204⟩,⟨Z3495,(R Z7532 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4818 u12 12) u76 76) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1461,(R Z5398 u115 115),Z1461,Z1461⟩,⟨(R u63 Z2413 63),Z6900,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3721,(R Z7775 u95 95),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3996 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z4949,Z943,Z943⟩,⟨(R u36 Z1829 36),(R Z5632 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2842 63),(R Z7138 u95 95),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4243,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),Z5117,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2047 36),Z6245,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7329,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4758 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6831,Z2233,Z2233⟩,⟨Z3547,Z7581,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4850 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1519 62),Z5433,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2472,Z6933,Z2472,Z2472⟩,⟨Z3778,(R Z7801 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R Z4973 u114 114),Z982,Z982⟩,⟨Z1925,(R Z5733 u115 115),Z1925,Z1925⟩,⟨Z2923,Z7174,Z2923,Z2923⟩⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5185 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7437,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4777 u12 12) u76 76),Z599,Z599⟩,⟨(R (R Z1340 u92 92) u94 94),Z5330,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 Z2253 36),Z6859,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3611,Z7615,Z3611,Z3611⟩⟩,⟨⟨Z799,(R (R (R Z4870 u12 12) u76 76) u114 114),Z799,Z799⟩,⟨(R Z1630 u64 64),(R Z5467 u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2501 u128 128),Z6988,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3835,(R Z7830 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4043 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1020 u92 92),(R (R Z5030 u109 109) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1972,(R Z5781 u115 115),Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R Z7225 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4599 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1207,(R Z5214 u109 109),Z1207,Z1207⟩,⟨Z2164,(R Z6762 u52 52),Z2164,Z2164⟩,⟨Z3424,(R Z7481 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z664,(R (R Z4797 u12 12) u76 76),Z664,Z664⟩,⟨(R u28 Z1396 28),Z5366,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6881 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3670,(R Z7702 u95 95),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4895 u12 12) u76 76) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R (R Z5494 u114 114) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z7031,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3983 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z904,(R Z4931 u114 114),Z904,Z904⟩,⟨Z1802,Z5598,Z1802,Z1802⟩,⟨(R (R u117 Z2771 117) u125 125),Z7077,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z293,(R Z4170 u115 115),Z293,Z293⟩,⟨Z1093,(R Z5083 u115 115),Z1093,Z1093⟩,⟨(R u71 Z2016 71),(R (R Z5855 u114 114) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7286,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z459,(R (R (R Z4743 u12 12) u76 76) u109 109),Z459,Z459⟩,⟨Z1233,Z5266,Z1233,Z1233⟩,⟨Z2213,(R Z6804 u52 52),Z2213,Z2213⟩,⟨Z3503,Z7541,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4823 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5406 u114 114),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u63 Z2420 63),Z6911,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3737,(R (R Z7780 u52 52) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4000 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u115 115),Z4955,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5640 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7148,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4260,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5138,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2064,(R Z6589 u95 95),Z2064,Z2064⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7368 u52 52) u95 95),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4762 u12 12) u76 76) u114 114),Z493,Z493⟩,⟨Z1288,(R Z5305 u115 115),Z1288,Z1288⟩,⟨Z2237,Z6836,Z2237,Z2237⟩,⟨Z3566,(R Z7586 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4854 u12 12) u76 76) u115 115),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u63 Z1560 63),(R Z5437 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2479 u64 64),Z6941,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3784,Z7809,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4024 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,Z4982,Z997,Z997⟩,⟨(R (R Z1945 u46 46) u54 54),Z5750,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2929 u128 128),Z7191,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4514,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5197,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6743,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7456 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z626,(R (R Z4782 u12 12) u76 76),Z626,Z626⟩,⟨(R u28 Z1349 28),(R Z5335 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,Z6864,Z2269,Z2269⟩,⟨Z3644,Z7627,Z3644,Z3644⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5474,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2506 u128 128),(R Z7006 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3841,(R Z7846 u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4056,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1044,(R (R Z5042 u114 114) u115 115),Z1044,Z1044⟩,⟨Z1976,(R Z5796 u114 114),Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z7261 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z386,Z4668,Z386,Z386⟩,⟨Z1215,Z5222,Z1215,Z1215⟩,⟨Z2175,(R Z6777 u52 52),Z2175,Z2175⟩,⟨Z3443,Z7490,Z3443,Z3443⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4803 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1403 28),(R Z5376 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3675,Z7708,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),Z4905,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1723 36),Z5510,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z7040,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u114 114),Z4938,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5610,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z2812 126),Z7087,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,Z4203,Z297,Z297⟩,⟨Z1103,Z5091,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6029,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),Z7293,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R (R Z4748 u12 12) u76 76),Z473,Z473⟩,⟨(R u57 Z1242 57),Z5274,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6813,Z2219,Z2219⟩,⟨Z3517,Z7548,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4829 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1504 62),Z5420,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6920,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3758,(R (R Z7789 u52 52) u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4010 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,(R Z4960 u114 114),Z970,Z970⟩,⟨(R Z1894 u53 53),(R Z5711 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7154,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4291 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5150,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z6716,Z2076,Z2076⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7390 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4768 u12 12) u76 76),Z519,Z519⟩,⟨(R u28 Z1300 28),Z5318,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2241,(R Z6849 u95 95),Z2241,Z2241⟩,⟨Z3583,(R Z7602 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z774,(R (R (R Z4860 u12 12) u76 76) u109 109),Z774,Z774⟩,⟨(R u63 Z1571 63),Z5454,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2484,Z6955,Z2484,Z2484⟩,⟨Z3823,Z7814,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,(R Z4986 u115 115),Z1003,Z1003⟩,⟨Z1951,Z5758,Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z7206 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4530 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5201,Z1193,Z1193⟩,⟨Z2145,Z6751,Z2145,Z2145⟩,⟨Z3384,Z7461,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4788 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1387,Z5342,Z1387,Z1387⟩,⟨(R (R Z2290 u76 76) u100 100),Z6868,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3651,(R Z7656 u95 95),Z3651,Z3651⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5482 u109 109) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7012,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4088,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),Z5060,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1986 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7265,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4687 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R Z5229 u114 114),Z1221,Z1221⟩,⟨Z2185,Z6785,Z2185,Z2185⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩,⟨⟨Z683,(R (R (R Z4807 u12 12) u76 76) u114 114),Z683,Z683⟩,⟨(R u28 Z1412 28),(R Z5382 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u126 Z2394 126),(R Z6892 u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3708,(R Z7725 u52 52),Z3708,Z3708⟩⟩,⟨⟨Z859,Z4910,Z859,Z859⟩,⟨Z1743,Z5514,Z1743,Z1743⟩,⟨(R (R Z2717 u100 100) u115 115),Z7054,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3976 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z4922,Z882,Z882⟩,⟨(R (R Z1762 u100 100) u114 114),Z5532,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u117 Z2757 117),Z7063,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z247,Z4127,Z247,Z247⟩,⟨Z1070,Z5074,Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z5821 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z7273,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4734 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1226,Z5237,Z1226,Z1226⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨Z696,(R (R Z4815 u12 12) u76 76),Z696,Z696⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5392 u109 109) u115 115),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2407 63),Z6897,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3716,(R Z7772 u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3993 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z4945,Z938,Z938⟩,⟨(R u36 Z1823 36),(R Z5620 u115 115),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2832,Z7110,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z314 7),(R Z4223 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1115,Z5102,Z1115,Z1115⟩,⟨(R u36 Z2041 36),(R Z6093 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u28 Z3081 28),Z7302,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z486,(R (R Z4754 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5287 u109 109) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R Z6827 u52 52),Z2225,Z2225⟩,⟨Z3534,(R Z7564 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4835 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),Z5428,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2459,Z6927,Z2459,Z2459⟩,⟨Z3763,Z7798,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4016 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,Z4968,Z976,Z976⟩,⟨(R u117 Z1909 117),(R Z5729 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2916,Z7167,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z331 71),(R Z4347 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5173 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),(R Z6729 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3326,(R Z7414 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4774 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5324,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 Z2247 36),Z6856,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3596,Z7608,Z3596,Z3596⟩⟩,⟨⟨Z788,(R (R Z4866 u12 12) u76 76),Z788,Z788⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨Z2493,Z6977,Z2493,Z2493⟩,⟨Z3830,Z7827,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4040 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1015,(R Z5021 u109 109),Z1015,Z1015⟩,⟨Z1966,(R (R Z5774 u114 114) u115 115),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z7220,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4567 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1204,Z5208,Z1204,Z1204⟩,⟨(R Z2161 u46 46),Z6757,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3413,Z7470,Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R (R Z4793 u12 12) u76 76) u114 114),Z654,Z654⟩,⟨(R (R Z1392 u92 92) u95 95),Z5349,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2310,Z6878,Z2310,Z2310⟩,⟨Z3663,(R Z7683 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R Z5489 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7023,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4927,Z895,Z895⟩,⟨(R u36 Z1768 36),(R Z5564 u109 109),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7073 u95 95),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z289,Z4139,Z289,Z289⟩,⟨Z1082,Z5079,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5845 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7278,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4738 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1230,Z5244,Z1230,Z1230⟩,⟨Z2207,Z6801,Z2207,Z2207⟩,⟨Z3498,(R Z7535 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4819 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1470 u61 61),Z5400,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2414,Z6901,Z2414,Z2414⟩,⟨Z3722,(R Z7777 u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3997 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,Z4950,Z945,Z945⟩,⟨(R u36 Z1831 36),(R Z5633 u115 115),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2843 63),Z7145,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R Z5119 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2048 36),Z6357,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7330 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4759 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1279 121),(R (R Z5298 u114 114) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,Z6832,Z2234,Z2234⟩,⟨Z3548,Z7583,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1520 62),Z5434,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6937 u95 95),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3780,Z7802,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4021 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),Z4976,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R Z2925 u128 128),Z7175,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4461,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5193,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z6739 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z7440,Z3351,Z3351⟩⟩,⟨⟨Z609,(R (R (R Z4778 u12 12) u76 76) u114 114),Z609,Z609⟩,⟨Z1341,(R Z5332 u109 109),Z1341,Z1341⟩,⟨Z2254,Z6860,Z2254,Z2254⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩,⟨⟨Z800,(R (R (R Z4871 u12 12) u76 76) u115 115),Z800,Z800⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5468 u115 115),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2503 u128 128),(R Z7001 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3837,Z7831,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4044 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1021 u92 92),(R (R Z5031 u109 109) u115 115),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,(R (R Z5791 u109 109) u115 115),Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R Z7239 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4624 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1209,(R Z5216 u114 114),Z1209,Z1209⟩,⟨Z2166,Z6764,Z2166,Z2166⟩,⟨Z3425,Z7483,Z3425,Z3425⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4799 u12 12) u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u28 Z1398 28),Z5371,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6884,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3671,(R (R Z7703 u52 52) u95 95),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4896 u12 12) u76 76) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5496 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z7032 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3984 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z4932 u115 115),Z907,Z907⟩,⟨(R Z1813 u100 100),(R Z5602 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7078,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z294,Z4180,Z294,Z294⟩,⟨(R Z1098 u54 54),Z5085,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2018 71),(R Z5860 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7287,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4744 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1234,Z5268,Z1234,Z1234⟩,⟨Z2214,Z6807,Z2214,Z2214⟩,⟨Z3505,Z7542,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4824 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5410 u115 115),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2432,Z6912,Z2432,Z2432⟩,⟨Z3739,(R Z7781 u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4006 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u115 115),Z4956,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5641 u114 114),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2878,Z7149,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4261,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5141,Z1129,Z1129⟩,⟨Z2070,Z6713,Z2070,Z2070⟩,⟨(R u126 Z3207 126),(R Z7375 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4763 u12 12) u76 76) u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1290 28),Z5310,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2238,(R Z6837 u52 52),Z2238,Z2238⟩,⟨Z3568,(R Z7597 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z4856 u12 12) u76 76),Z758,Z758⟩,⟨(R u63 Z1563 63),(R Z5438 u115 115),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6942,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3786,(R Z7810 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4025 u12 12) u76 76) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,(R Z4983 u109 109),Z999,Z999⟩,⟨(R (R Z1948 u46 46) u54 54),Z5754,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2930 u128 128),(R Z7193 u95 95),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4516,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5198,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6745,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,(R Z7457 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z628,(R (R Z4784 u12 12) u76 76),Z628,Z628⟩,⟨(R u28 Z1351 28),Z5337,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2271,Z6865,Z2271,Z2271⟩,⟨Z3645,(R Z7628 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5475 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2507,(R (R Z7007 u52 52) u95 95),Z2507,Z2507⟩,⟨Z3854,Z7847,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4080,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5045 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z5797 u115 115),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7262 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4676 u114 114) u115 115),Z387,Z387⟩,⟨Z1217,Z5224,Z1217,Z1217⟩,⟨Z2177,Z6779,Z2177,Z2177⟩,⟨Z3446,(R Z7492 u95 95),Z3446,Z3446⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4804 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1405 28),(R Z5377 u115 115),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3677,Z7714,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z853 65),Z4906,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1724 36),Z5511,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2714 u114 114) u115 115),Z7045,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3989 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u114 114),Z4939,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u115 115),(R Z5611 u114 114),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z2813 126),Z7091,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,Z4211,Z298,Z298⟩,⟨Z1106,(R Z5094 u109 109),Z1106,Z1106⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z476,(R (R Z4749 u12 12) u76 76),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5275,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z6814,Z2220,Z2220⟩,⟨Z3519,Z7549,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1507 62),Z5421,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6923 u95 95),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3759,(R Z7791 u95 95),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4011 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z4961 u115 115),Z971,Z971⟩,⟨(R Z1897 u53 53),(R Z5712 u115 115),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7155,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4292 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R Z5151 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),Z6718,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7392,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4769 u12 12) u76 76),Z535,Z535⟩,⟨(R u28 Z1302 28),(R Z5319 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,(R Z6851 u95 95),Z2242,Z2242⟩,⟨Z3585,(R (R Z7603 u52 52) u95 95),Z3585,Z3585⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4861 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1574,Z5455,Z1574,Z1574⟩,⟨Z2485,(R Z6957 u52 52),Z2485,Z2485⟩,⟨Z3826,(R Z7815 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4030 u12 12) u76 76) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z4988,Z1006,Z1006⟩,⟨Z1952,(R Z5765 u109 109),Z1952,Z1952⟩,⟨(R u57 Z2946 57),Z7207,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4531 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R Z5202 u114 114),Z1195,Z1195⟩,⟨Z2151,Z6752,Z2151,Z2151⟩,⟨Z3385,Z7463,Z3385,Z3385⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4789 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5344 u109 109),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2291 u76 76),Z6869,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3653,(R Z7657 u95 95),Z3653,Z3653⟩⟩,⟨⟨Z811,(R (R (R Z4883 u12 12) u76 76) u114 114),Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z5483 u109 109) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R Z7014 u52 52),Z2570,Z2570⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4096,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1058 117),Z5064,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1987 7),(R Z5809 u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7266,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4688 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z5230 u115 115),Z1222,Z1222⟩,⟨Z2186,Z6786,Z2186,Z2186⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩,⟨⟨Z685,(R (R (R Z4808 u12 12) u76 76) u115 115),Z685,Z685⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5384 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R Z2396 u109 109),Z6893,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3710,(R Z7728 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z864,(R Z4913 u109 109),Z864,Z864⟩,⟨Z1756,(R Z5515 u114 114),Z1756,Z1756⟩,⟨(R (R Z2718 u100 100) u114 114),Z7055,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34559 ok34559)
