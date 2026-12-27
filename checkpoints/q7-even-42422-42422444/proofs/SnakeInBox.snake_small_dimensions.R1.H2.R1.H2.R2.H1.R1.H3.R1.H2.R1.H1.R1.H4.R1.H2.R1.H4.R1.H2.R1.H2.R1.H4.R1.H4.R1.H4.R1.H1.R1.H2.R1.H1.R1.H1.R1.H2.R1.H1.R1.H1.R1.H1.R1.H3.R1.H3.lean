import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26373 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740902141902876) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 1080962874132430900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511405016791359471638) (lf 126451891093604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162391) (lf 7674611223571009454092) (lf 3162391) (lf 3162391))) (node (node (lf 385041) (lf 981883686088294452) (lf 385041) (lf 385041)) (node (lf 4228309015) (lf 100064014712886) (lf 4228309015) (lf 4228309015)) (node (lf 69825364418591) (lf 1130525561656688652) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375457) (lf 8560289168072744091736) (lf 3375457) (lf 3375457))) (node (node (lf 2214797333) (lf 11275272298) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 981890278997311552) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 1103486373048336416) (lf 66528037642343) (lf 66528037642343)) (lf 131948912345095)) (node (node (lf 123708011454621) (lf 1080958476622889004) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912724082829) (lf 116556689080404) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1103512763743715396) (lf 2023635) (lf 2023635)) (lf 918817893578801176))) (node (node (node (lf 1409359877) (lf 918820093944234012) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 837769592960401462) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120901719) (lf 8456700010) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 882795691481792534) (lf 3211559) (lf 3211559))) (node (node (lf 12013707411) (lf 1080963977402253366) (lf 12013707411) (lf 12013707411)) (node (lf 4362510361) (lf 8855355991966666555450) (lf 4362510361) (lf 4362510361)) (node (lf 123709890896033) (lf 1103490770289606676) (lf 123709890896033) (lf 123709890896033)) (lf 3342703)) (node (node (lf 50031738724379) (lf 819749697295401004) (lf 50031738724379) (lf 50031738724379)) (node (lf 6912925767) (lf 105561170198592) (lf 6912925767) (lf 6912925767)) (node (lf 7181262891) (lf 1103489671851704356) (lf 7181262891) (lf 7181262891)) (lf 918826693161484312)) (node (node (lf 12013887651) (lf 837768495193604148) (lf 12013887651) (lf 12013887651)) (node (lf 1827019) (lf 1008923971389489238) (lf 1827019) (lf 1827019)) (node (lf 8523800679) (lf 1103503968455868496) (lf 8523800679) (lf 8523800679)) (lf 8855401009271242670104))) (node (node (node (lf 7231862348606289805445) (lf 85769021325340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474180087824) (lf 918834386253217846) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 123159866687700) (lf 1103489669972656136) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227961) (lf 8560262115688654241824) (lf 3227961) (lf 3227961))) (node (node (lf 117108525670547) (lf 954875282463555660) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 8855473085556978401338) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 137999715434518) (lf 57731139018789) (lf 57731139018789)) (lf 3359103)) (node (node (lf 18143888236557) (lf 918828889097732140) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973352517) (lf 1008918473428697164) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574823) (lf 1103490771497566246) (lf 69826572574823) (lf 69826572574823)) (lf 7084360455804573614104)) (node (node (lf 6641602578041397330052) (lf 918833286741590068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131956429430988) (lf 1080981566367072342) (lf 131956429430988) (lf 131956429430988)) (node (lf 1720444884563640414) (lf 7969660047360073564168) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 8855473066865280729112))) (node (node (node (lf 614411) (lf 918828893258481708) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 981884781036519478) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 137998104707084) (lf 14832853205) (lf 14832853205)) (node (lf 3342673) (lf 8560262132181328658494) (lf 3342673) (lf 3342673))) (node (node (lf 7822230220957683957892) (lf 117659019329622) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532543) (lf 7896161332227578953792) (lf 532543) (lf 532543)) (node (lf 131407277777095) (lf 1130493676758532122) (lf 131407277777095) (lf 131407277777095)) (lf 819754091852234763)) (node (node (lf 4228128799) (lf 981879283881033772) (lf 4228128799) (lf 4228128799)) (node (lf 12175256454401242972170) (lf 8265105231896812109908) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16175186128) (lf 1130517867088445482) (lf 16175186128) (lf 16175186128)) (lf 819738701776470040)) (node (node (lf 126455112851618) (lf 963869283418030132) (lf 126455112851618) (lf 126455112851618)) (node (lf 48933972254741) (lf 119855224012890) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 7674737322161552801800) (lf 3211529) (lf 3211529)) (lf 8264916049926136627228)))) (node (node (node (node (lf 548883) (lf 8043618171436002656284) (lf 548883) (lf 548883)) (node (lf 102266125508770) (lf 8855473082258443518004) (lf 102266125508770) (lf 102266125508770)) (node (lf 1108007568621101266) (lf 8456585316) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293463) (lf 8560262104693537964044) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 1080962877890625588) (lf 1140957193) (lf 1140957193)) (node (lf 104465887019174) (lf 8043645209526441345082) (lf 104465887019174) (lf 104465887019174)) (node (lf 14967070935) (lf 137998641578004) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 5972959257) (lf 7527082324569524437036) (lf 5972959257) (lf 5972959257)) (node (lf 5704884293) (lf 1008911876761583680) (lf 5704884293) (lf 5704884293)) (node (lf 7584161893) (lf 1130514567882424352) (lf 7584161893) (lf 7584161893)) (lf 126450951569419)) (node (node (lf 1008911880453062808) (lf 7822239241346715402292) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 121510062301325) (lf 1035944470984310868) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 1130517868967493702) (lf 2056371) (lf 2056371)) (lf 918817895323631640))) (node (node (node (lf 2483134469) (lf 954848890963263516) (lf 2483134469) (lf 2483134469)) (node (lf 385067) (lf 7822284278442500816950) (lf 385067) (lf 385067)) (node (lf 66526963769429) (lf 1103463281693196296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 909834881834975254) (lf 3326247) (lf 3326247))) (node (node (lf 945853788618653843) (lf 1080966176425508922) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1405158271735988248) (lf 8265123232001670463546) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1013431976714698912) (lf 1130517865612050452) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424627)) (node (node (lf 85232590957989897477251082) (lf 7527109346167288709164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15503909063) (lf 105561572966464) (lf 15503909063) (lf 15503909063)) (node (lf 876621) (lf 1103496268921569316) (lf 876621) (lf 876621)) (lf 92369178099736)) (node (node (lf 55528894275619) (lf 8043645206227906461748) (lf 55528894275619) (lf 55528894275619)) (node (lf 1958111) (lf 1035945568885309526) (lf 1958111) (lf 1958111)) (node (lf 16577781975) (lf 1103512764549021776) (lf 16577781975) (lf 16577781975)) (lf 981868288362102808))) (node (node (node (lf 581639) (lf 1035913683316555804) (lf 581639) (lf 581639)) (node (lf 1369155863667130384) (lf 918834387998048310) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 123159866671256) (lf 1130514566271811592) (lf 123159866671256) (lf 123159866671256)) (node (lf 3391803) (lf 8560262117887677497380) (lf 3391803) (lf 3391803))) (node (node (lf 117108525703317) (lf 112161461190732) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216705591) (lf 102262635315258) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 134703328296982) (lf 61029942616135) (lf 61029942616135)) (lf 3473791)) (node (node (lf 1279039888305586188) (lf 954857686116761644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5973254153) (lf 112157300392012) (lf 5973254153) (lf 5973254153)) (node (lf 13503584177088541573166) (lf 1130517866820010022) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 8043591147639215128600)) (node (node (lf 810742502000967812) (lf 918833288486420532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5704933395) (lf 1008926170412744794) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 972852292208476168) (lf 3195139) (lf 3195139)) (lf 1080947481506611224))) (node (node (node (lf 81000833945388945089052676) (lf 1008900885806055468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1008906378800791606) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 1103473177566429196) (lf 15101305037) (lf 15101305037)) (node (lf 3473749) (lf 7969930296323065118788) (lf 3473749) (lf 3473749))) (node (node (lf 84023517438318590189256710) (lf 119858042699866) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953567392) (lf 8855392024062220468288) (lf 12953567392) (lf 12953567392)) (node (lf 127008828350631) (lf 1103489671180615706) (lf 127008828350631) (lf 127008828350631)) (lf 100062269456395)) (node (node (lf 4228112407) (lf 1008900882584829996) (lf 4228112407) (lf 4228112407)) (node (lf 14698520779) (lf 8855401042256591503444) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931)) (lf 819738703521300504)) (node (node (lf 128104447402121) (lf 8265123228703135580212) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510599237781) (lf 123152416669792) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765)) (lf 6715425576528734748700)))) (node (node (node (node (lf 1335429) (lf 8043645193033766928412) (lf 1335429) (lf 1335429)) (node (lf 12483649698) (lf 98964100431924) (lf 12483649698) (lf 12483649698)) (node (lf 1777753) (lf 1080990361923174502) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 7969714097152671875092) (lf 3440925) (lf 3440925))) (node (node (lf 270353) (lf 864791195288076342) (lf 270353) (lf 270353)) (node (lf 135252682399910) (lf 864793390150582330) (lf 135252682399910) (lf 135252682399910)) (node (lf 1585320401457315920) (lf 1103472078591655956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359079)) (node (node (lf 119307280490633) (lf 810742498040643628) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289283) (lf 1080969471202197568) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108036326) (lf 1130525562998865952) (lf 16108036326) (lf 16108036326)) (lf 702645111867277336)) (node (node (lf 2885984291) (lf 819754094939258932) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769868) (lf 1080980466855444564) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056518695862450) (lf 1103509465343000646) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954846691000483864))) (node (node (node (lf 11074084997) (lf 8486466129995403804700) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 864791190724673590) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 1130488177992351752) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 1044953867785797654) (lf 3211569) (lf 3211569))) (node (node (lf 46732801155093) (lf 963875884648546368) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 981886981401952314) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 1103509461987557396) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 120409073885339) (lf 8043645201829859950636) (lf 120409073885339) (lf 120409073885339)) (node (lf 7047012421) (lf 954875279242330188) (lf 7047012421) (lf 7047012421)) (node (lf 925741) (lf 1130525563267301412) (lf 925741) (lf 925741)) (lf 92369178312728)) (node (node (lf 10773348923200854310916) (lf 864790091615698996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965261) (lf 117656200708182) (lf 7583965261) (lf 7583965261)) (node (lf 8121032793) (lf 1103512765085892696) (lf 8121032793) (lf 8121032793)) (lf 8855446045267516456984))) (node (node (node (lf 92369178402948) (lf 1080949679992946716) (lf 92369178402948) (lf 92369178402948)) (node (lf 3959857203) (lf 954863183674900534) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 1130522262853320712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7969885243834116915238) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 1008922876038611028) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251527134608856825886) (lf 102263038083130) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 108203214782563847118798918) (lf 134704133701654) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 774704900767711243)) (node (node (lf 88521223348365) (lf 8043744281021662281772) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047094281) (lf 8855473095452583051340) (lf 7047094281) (lf 7047094281)) (node (lf 1974385) (lf 1103509463195516966) (lf 1974385) (lf 1974385)) (lf 8855247886883911794712)) (node (node (lf 10847144907794593103878) (lf 954862084163272756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916739) (lf 1080983764853358682) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 8560009900915381501960) (lf 3260675) (lf 3260675)) (lf 810740302372831260))) (node (node (node (lf 112710479093893) (lf 1080958479844114476) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387137825643986964) (lf 100062672486454) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 1103489670241091596) (lf 14832738461) (lf 14832738461)) (node (lf 3408215) (lf 7969930297422576746566) (lf 3408215) (lf 3408215))) (node (node (lf 18143619768341) (lf 11275157604) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581216) (lf 963875880085143616) (lf 1581216) (lf 1581216)) (node (lf 9076870068535266394278) (lf 1130522264061280282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 105560230330375)) (node (node (lf 35736342732825) (lf 94566053871660) (lf 35736342732825) (lf 35736342732825)) (node (lf 1679437) (lf 1008922871475208276) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 1130525565012131902) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8265006119719660945432)) (node (node (lf 1044928033423917192) (lf 981883682867068980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9002984002601856041108) (lf 8855473106447699329120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 8781623031379431981064) (lf 3162383) (lf 3162383)) (lf 810733702887145500)))) (node (node (node (node (lf 1597603) (lf 864776898415689756) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 98964503199796) (lf 3020251173) (lf 3020251173)) (node (lf 48934106603545) (lf 1080990362862747750) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277089) (lf 8560262109091584475156) (lf 3277089) (lf 3277089))) (node (node (lf 1543675923) (lf 981884785599922230) (lf 1543675923) (lf 1543675923)) (node (lf 8120623157) (lf 7822338323837052616762) (lf 8120623157) (lf 8120623157)) (node (lf 123710025179297) (lf 1103475377126588436) (lf 123710025179297) (lf 123710025179297)) (lf 3342701)) (node (node (lf 118757994471572) (lf 6863008545114027376684) (lf 118757994471572) (lf 118757994471572)) (node (lf 112163408068740) (lf 8855473088855513284672) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582760) (lf 1103473179177041956) (lf 131957033582760) (lf 131957033582760)) (lf 774711505085366296)) (node (node (lf 15235063971) (lf 819754096281436212) (lf 15235063971) (lf 15235063971)) (node (lf 1712327) (lf 8855419057754612645974) (lf 1712327) (lf 1712327)) (node (lf 8523817079) (lf 1130517869235929162) (lf 8523817079) (lf 8523817079)) (lf 8043744270026546003992))) (node (node (node (lf 13221601413) (lf 8486484144393913319452) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 864791192066850870) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130493675550572552) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391797) (lf 8560262112390119358490) (lf 3391797) (lf 3391797))) (node (node (lf 86321931657363) (lf 105564391424064) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015911211163) (lf 1080966172667314234) (lf 105015911211163) (lf 105015911211163)) (node (lf 126459072495778) (lf 137999044263958) (lf 126459072495778) (lf 126459072495778)) (lf 3506553)) (node (node (lf 981886983818403986) (lf 864785694911365164) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5436399625) (lf 963882478899740748) (lf 5436399625) (lf 5436399625)) (node (lf 13429734147099646853164) (lf 1130496976098770982) (lf 13429734147099646853164) (lf 13429734147099646853164)) (lf 774702705905336344)) (node (node (lf 99517413531813) (lf 7822338320538517733428) (lf 99517413531813) (lf 99517413531813)) (node (lf 15101206733) (lf 1035945570495938646) (lf 15101206733) (lf 15101206733)) (node (lf 2056413) (lf 1130534363923857512) (lf 2056413) (lf 2056413)) (lf 83569998069784))) (node (node (node (lf 11275534473) (lf 1080949680932519964) (lf 11275534473) (lf 11275534473)) (node (lf 12550840499) (lf 8486466144289054965814) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029675162) (lf 1130531058946473992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457353) (lf 7969885246033140170794) (lf 3457353) (lf 3457353))) (node (node (lf 6641530511650192507012) (lf 116559507865684) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12886466746) (lf 918839883811356736) (lf 12886466746) (lf 12886466746)) (node (lf 131407277777123) (lf 138003608223766) (lf 131407277777123) (lf 131407277777123)) (lf 105564391079947)) (node (node (lf 990878240020267148) (lf 963864886311043116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101532535098593280008) (lf 112158239965260) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 925777) (lf 1103490771766001706) (lf 925777) (lf 925777)) (lf 7527091320773662916632)) (node (node (lf 127004935774371) (lf 8043744285419708792884) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430134419) (lf 8855473103149164445786) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251)) (lf 92369446584348))) (node (node (node (lf 112160656171140) (lf 864790095776448564) (lf 112160656171140) (lf 112160656171140)) (node (lf 1098977826827436180) (lf 1035927976967716918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701911) (lf 1103496267310956556) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391835) (lf 8781695123058330501190) (lf 3391835) (lf 3391835))) (node (node (lf 2214797335) (lf 126455112351846) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 963875881427320896) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1103472079396962336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112158239719431)) (node (node (lf 87045020344130017658339344) (lf 1035922480349102124) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 42336231399437) (lf 1035944469373681748) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1103496271069052996) (lf 2007251) (lf 2007251)) (lf 8855301930079440338968)) (node (node (lf 58827831877675) (lf 1008905280631341108) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775720983) (lf 1080987063925211232) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7969687071156861091852) (lf 3293455) (lf 3293455)) (lf 7527091322972686172188))))) (node (node (node (node (node (lf 286725) (lf 819740902544556060) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 98964100382772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804653068487) (lf 126452293746788) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543))) (node (node (lf 253963) (lf 1008905283852566580) (lf 253963) (lf 253963)) (node (lf 3691307031) (lf 1080963974181027894) (lf 3691307031) (lf 3691307031)) (node (lf 123710025195735) (lf 1103509461450686476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408225) (lf 8781695132953935151192) (lf 3408225) (lf 3408225))) (node (node (lf 1677893641) (lf 11275321450) (lf 1677893641) (lf 1677893641)) (node (lf 14161633475) (lf 981890279936835648) (lf 14161633475) (lf 14161633475)) (node (lf 7584161895) (lf 1130507970812559392) (lf 7584161895) (lf 7584161895)) (lf 131948912345099)) (node (node (lf 123708011454617) (lf 1080958477025542188) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713566560397) (lf 1035944469642133588) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130534361507938372) (lf 2023603) (lf 2023603)) (lf 918817893981454360))) (node (node (node (lf 2483101701) (lf 954848889621086236) (lf 2483101701) (lf 2483101701)) (node (lf 11611226276) (lf 837769593363054646) (lf 11611226276) (lf 11611226276)) (node (lf 5973401625) (lf 131949852033136) (lf 5973401625) (lf 5973401625)) (node (lf 3227943) (lf 972868784883023894) (lf 3227943) (lf 3227943))) (node (node (lf 14161191059) (lf 100066833399862) (lf 14161191059) (lf 14161191059)) (node (lf 8120705077) (lf 918836586618650682) (lf 8120705077) (lf 8120705077)) (node (lf 123709622460577) (lf 1130512368053829652) (lf 123709622460577) (lf 123709622460577)) (lf 3482023)) (node (node (lf 50031738740763) (lf 819749698234925100) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736550504384708614) (lf 105561572851776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459)) (lf 954855490180513816)) (node (node (lf 15235113123) (lf 7527136372163099492404) (lf 15235113123) (lf 15235113123)) (node (lf 1958091) (lf 8855446079352376918102) (lf 1958091) (lf 1958091)) (node (lf 8523800663) (lf 1130525566220091472) (lf 8523800663) (lf 8523800663)) (lf 963853891194765336))) (node (node (node (lf 73735) (lf 1080949679992897564) (lf 73735) (lf 73735)) (node (lf 1369155863667130412) (lf 918834386655871030) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1008925627905638552) (lf 1130511267736879112) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277113) (lf 7231871364596804927524) (lf 3277113) (lf 3277113))) (node (node (lf 117110136283283) (lf 963882481718313036) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244535) (lf 1035930176930496570) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 137999849668630) (lf 6778560549) (lf 6778560549)) (lf 3383707)) (node (node (lf 15944730714125) (lf 918828890439909420) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047094341) (lf 8855446073854818779212) (lf 7047094341) (lf 7047094341)) (node (lf 69826438324327) (lf 1130512369261789222) (lf 69826438324327) (lf 69826438324327)) (lf 7527082313574408159256)) (node (node (lf 810742502202319010) (lf 918833287144243252) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5839167571) (lf 1080981566769725526) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 720650709317632008) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035911485635477528))) (node (node (node (lf 1155085) (lf 954857690277511212) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 981884781439172662) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1130488178260787212) (lf 14832853197) (lf 14832853197)) (node (lf 3375445) (lf 7674737355146901635140) (lf 3375445) (lf 3375445))) (node (node (lf 7822230220957885309060) (lf 117659019444310) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592289) (lf 8265096213702441074752) (lf 4362592289) (lf 4362592289)) (node (lf 131407277777063) (lf 1130494776270176282) (lf 131407277777063) (lf 131407277777063)) (lf 864790088797028363)) (node (node (lf 2080595991) (lf 8855419034664868462636) (lf 2080595991) (lf 2080595991)) (node (lf 12175328511995280900106) (lf 963886875201421396) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507124957392) (lf 1130522265135022122) (lf 132507124957392) (lf 132507124957392)) (lf 819738702179123224)) (node (node (lf 126456052375714) (lf 8855401024664405458996) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531272257522516036) (lf 1080983765792981082) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913)) (lf 774704904525938716)))) (node (node (node (node (lf 548899) (lf 837755299711893532) (lf 548899) (lf 548899)) (node (lf 11544125602) (lf 1035926878395613236) (lf 11544125602) (lf 11544125602)) (node (lf 1108004270019068102) (lf 131949449314404) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195163) (lf 720657306387398676) (lf 3195163) (lf 3195163))) (node (node (lf 139277) (lf 98967321772084) (lf 139277) (lf 139277)) (node (lf 1107989974220161190) (lf 8265006138411358617658) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269373654) (lf 1130488178797658132) (lf 123160269373654) (lf 123160269373654)) (lf 3391845)) (node (node (lf 5972893705) (lf 8043591158634331406380) (lf 5972893705) (lf 5972893705)) (node (lf 6778626117) (lf 1008911877701107776) (lf 6778626117) (lf 6778626117)) (node (lf 8121032805) (lf 1103496268653133856) (lf 8121032805) (lf 8121032805)) (lf 8053932043)) (node (node (lf 123158188531868) (lf 7896026217641687826484) (lf 123158188531868) (lf 123158188531868)) (node (lf 121509793800333) (lf 1080980466318524500) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1103500669249847366) (lf 1859795) (lf 1859795)) (lf 7896161310237346398232))) (node (node (node (lf 2483200005) (lf 954848891365916700) (lf 2483200005) (lf 2483200005)) (node (lf 385063) (lf 7896071254737473241142) (lf 385063) (lf 385063)) (node (lf 8120901717) (lf 1130484879457419272) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 936856480001851414) (lf 3162411) (lf 3162411))) (node (node (lf 1220629) (lf 102265856704570) (lf 1220629) (lf 1220629)) (node (lf 1405189058732671028) (lf 8486484160886587736122) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1013431976446263456) (lf 1103500665894404116) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506547)) (node (node (lf 85232590957989897410068490) (lf 8043618180232095678508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126458200121538) (lf 954875277900152908) (lf 126458200121538) (lf 126458200121538)) (node (lf 876589) (lf 1130517866685792292) (lf 876589) (lf 876589)) (lf 92369178148888)) (node (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 1071978771065159878) (lf 117654858530902) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781943) (lf 1130534362313244752) (lf 16577781943) (lf 16577781943)) (lf 981868290106933272))) (node (node (node (lf 1122313) (lf 8855473069064303984668) (lf 1122313) (lf 1122313)) (node (lf 1369155863667114000) (lf 7896161326730020814902) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1794139) (lf 1103496267042521096) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 7969849215037097885734) (lf 3440955) (lf 3440955))) (node (node (lf 99516071190661) (lf 1080976072030158924) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823216705583) (lf 102263037968442) (lf 69823216705583) (lf 69823216705583)) (node (lf 61029942616103) (lf 134703462531094) (lf 61029942616103) (lf 61029942616103)) (lf 3506559)) (node (node (lf 88521223397525) (lf 8855392013067104190508) (lf 88521223397525) (lf 88521223397525)) (node (lf 7046995977) (lf 1080976068271964236) (lf 7046995977) (lf 7046995977)) (node (lf 13503584177088541540398) (lf 1103500667102363686) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 810731502521712664)) (node (node (lf 810742502202318980) (lf 7896161325630509187124) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 6272586614173472079880) (lf 3219847) (lf 3219847)) (lf 1080947481909264408))) (node (node (node (lf 81000834017446539126980612) (lf 94569275097132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187621) (lf 1008906379203444790) (lf 3557187621) (lf 3557187621)) (node (lf 15101304989) (lf 1130494775330652172) (lf 15101304989) (lf 15101304989)) (node (lf 3490133) (lf 8560226106682844512324) (lf 3490133) (lf 3490133))) (node (node (lf 84023517546404981246148614) (lf 123156577468512) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581246) (lf 954868682172563520) (lf 1581246) (lf 1581246)) (node (lf 131407143297191) (lf 1130512368456482842) (lf 131407143297191) (lf 131407143297191)) (lf 1008908577555300359)) (node (node (lf 6375596055) (lf 1035922479141126188) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 963886876543598676) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 1130512370872401982) (lf 974899) (lf 974899)) (lf 837753100688637976)) (node (node (lf 128104447385737) (lf 981883681524891700) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307415701) (lf 1080987063388242016) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 8560226073697495678984) (lf 3195149) (lf 3195149)) (lf 810733701544968220)))) (node (node (node (node (lf 1597573) (lf 864776897073512476) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 98964503085108) (lf 1417261) (lf 1417261)) (node (lf 53332287348821) (lf 126451891126374) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 7969741118750436147220) (lf 3490077) (lf 3490077))) (node (node (lf 5436088337) (lf 918834390816620598) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161190) (lf 8855301948771138011194) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315872) (lf 1130493676355878932) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408231)) (node (node (lf 119307817394313) (lf 8855247897879028072492) (lf 119307817394313) (lf 119307817394313)) (node (lf 117111747289221) (lf 105561170149440) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957033582760) (lf 1103509462792863776) (lf 131957033582760) (lf 131957033582760)) (lf 8855139800492854706200)) (node (node (lf 2886000675) (lf 8486322028001467220020) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 1080980467258097748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 1103512763877933126) (lf 2007253) (lf 2007253)) (lf 8855392002071987912728))) (node (node (node (lf 13221568645) (lf 963856089278496796) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 8486367065097252634678) (lf 4228243499) (lf 4228243499)) (node (lf 6510288921) (lf 1103469878763061256) (lf 6510288921) (lf 6510288921)) (node (lf 3244337) (lf 1071984262045827094) (lf 3244337) (lf 3244337))) (node (node (lf 46732801187861) (lf 981890283158061120) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 981886981804605498) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 1130531059751780372) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 102265051635858) (lf 864785693166534700) (lf 102265051635858) (lf 102265051635858)) (node (lf 4765294601) (lf 8265105227498765598796) (lf 4765294601) (lf 4765294601)) (node (lf 827469) (lf 1103509463061299236) (lf 827469) (lf 827469)) (lf 7527046284777389129752)) (node (node (lf 95119098552483) (lf 8855301945472603127860) (lf 95119098552483) (lf 95119098552483)) (node (lf 7584096337) (lf 1035945569153761366) (lf 7584096337) (lf 7584096337)) (node (lf 1693419988264484952) (lf 1130534362850115672) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1008889887468552216))) (node (node (node (lf 10201669764) (lf 85769960898588) (lf 10201669764) (lf 10201669764)) (node (lf 3959873587) (lf 954863184614424630) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 1103503963624030216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 116559507652692) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251522628260181950494) (lf 7822338327135587500096) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 108203214782563847118798886) (lf 138002668584982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94569274638343)) (node (node (lf 121506840682645) (lf 8265105209906579554348) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047159817) (lf 1035940072535146572) (lf 7047159817) (lf 7047159817)) (node (lf 925807) (lf 1103512761730449446) (lf 925807) (lf 925807)) (lf 810731503863889944)) (node (node (lf 10847144912193109417990) (lf 8855392017465150701620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295916691) (lf 119854821310554) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 7969741112153366380552) (lf 3293443) (lf 3293443)) (lf 864783497901375516))) (node (node (node (lf 112711552835717) (lf 94569275260972) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 1080963973644058678) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1103490769752735756) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 8560226107782356140102) (lf 3424599) (lf 3424599))) (node (node (lf 13745439023113) (lf 131952670539876) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 8486466149786613104704) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1130525562596212762) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1080969471201902599)) (node (node (lf 53328528777241) (lf 94566456524844) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921925) (lf 1008922871877861460) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 1130531062570352702) (lf 2023669) (lf 2023669)) (lf 864774698050256920)) (node (node (lf 127554691580040) (lf 981883683269722164) (lf 127554691580040) (lf 127554691580040)) (node (lf 9003002017000365523092) (lf 1035951067651424352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 882782497342144524) (lf 3211535) (lf 3211535)) (lf 810733703289798684)))) (node (node (node (node (lf 106663500726404) (lf 864776898818342940) (lf 106663500726404) (lf 106663500726404)) (node (lf 3020201997) (lf 7084387493895012302902) (lf 3020201997) (lf 3020201997)) (node (lf 6510288983) (lf 126452293894246) (lf 6510288983) (lf 6510288983)) (node (lf 3178789) (lf 855771894291628054) (lf 3178789) (lf 3178789))) (node (node (lf 1812111379) (lf 1008906383364194358) (lf 1812111379) (lf 1812111379)) (node (lf 4362526745) (lf 7896125300132025040954) (lf 4362526745) (lf 4362526745)) (node (lf 123710025113761) (lf 1130496974890811412) (lf 123710025113761) (lf 123710025113761)) (lf 3162479)) (node (node (lf 118757524668552) (lf 7084369473998944649260) (lf 118757524668552) (lf 118757524668552)) (node (lf 116561454579844) (lf 1035933475465379904) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108036264) (lf 1130494776941264932) (lf 16108036264) (lf 16108036264)) (lf 810740302104395800)) (node (node (lf 11476983971) (lf 819754096684089396) (lf 11476983971) (lf 11476983971)) (node (lf 1827025) (lf 981902374564741206) (lf 1827025) (lf 1827025)) (node (lf 8121147495) (lf 1130525565817438282) (lf 8121147495) (lf 8121147495)) (lf 8265105198911463276568))) (node (node (node (lf 11074183301) (lf 8486511165991677591580) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 864791192469504054) (lf 7449600047) (lf 7449600047)) (node (lf 119311441764505) (lf 1130494775062216712) (lf 119311441764505) (lf 119311441764505)) (node (lf 3506485) (lf 7969849211738563002400) (lf 3506485) (lf 3506485))) (node (node (lf 99516071190675) (lf 1080969474960392256) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078634) (lf 102262635266106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258211) (lf 134700912082966) (lf 7047258211) (lf 7047258211)) (lf 3187075)) (node (node (lf 119859250946194) (lf 7822338316140471222316) (lf 119859250946194) (lf 119859250946194)) (node (lf 7047159879) (lf 981896875664425036) (lf 7047159879) (lf 7047159879)) (node (lf 1957999) (lf 1130507971215212582) (lf 1957999) (lf 1957999)) (lf 8855211858086892765208)) (node (node (lf 95119098552453) (lf 7896125296833490157620) (lf 95119098552453) (lf 95119098552453)) (node (lf 16174948557) (lf 1080981565830152278) (lf 16174948557) (lf 16174948557)) (node (lf 2007261) (lf 7969624018563054534664) (lf 2007261) (lf 2007261)) (lf 1080947480969642008))) (node (node (node (lf 106507) (lf 810742502201393196) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 963870382929657910) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 1103512759717183496) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162443) (lf 8191327239711350259754) (lf 3162443) (lf 3162443))) (node (node (lf 7822122132367603810436) (lf 981902377785966678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12886466742) (lf 918839884214009920) (lf 12886466742) (lf 12886466742)) (node (lf 128108608643271) (lf 134705744510998) (lf 128108608643271) (lf 128108608643271)) (lf 11275157511)) (node (node (lf 990879889489035404) (lf 963864886713696300) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 1080976068808933452) (lf 1663051) (lf 1663051)) (node (lf 7584161873) (lf 1130512369530224682) (lf 7584161873) (lf 7584161873)) (lf 7822239225953552613400)) (node (node (lf 127005875314855) (lf 8265105214304626065460) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698569923) (lf 1035947769519194202) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 7674728314962298044424) (lf 3514795) (lf 3514795)) (lf 6862963500321660567580))) (node (node (node (lf 112161729912964) (lf 918833291304992820) (lf 112161729912964) (lf 112161729912964)) (node (lf 134152566636692) (lf 1035927977907241014) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701855) (lf 1130517865075179532) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440987) (lf 8191327260602071187536) (lf 3440987) (lf 3440987))) (node (node (lf 1677910025) (lf 1080990365681320038) (lf 1677910025) (lf 1677910025)) (node (lf 14161584323) (lf 963875881829974080) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1130493677161185312) (lf 1908841) (lf 1908841)) (lf 112158239719435)) (node (node (lf 87046201075363972919787536) (lf 1080958476085968940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5167996941) (lf 116555346903124) (lf 5167996941) (lf 5167996941)) (node (lf 2007219) (lf 1103500669115629636) (lf 2007219) (lf 2007219)) (lf 864774699392434200)) (node (node (lf 58827831894059) (lf 1008905281033994292) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106488855) (lf 1080987064327864416) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7969732107153134878732) (lf 3326223) (lf 3326223)) (lf 7896026204447548293148))))) (node (node (node (node (node (lf 286727) (lf 7084387479601361141788) (lf 286727) (lf 286727)) (node (lf 102815948431523) (lf 98964503035956) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076798002144061571270) (lf 131948912394340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227927) (lf 8560054939110678544396) (lf 3227927) (lf 3227927))) (node (node (lf 385055) (lf 98967321608244) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 100064014827574) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 1130534357749841932) (lf 15101321435) (lf 15101321435)) (lf 3440993)) (node (node (lf 5972893717) (lf 131952670605424) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 981890280339488832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032807) (lf 1103489671583268896) (lf 8121032807) (lf 8121032807)) (lf 8053882887)) (node (node (lf 105563922071704) (lf 7084369478396991160372) (lf 105563922071704) (lf 105563922071704)) (node (lf 121510062301381) (lf 8855473099850629562452) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130514570432561222) (lf 2056419) (lf 2056419)) (lf 8855355973274968883224))) (node (node (node (lf 4630585349) (lf 954848890023739420) (lf 4630585349) (lf 4630585349)) (node (lf 11611226252) (lf 837769594302578742) (lf 11611226252) (lf 11611226252)) (node (lf 66526426882073) (lf 1103458883646619656) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260711) (lf 972870983906312214) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 1035930180151722042) (lf 12013756563) (lf 12013756563)) (node (lf 8120606745) (lf 954865383637680186) (lf 8120606745) (lf 8120606745)) (node (lf 1013431976714764496) (lf 1130514567077117972) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 819749698637578284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14430036163) (lf 1080969471739166784) (lf 14430036163) (lf 14430036163)) (node (lf 925803) (lf 1130512369127571492) (lf 925803) (lf 925803)) (lf 963862689435271192)) (node (node (lf 8338730055520019054755) (lf 7822284277342989189172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827015) (lf 1008923972329013334) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1103509466014089296) (lf 8523800631) (lf 8523800631)) (lf 963853891597418520))) (node (node (node (lf 188423) (lf 85769960849436) (lf 188423) (lf 188423)) (node (lf 1369155862459154448) (lf 8855355989767643299894) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 119311374647448) (lf 1103490769484300296) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309881) (lf 7969759141945038684196) (lf 3309881) (lf 3309881))) (node (node (lf 86321931657349) (lf 1008918477992099916) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956091) (lf 1035930177333149754) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134550210374361710628) (lf 138000118136854) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408255)) (node (node (lf 18143888187405) (lf 8265096202707324796972) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436383241) (lf 1008918474770874444) (lf 5436383241) (lf 5436383241)) (node (lf 69826438291503) (lf 1130514568285077542) (lf 69826438291503) (lf 69826438291503)) (lf 7822230218754297856024)) (node (node (lf 774711505958748292) (lf 8855355988668131672116) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107603027) (lf 117656200872022) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 765686706262425608) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1080947480969691160))) (node (node (node (lf 42334217805837) (lf 963864889532268588) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 981884782378696758) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 1130491476795719692) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 7969885260326791331908) (lf 3391829) (lf 3391829))) (node (node (lf 47832446984211) (lf 117659019493462) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592289) (lf 954868680830386240) (lf 4362592289) (lf 4362592289)) (node (lf 135805324288199) (lf 1130496975293464602) (lf 135805324288199) (lf 135805324288199)) (lf 98962757812235)) (node (node (lf 4228112411) (lf 981879284820557868) (lf 4228112411) (lf 4228112411)) (node (lf 12175328519691862294538) (lf 8486466160781729382484) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175136976) (lf 1130525563669954602) (lf 16175136976) (lf 16175136976)) (lf 8855256894083166552088)) (node (node (lf 92919941079177) (lf 963869284357554228) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531272257522515988) (lf 119855224127578) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260681) (lf 8560181037701221892104) (lf 3260681) (lf 3260681)) (lf 774704904928591900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301054070812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12483657899) (lf 1035926878798266420) (lf 12483657899) (lf 12483657899)) (node (lf 1108007568621101254) (lf 131949851967588) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3375389) (lf 882786895388655636) (lf 3375389) (lf 3375389))) (node (node (lf 139273) (lf 98967321821236) (lf 139273) (lf 139273)) (node (lf 135252682399922) (lf 864793389747929146) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843297) (lf 1103469879568367636) (lf 1843297) (lf 1843297)) (lf 3457381)) (node (node (lf 88520954912905) (lf 810742497637990444) (lf 88520954912905) (lf 88520954912905)) (node (lf 6778691653) (lf 1035933474257403968) (lf 6778691653) (lf 6778691653)) (node (lf 8121098345) (lf 1130517866417356832) (lf 8121098345) (lf 8121098345)) (lf 6715317487938654404632)) (node (node (lf 1335331) (lf 8043600170231632674868) (lf 1335331) (lf 1335331)) (node (lf 990906280989769924) (lf 116556286476372) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 1103503967784779846) (lf 1859763) (lf 1859763)) (lf 8265096191712208519192))) (node (node (node (lf 9463472261) (lf 8265105201110486532124) (lf 9463472261) (lf 9463472261)) (node (lf 516143) (lf 8043645207327418089526) (lf 516143) (lf 516143)) (node (lf 5973385241) (lf 134699301388296) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 1044942872669356054) (lf 3195179) (lf 3195179))) (node (node (lf 29139004497941) (lf 918839888374759488) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405189058732671000) (lf 981886980462428218) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1013430876934635680) (lf 1130522263658627092) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3252619)) (node (node (lf 102814874558611) (lf 8264979109117012951084) (lf 102814874558611) (lf 102814874558611)) (node (lf 5436399685) (lf 8486457149184428113996) (lf 5436399685) (lf 5436399685)) (node (lf 925797) (lf 1103500666968145956) (lf 925797) (lf 925797)) (lf 1080956279747117080)) (node (node (lf 55528894275589) (lf 864790091213045812) (lf 55528894275589) (lf 55528894275589)) (node (lf 1712209) (lf 1080981565830103126) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1103503968992739416) (lf 16577650871) (lf 16577650871)) (lf 1008889886126374936))) (node (node (node (lf 9739988966106397196292) (lf 1035913684256079900) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130517864806744072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7969876236634862157862) (lf 3522875) (lf 3522875))) (node (node (lf 117108257235077) (lf 112161461305420) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705567) (lf 1080966173204283450) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 138001997414422) (lf 57731273252903) (lf 57731273252903)) (lf 819738698689216523)) (node (node (lf 88521223397517) (lf 954857687056285740) (lf 88521223397517) (lf 88521223397517)) (node (lf 7047159889) (lf 112158239916108) (lf 7047159889) (lf 7047159889)) (node (lf 16175194343) (lf 1130522264866586662) (lf 16175194343) (lf 16175194343)) (lf 8486313005409049673752)) (node (node (lf 1368103) (lf 8265096207105371308084) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1008926171352268890) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 7010483398720960593928) (lf 3227907) (lf 3227907)) (lf 83571340410904))) (node (node (node (lf 81000834017453136398098442) (lf 1035922483570327596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3557187605) (lf 1008906380142968886) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 1130496974353940492) (lf 14832804045) (lf 14832804045)) (node (lf 3539285) (lf 8191327254005001420868) (lf 3539285) (lf 3539285))) (node (node (lf 84023517546408279781031942) (lf 123156577583200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953567392) (lf 954868682575216704) (lf 12953567392) (lf 12953567392)) (node (lf 135805189808295) (lf 1130514567479771162) (lf 135805189808295) (lf 135805189808295)) (lf 105559827677191)) (node (node (lf 6375858207) (lf 94565114347564) (lf 6375858207) (lf 6375858207)) (node (lf 14698504387) (lf 963886876946251860) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 1130514569895690302) (lf 811091) (lf 811091)) (lf 7527136356769936703512)) (node (node (lf 92919873962120) (lf 981883681927544884) (lf 92919873962120) (lf 92919873962120)) (node (lf 9003002018649834406084) (lf 123153356193888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 8191327221019652587528) (lf 3244301) (lf 3244301)) (lf 810733701947621404)))) (node (node (node (node (lf 1335443) (lf 864776897476165660) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 1080962874669400116) (lf 3020251173) (lf 3020251173)) (node (lf 5973401685) (lf 126452293779558) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 8781587009179482718228) (lf 3522845) (lf 3522845))) (node (node (lf 663569) (lf 954863187835650102) (lf 663569) (lf 663569)) (node (lf 4362526773) (lf 864793391090106426) (lf 4362526773) (lf 4362526773)) (node (lf 12986944728738332016672) (lf 1103473178103300116) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424615)) (node (node (lf 87971199090824) (lf 810742498980167724) (lf 87971199090824) (lf 87971199090824)) (node (lf 116561924366530) (lf 105561572802624) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 1130531060557086752) (lf 131957033582760) (lf 131957033582760)) (lf 702645112806801432)) (node (node (lf 11208532131) (lf 819754095341912116) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989720716) (lf 116556689244244) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007221) (lf 1130534361642156102) (lf 2007221) (lf 2007221)) (lf 954846691940007960))) (node (node (node (lf 10000375941) (lf 963856090218020892) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 864791191127326774) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 1130491476527284232) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 7969759136447480545306) (lf 3309873) (lf 3309873))) (node (node (lf 46732801122309) (lf 1008911880922333248) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276715) (lf 1035930175722520634) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 1103512760522489876) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 119857237680274) (lf 864785693569187884) (lf 119857237680274) (lf 119857237680274)) (node (lf 5973352519) (lf 963882477154910284) (lf 5973352519) (lf 5973352519)) (node (lf 827437) (lf 1103512761596231716) (lf 827437) (lf 827437)) (lf 7822194189957278826520)) (node (node (lf 99517145063587) (lf 864790092555223092) (lf 99517145063587) (lf 99517145063587)) (node (lf 6510223377) (lf 8855473100950141190230) (lf 6510223377) (lf 6510223377)) (node (lf 2056411) (lf 1130534363252768862) (lf 2056411) (lf 2056411)) (lf 1008889887871205400))) (node (node (node (lf 11275411588) (lf 85770363551772) (lf 11275411588) (lf 11275411588)) (node (lf 3959840787) (lf 8265105215404137693238) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 1130525561388253192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227975) (lf 8191327237512327004198) (lf 3227975) (lf 3227975))) (node (node (lf 117110136348821) (lf 116559507701844) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405495) (lf 7896125303430559924288) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214755541699262988326) (lf 134704670638102) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 94569274638347)) (node (node (lf 990879889489084564) (lf 963864884968865836) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12101532535098593296452) (lf 1035940072937799756) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584211049) (lf 1130534359494672422) (lf 7584211049) (lf 7584211049)) (lf 810731504266543128)) (node (node (lf 88859811120685952352403462) (lf 954862085102796852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698602707) (lf 119855223963738) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 7969759126551875895304) (lf 3318163) (lf 3318163)) (lf 963862689703706652))) (node (node (node (lf 112711552966797) (lf 94569275310124) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566751396) (lf 100063612010550) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034775) (lf 1130512367516958732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490135) (lf 8191327255104513048646) (lf 3490135) (lf 3490135))) (node (node (lf 1677910037) (lf 11275272292) (lf 1677910037) (lf 1677910037)) (node (lf 5033746499) (lf 963875880487796800) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1130531060154433562) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105561169854471)) (node (node (lf 53330676293661) (lf 1035922479409578028) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436448843) (lf 8855446078252865290324) (lf 5436448843) (lf 5436448843)) (node (lf 2056437) (lf 1130534361105285182) (lf 2056437) (lf 2056437)) (lf 8486367048604578218008)) (node (node (lf 127554691563656) (lf 1008905279289163828) (lf 127554691563656) (lf 127554691563656)) (node (lf 9003002018649834291348) (lf 1080987063388291168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 909804095509020684) (lf 3244303) (lf 3244303)) (lf 6863008536317934354460)))) (node (node (node (node (lf 1089541) (lf 918820092602056732) (lf 1089541) (lf 1089541)) (node (lf 368677) (lf 7527109351664846848054) (lf 368677) (lf 368677)) (node (lf 66526963769431) (lf 131949449314410) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 882793492458504214) (lf 3195173) (lf 3195173))) (node (node (lf 1812127763) (lf 100066833236022) (lf 1812127763) (lf 1812127763)) (node (lf 8120705079) (lf 8043699252721969889338) (lf 8120705079) (lf 8120705079)) (node (lf 123709890961617) (lf 1130507970007253012) (lf 123709890961617) (lf 123709890961617)) (lf 3285391)) (node (node (lf 118757994471560) (lf 7527091331768779194412) (lf 118757994471560) (lf 118757994471560)) (node (lf 116561924366468) (lf 1035933475868033088) (lf 116561924366468) (lf 116561924366468)) (node (lf 7449960523) (lf 1130496975964553252) (lf 7449960523) (lf 7449960523)) (lf 819747501359153176)) (node (node (lf 12013854883) (lf 8043618184630142189620) (lf 12013854883) (lf 12013854883)) (node (lf 1958097) (lf 981902374967394390) (lf 1958097) (lf 1958097)) (node (lf 8121147479) (lf 1130534361910591562) (lf 8121147479) (lf 8121147479)) (lf 963853889852588056))) (node (node (node (lf 13221666949) (lf 1008892085552283676) (lf 13221666949) (lf 13221666949)) (node (lf 7583834157) (lf 8043699250522946633782) (lf 7583834157) (lf 7583834157)) (node (lf 123709622509721) (lf 1130496974085505032) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522869) (lf 8560172043696106668064) (lf 3522869) (lf 3522869))) (node (node (lf 117108257235091) (lf 105564391538752) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078618) (lf 102263037919290) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806341) (lf 137999446966294) (lf 6778806341) (lf 6778806341)) (lf 3219847)) (node (node (lf 1286173) (lf 8043699245025388494892) (lf 1286173) (lf 1286173)) (node (lf 5973270537) (lf 981896877006602316) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 1103489671985922086) (lf 62129856929895) (lf 62129856929895)) (lf 774702706844860440)) (node (node (lf 99517145063557) (lf 8043699249423435006004) (lf 99517145063557) (lf 99517145063557)) (node (lf 16175079633) (lf 117655798104150) (lf 16175079633) (lf 16175079633)) (node (lf 16779215068) (lf 666607513118081032) (lf 16779215068) (lf 16779215068)) (lf 83570937593880))) (node (node (node (lf 221195) (lf 819749701456150572) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 963870383869182006) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 1130534357481406472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195211) (lf 8560262121186212380714) (lf 3195211) (lf 3195211))) (node (node (lf 7822230220957885309074) (lf 1008923975550238806) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819316918) (lf 8855355995265201438784) (lf 12819316918) (lf 12819316918)) (node (lf 128108608643239) (lf 138004682096662) (lf 128108608643239) (lf 128108608643239)) (lf 864785690750451719)) (node (node (lf 2214846491) (lf 8265123224305089069100) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1080976069211586636) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192074449) (lf 1130514568553513002) (lf 132507192074449) (lf 132507192074449)) (lf 7896026202248525037592)) (node (node (lf 127005875298467) (lf 963869283015376948) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 1080983764853407834) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 7969876220142187741192) (lf 3383707) (lf 3383707)) (lf 7527046286976412385308))) (node (node (node (lf 139271) (lf 954862088324022324) (lf 139271) (lf 139271)) (node (lf 1499191) (lf 1080963973644107830) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 1103500665357533196) (lf 69825364451415) (lf 69825364451415)) (node (lf 3539291) (lf 8560262142076933308496) (lf 3539291) (lf 3539291))) (node (node (lf 48929945346057) (lf 126455112466534) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235326147) (lf 8265123235300205346880) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1130494776672829472) (lf 66527500755045) (lf 66527500755045)) (lf 1008923970718318603)) (node (node (lf 106113677893785) (lf 94566053920812) (lf 106113677893785) (lf 106113677893785)) (node (lf 5436448837) (lf 1080980466318475348) (lf 5436448837) (lf 5436448837)) (node (lf 2056439) (lf 1103503967650562116) (lf 2056439) (lf 2056439)) (lf 864774699795087384)) (node (node (lf 90067113590792198824411146) (lf 1035926877187637300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 123153759010912) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 8560027917512914272268) (lf 3195157) (lf 3195157)) (lf 819740900799725596))))) (node (node (node (node (node (lf 286739) (lf 7527109337371195686940) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 1035926877456089140) (lf 102266125508770) (lf 102266125508770)) (node (lf 999917878962176198) (lf 8053932132) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277079) (lf 7969876222341210996748) (lf 3277079) (lf 3277079))) (node (node (lf 9961448981879765155846) (lf 98967321657396) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 105015642841255) (lf 7896071256936496496698) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321431) (lf 134700106694676) (lf 15101321431) (lf 15101321431)) (lf 3490145)) (node (node (lf 2214797321) (lf 11275321464) (lf 2214797321) (lf 2214797321)) (node (lf 1613893) (lf 1008911876358930496) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1130512368859136032) (lf 66528037642341) (lf 66528037642341)) (lf 8053882891)) (node (node (lf 123156108116120) (lf 7527091336166825705524) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912724033677) (lf 1035944470581657684) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1103496271203270726) (lf 2056403) (lf 2056403)) (lf 918817894920978456))) (node (node (node (lf 1409392645) (lf 8855392004271011168284) (lf 1409392645) (lf 1409392645)) (node (lf 11611177100) (lf 7527136373262611120182) (lf 11611177100) (lf 11611177100)) (node (lf 6510288981) (lf 1130480481410842632) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 972881979022753814) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 102265856540730) (lf 14161240211) (lf 14161240211)) (node (lf 8120705049) (lf 963872581550260282) (lf 8120705049) (lf 8120705049)) (node (lf 1013431976714764448) (lf 1103496267847827476) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391859)) (node (node (lf 85232590831888008332066826) (lf 7084387488397454164012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023044291) (lf 1080969472141819968) (lf 127008023044291) (lf 127008023044291)) (node (lf 876645) (lf 1130514568150859812) (lf 876645) (lf 876645)) (lf 1008898685709058072)) (node (node (lf 1351717) (lf 7896071253637961613364) (lf 1351717) (lf 1351717)) (node (lf 1958087) (lf 1008923972731666518) (lf 1958087) (lf 1958087)) (node (lf 7986798679) (lf 1130531063778312272) (lf 7986798679) (lf 7986798679)) (lf 8265123213309972791320))) (node (node (node (lf 319495) (lf 85770363502620) (lf 319495) (lf 319495)) (node (lf 11216124835161132335120) (lf 918834387595395126) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 123159866687640) (lf 1130512367248523272) (lf 123159866687640) (lf 123159866687640)) (node (lf 3359035) (lf 8560054952304818077732) (lf 3359035) (lf 3359035))) (node (node (lf 99516339658901) (lf 112161461141580) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823350956087) (lf 1080966172667363386) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 138001460477974) (lf 1892455) (lf 1892455)) (lf 3441023)) (node (node (lf 1279039888305635348) (lf 954857685714108460) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7047159877) (lf 1008918475173527628) (lf 7047159877) (lf 7047159877)) (node (lf 13503521126143666995246) (lf 1103496269055787046) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 7896017195049270280216)) (node (node (lf 810740302977712260) (lf 918833288083767348) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5704933443) (lf 1008926170010091610) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 855758700152012808) (lf 3187075) (lf 3187075)) (lf 83570937643032))) (node (node (node (lf 80999653353768227677749252) (lf 981879288041783340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 981884782781349942) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3424597) (lf 8560181070686570725444) (lf 3424597) (lf 3424597))) (node (node (lf 84022336846697872777953286) (lf 119858042585178) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532513) (lf 954868681233039424) (lf 532513) (lf 532513)) (node (lf 128108608413863) (lf 1130507970409906202) (lf 128108608413863) (lf 128108608413863)) (lf 864791188308672523)) (node (node (lf 6375596059) (lf 1008900881242652716) (lf 6375596059) (lf 6375596059)) (node (lf 13758980291) (lf 963886875604074580) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 1130531061228175402) (lf 974947) (lf 974947)) (lf 819738703118647320)) (node (node (lf 128104447402149) (lf 963869284760207412) (lf 128104447402149) (lf 128104447402149)) (node (lf 1531272257522401300) (lf 1035951066443448416) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293449) (lf 7969903241739952013320) (lf 3293449) (lf 3293449)) (lf 8855211860285916020764)))) (node (node (node (node (lf 1204357) (lf 7896071240443822080028) (lf 1204357) (lf 1204357)) (node (lf 102266125508770) (lf 1080962874132480052) (lf 102266125508770) (lf 102266125508770)) (node (lf 1108007568553951430) (lf 8456700004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3391773) (lf 972858889278242836) (lf 3391773) (lf 3391773))) (node (node (lf 5435957257) (lf 837769597523804214) (lf 5435957257) (lf 5435957257)) (node (lf 135252212596902) (lf 8486367067296275890234) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332689952801) (lf 1130491477332590612) (lf 53332689952801) (lf 53332689952801)) (lf 3506533)) (node (node (lf 119307817394325) (lf 8486313016404165951532) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042086981) (lf 105560230625344) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 1103500666699710496) (lf 132506789404841) (lf 132506789404841)) (lf 702645111464624152)) (node (node (lf 2617548835) (lf 8264961099116549947444) (lf 2617548835) (lf 2617548835)) (node (lf 936861435992506508) (lf 116556689129556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1130525565549002822) (lf 1728691) (lf 1728691)) (lf 954846690597830680))) (node (node (node (lf 10000343173) (lf 963856088875843612) (lf 10000343173) (lf 10000343173)) (node (lf 909359) (lf 8265006136212335362102) (lf 909359) (lf 909359)) (node (lf 66526426865689) (lf 137997836271624) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 936859778536783894) (lf 3178801) (lf 3178801))) (node (node (lf 46731190542357) (lf 954868685393788992) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8855419042361449857082) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1130525562193559572) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 120407060603027) (lf 837764095804915756) (lf 120407060603027) (lf 120407060603027)) (node (lf 5973270597) (lf 8855392030659290234956) (lf 5973270597) (lf 5973270597)) (node (lf 925773) (lf 1103503965503078436) (lf 925773) (lf 925773)) (lf 92369178263576)) (node (node (lf 10773132750418740527108) (lf 8486367063997741006900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6510223437) (lf 117655798054998) (lf 6510223437) (lf 6510223437)) (node (lf 135805122822326) (lf 1103509466550960216) (lf 135805122822326) (lf 135805122822326)) (lf 1008889886529028120))) (node (node (node (lf 92919001325701) (lf 1035913684658733084) (lf 92919001325701) (lf 92919001325701)) (node (lf 3691421747) (lf 954863183272247350) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1103500665089097736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 8560172046994641551398) (lf 3277119) (lf 3277119))) (node (node (lf 117110136316053) (lf 963886879764824148) (lf 117110136316053) (lf 117110136316053)) (node (lf 96111964126363120197550110) (lf 1080966173606936634) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 138002265882646) (lf 61029808136231) (lf 61029808136231)) (lf 774704900767711239)) (node (node (lf 86322065875085) (lf 954857687458938924) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973352457) (lf 112158642569292) (lf 5973352457) (lf 5973352457)) (node (lf 16108085478) (lf 1130525563401519142) (lf 16108085478) (lf 16108085478)) (lf 810731502924365848)) (node (node (lf 10846928735012479320070) (lf 954862083760619572) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698586323) (lf 119853881786458) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 7969714090555602108424) (lf 3252619) (lf 3252619)) (lf 774711505353801756))) (node (node (node (lf 95118293049477) (lf 94569275146284) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 1035927976699265078) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3359063) (lf 8560262135479863541828) (lf 3359063) (lf 3359063))) (node (node (lf 1253401) (lf 126455112319076) (lf 1253401) (lf 1253401)) (node (lf 12953567392) (lf 8265105220901695832128) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394310) (lf 1130517866014703642) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 105559827677195)) (node (node (lf 1318945) (lf 1080958476085919788) (lf 1318945) (lf 1318945)) (node (lf 119860459299010) (lf 981901275053113428) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 1130517868430622782) (lf 679987) (lf 679987)) (lf 7822284261949826400280)) (node (node (lf 127554691580068) (lf 8855419039062914973748) (lf 127554691580068) (lf 127554691580068)) (node (lf 9003002018649834406036) (lf 123153758847072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 8560262102494514708488) (lf 3293453) (lf 3293453)) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597587) (lf 8855301932278463594524) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 1080962875072053300) (lf 3020251149) (lf 3020251149)) (node (lf 66526426882133) (lf 1080990362460094566) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 8191327227616722354196) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 963870387090407478) (lf 1204243) (lf 1204243)) (node (lf 3691421721) (lf 864793391492759610) (lf 3691421721) (lf 3691421721)) (node (lf 1585320401054597152) (lf 1130494775867523092) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457383)) (node (node (lf 972865490711117960) (lf 810742499382820908) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 954875284410613892) (lf 1035933474525855808) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638249640) (lf 1130534359092019232) (lf 15638249640) (lf 15638249640)) (lf 702645113209454616)) (node (node (lf 11476967587) (lf 8855256909476329340980) (lf 11476967587) (lf 11476967587)) (node (lf 1712331) (lf 981902373222563926) (lf 1712331) (lf 1712331)) (node (lf 2023543) (lf 1103496271471706186) (lf 2023543) (lf 2023543)) (lf 954846692342661144))) (node (node (node (lf 11074117765) (lf 963856090620674076) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 8855301946572114755638) (lf 4228243495) (lf 4228243495)) (node (lf 8120901657) (lf 1103472077786349576) (lf 8120901657) (lf 8120901657)) (node (lf 3375413) (lf 7969876230037792391194) (lf 3375413) (lf 3375413))) (node (node (lf 83417800140907063963435012) (lf 105564391374912) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 102261695742010) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 119859250954395) (lf 864785694508711980) (lf 119859250954395) (lf 119859250954395)) (node (lf 7047094343) (lf 963882478497087564) (lf 7047094343) (lf 7047094343)) (node (lf 630829) (lf 1130534359360454692) (lf 630829) (lf 630829)) (lf 774702705502683160)) (node (node (lf 99517413499043) (lf 864790092957876276) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396716473473078755344) (lf 1035945570093285462) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056379) (lf 1103512766159634536) (lf 2056379) (lf 2056379)) (lf 1035911484024848408))) (node (node (node (lf 92369178402948) (lf 1080949680529866780) (lf 92369178402948) (lf 92369178402948)) (node (lf 12282405043) (lf 963870382527004726) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675210) (lf 1103509461182251016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408201) (lf 8560262118987189125158) (lf 3408201) (lf 3408201))) (node (node (lf 117110136283269) (lf 116559507816532) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935583414) (lf 8043699256020504772672) (lf 105565935583414) (lf 105565935583414)) (node (lf 108203214782563847118569510) (lf 138003205521430) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 100066832859147)) (node (node (lf 990879889489084556) (lf 963864885371519020) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12101532535097922191368) (lf 1080976068272013388) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7584211025) (lf 1130507971483648042) (lf 7584211025) (lf 7584211025)) (lf 7084369463003828371480)) (node (node (lf 100616656707747) (lf 954862085505450036) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430134467) (lf 1035947768177016922) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935)) (lf 92369446535196))) (node (node (node (lf 94568470126724) (lf 819754099502661684) (lf 94568470126724) (lf 94568470126724)) (node (lf 134152566751380) (lf 100064014663734) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825498701915) (lf 1130514566540247052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359067) (lf 8560262136579375169606) (lf 3359067) (lf 3359067))) (node (node (lf 48929945346069) (lf 11275321444) (lf 48929945346069) (lf 48929945346069)) (node (lf 13356277955) (lf 8855401031261475225664) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 1130534358689366042) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 105561169854475)) (node (node (lf 53330676293657) (lf 8855473077860397006892) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921869) (lf 1008922872817385556) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 1103490773510832196) (lf 2007267) (lf 2007267)) (lf 864774698452910104)) (node (node (lf 1400875) (lf 1008905279691817012) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 123153356243040) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 936825693675896844) (lf 3260687) (lf 3260687)) (lf 7084369465202851627036)))) (node (node (node (node (lf 872488965) (lf 8486421093999130017820) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8043618185729653817398) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 131949851967594) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162407) (lf 972865486348091414) (lf 3162407) (lf 3162407))) (node (node (lf 10403094675) (lf 100066833285174) (lf 10403094675) (lf 10403094675)) (node (lf 8120623129) (lf 8265060181606887161914) (lf 8120623129) (lf 8120623129)) (node (lf 123709890961569) (lf 1103489670777962516) (lf 123709890961569) (lf 123709890961569)) (lf 3309935)) (node (node (lf 1269787) (lf 819749696892747820) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1080969471202246720) (lf 1630279) (lf 1630279)) (node (lf 7181459499) (lf 1130507971080994852) (lf 7181459499) (lf 7181459499)) (lf 864783497632940056)) (node (node (lf 15235080355) (lf 837768493851426868) (lf 15235080355) (lf 15235080355)) (node (lf 1663175) (lf 1008923970986836054) (lf 1663175) (lf 1663175)) (node (lf 8121147447) (lf 1103500669920936016) (lf 8121147447) (lf 8121147447)) (lf 963853890255241240))) (node (node (node (lf 13221798021) (lf 1008892086491807772) (lf 13221798021) (lf 13221798021)) (node (lf 7583670289) (lf 8265060179407863906358) (lf 7583670289) (lf 7583670289)) (node (lf 123709622493337) (lf 1130507969201946632) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178809) (lf 8560181050895361425440) (lf 3178809) (lf 3178809))) (node (node (lf 99516339626131) (lf 105564391587904) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 1035930175990972474) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258181) (lf 134701180551190) (lf 7047258181) (lf 7047258181)) (lf 3416479)) (node (node (lf 18143888236565) (lf 918828888695078956) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047012361) (lf 981896877409255500) (lf 7047012361) (lf 7047012361)) (node (lf 69826572574827) (lf 1130511269750145062) (lf 69826572574827) (lf 69826572574827)) (lf 6715425574329711493144)) (node (node (lf 99517413499013) (lf 8265060178308352278580) (lf 99517413499013) (lf 99517413499013)) (node (lf 132506252353741) (lf 117656200757334) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983)) (lf 83571340247064))) (node (node (node (lf 352267) (lf 837764099965665324) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 963870384271835190) (lf 12550856883) (lf 12550856883)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 3178833) (lf 8191327250706466537534) (lf 3178833) (lf 3178833))) (node (node (lf 7822230218758660702340) (lf 117659019280470) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 918839885153534016) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 1130491477735243802) (lf 135805726957799) (lf 135805726957799)) (lf 981879282806915079)) (node (node (lf 2214846487) (lf 981879283478380588) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 112158642733132) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175186152) (lf 1103496269324222506) (lf 16175186152) (lf 16175186152)) (lf 8264961083723387158552)) (node (node (lf 100066833784994) (lf 8486466143189543338036) (lf 100066833784994) (lf 100066833784994)) (node (lf 46734814781461) (lf 119854821359706) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761)) (lf 7895981168451274506268))) (node (node (node (lf 253969) (lf 963869287578779700) (lf 253969) (lf 253969)) (node (lf 4228309031) (lf 100063612059702) (lf 4228309031) (lf 4228309031)) (node (lf 69825364451359) (lf 1130522263121756172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3318163) (lf 8781623070961850581072) (lf 3318163) (lf 3318163))) (node (node (lf 5972893719) (lf 131952670539882) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 981890278594658368) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 1130496975696117792) (lf 7047274597) (lf 7047274597)) (lf 126450683117579)) (node (node (lf 123705863938201) (lf 94566456573996) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535388872717) (lf 116556286427220) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1103509465208782916) (lf 2023651) (lf 2023651)) (lf 8265060162915189489688)) (node (node (lf 90068884478223274941366282) (lf 98963160858676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151174) (lf 1080990361923141732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227925) (lf 7231889365801174908940) (lf 3227925) (lf 3227925)) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p26373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c2ef486d87fa03b20eec5b703ba075c16e41dd80223c6c111807d0b6e16242ba8eff03ba09d443688ab114a3474662807705b20bc40a8817d193609bc07a871a9157004447c89030a8223fc2b083bb00f522962db81f91156150c452486d90de21d42a1886c9e3716dc79c407d8b6e01f478d861f1e77088c79cc19b04213cde75f82409e6b08ac02385b7010e3c4c2fa82df0b9e0b5c311827d039d3cce78e82df04fa0b5a30fc5b712d60b720e5c1cb0c3d3c9e0b180e69e4b0b7c16c4f1b8b6e0b647928f271a2e053467b807d1e6631740468043043e35a4114805f04260b7c78d8f12829b053436f4f338b6e0b744b58f251e6300dc797c1e500a93cb617382409e57090475f81ce9e531aec30f4f2782de36ca792c07d1e4716dc1128f1f844e020e0cb821080fb1b546b48db30106085c64282151a6e00dc03b8151196e053467b8f1f027a01f278fc03701de040c0298c5c80fb020c36a8d691b66085c64282151a6e00dc03b8151196e08a402f809b00fa337402281631e3e20ce07386050703173c2fa808684130e7c1c183811b2a360c1968daa80fb02546d5839b1b6a3374239807f00fa36cc04186d51ad2017c2c3857d04123c7c07386030b96182c092812703f211346ce839f1b2a103c1fe88330f3e2efc0bf847717413c7e2db827d05b93be60bc80871e2e185a6d9c5b71e051b7e2db85b5026d17762db82f105ad1766303869d0c490aae04681fb81ce013430081cb8d76177a041cefb19ba0b7c36a8d690b6a16dc0e5892b12c207ec36f808300be161c2be8f151b560e6c6da83991b2a103c1fe89508397072c2ec852712fd072e2db81cb05b1082604b809d1df1072e16f85dd1b6a33740e580830bb216dc2c4857d05820b7413e828f03b6075c1048d691e3e33dc04e8db305563c8c1d08d9c8557180c2e585c90c02171c2f4809d00be0114155801d001a064469b803b006e079465b8c8518ba02240a180669b6701142da80ed01ce0fdc07c80ff091636cc68b42ab85be011430086030b8e172c31f85c91e4e07241558f251a6e06a40064f2785be16241348ec30552079407d8c5c9e4b072415581ad1a6d3c8e17a8f21874a3652155c2a90556243c07f84fd1e013c7e02285b70b6a16242ba813b001e025c04f8cb704ee03d40e480e71a6e180413785c70c7e0aa22eeccdd008a020c2db85b50b1215d423e85dd089a33dc09d86d5001e005404b809f1ad232dc16e827d01da09dc30081c90b8e34dc30d819104de00ac0d74f198baa189a2eec47d08e617642c3857d1b3a0e7c207852712ad072e2db82d90bba21bc2db885f0daa35a40fd81cb05e117762db885f0b6a219c3e781370bb921a631380870baa17e236ac5b70419072e36986d50b6a219c43a808305be06044348f1508ee36ac1cd8db48107020c78d8cf68387070c00881ca81073c6468b808300fe16dc2da8137029604f40a68cb7190a009c03385eb0b9618c4042807f0b6e0b6416f82409e3b064c0e74db3893236ca78dc16319b93c660af8cdc9e2f1aec2f84f15812a3c4e1208f118c5e3c3e2e385f1010d3c3601a80769e1736541cf8d9c9e1316d42c3857d10ea219c38c847d08ee2194434843d08113c1e0ca81de9e0b0fac06f4f0385e20b62780c5990b863a5674a85b29dfb00cc02a4ef999ee3bd62db85b5027517760908cf68bb30b044b98ef512e216642e186c10bba1abc77c8db312d616c42ec496b8b1215f414745d99b723bd44b88973058216642e186c10bba1abc77c86c70bb21a540e68efd063e139c26b896a9dfb33746d985870afa102c6ca83fb12a93be64b985990b0a15f420885b309f63be427881db10d53bd677a8efd12e13bd62da895f12e6259c23b8ef51b693bf62db82d71dfa247a77fc5b705b93bf6178829f03061cda77dc5b705b13be64b982c112d616844b685430b861b042ee86af0b6613ec280896f1da3157c1ce8564833f10c41d9850d1da106760ce819f0b21176e2ed86b89def164c2de4ef58582259c239897112e6166477686c10bba1a0435784310b6610c42398491075a13ec286856512dd3bce0b984929de3166c28285b29ddf04840a34eed8b32171231cc6bf0c713bae0638ee58b2a3b92774c16f05e13b9e2d3832107fd3b9612b82769dc7199c1f24ee18b4a171276fc4911dbb199435f86829db7164c1e6843b08de03241f74ed98b26096406782769daf0f141f246a98d5215c2308c6110ccf1ad433346778cc61b0c33b4ed587fe3b4e331866f8d8619ba768c5b31d9f1244766c6b30d6a1a12765c4151d930f0c1f14ec7857e3b160cb820a9d87165413a4ec19d8237a419b8de29d833af46f5833b1bc13afe30f86bb0c5d0afe2db82be9d7b0d3419a8de49d7704340294eb98d3a181a75bc25904e93ad623483909d67044c0294eb187363a9a757c10f08913ab623483949d5716dc5654ea983d60152206c0bb036e006a203c40d0b02101a250c4a10b793a9e624844d18a93a961cc84069d47161c2bc8ea188e216f274fc6b10d171afc3454e9d8b0e15e474dc4690b793a662c785811d2f076c1474e958d5e3a4e36186c09d23029c09a4e8f87a20f4c00d4e8d8336078a745c4750796113a742c41b075e3a12744c42108622bba52ac42108622952743caf908362c2a5a2c3b107662d12742c32106a9) (q (ReplayFast.packedGroup 6 0x21bc293886a90eb33942918cec90db3a9c61845cd8b6e0b7436a824712d5092e114822b1a71091e7a985b71df60b7c16e827d03b6153c2a88ed10aba0e9c1d481e703d2180c649824b0c661ab42e6860510da08a4123486d808a35946ad887502d621b2123c04507520e9c1d1805f048e243c0b58ef51b1e31546988d9b012e064401182f50019324e6698ccd067230ba02bc02f00ad317e04f8ef4827f324c7af8c5f027e318a7afc1450282322a649cc8f19be050c6324c67992603c466042478a9e154412346478c8e319c6364f5d9aba0e7c6ad4f358b6e08341088213031a3cd27adc0471e3a074c2678d5a9eb3048c78e4f578d5a188a7aaccc5193630f47a8c0f301cd3cce046808b184d191e10d82171a39178e35685e28c57011c7a840ed808a021c0ee80ec8c43025404345cb8d86191a2e3c091011a30d20ffc193008e16dc0ff862b0c5a171c2e5862f0c423ccc1204c67842a319a7a9c0050c3d3d46010804c9e9f35142678d849e9b1af42f54f4b9e2209127a2c05f008e064c2e781ff0c421af431641238246188a7a1c18105e13d0602385ce9e7f14fc5ed4f038be21aec2f44ebb8116086c1224db3805a01da6b1c5b7158a14fc55f49838b6e16d45ec8ac10242212a4bbc5b9005a00bc0ac45d7810e175c2fd47cb9ace16c46b147c1808e01246a14635831a08422e7c19303a10c8e17a83fd0645007600a8210800b01f42db801d1e4611fc2e7800505b20b740ed82f105be01fc11a805f0c6a085c120862f0c62171c2e5862b0bd61f041cd890f0dbe052c1cb813d00ce000c01381ff0a4632923e0c5610f82155c2aa8cd31b4e058c0f38cef1a561b7c09e8f408f8325dc4c1897a8c6b0bc4630816302d6318c64086df02960e6c0be8c5f0ac231ec07a85570f821f2c2a187c4800b01f42e7823500be11fc00e8f230daa16dc16c82dd05be09f40028c610c6a085463381e510e2309a31acc61008a08d402f85870afa18d463d839b19020e5c1cc8c7718ea103c29183fd12ad001616f80049307150c4c148a9805e3aea002c05f042e022c00246d3873e363a2e7c47f003a3c8c36a807d18da173c045805b045e16dc16c82dd05be09f4662800510e2086c61e81e51a39173e00e8f230daa31b403e85b90b6e0b646d98cc51e7e05ac36f814b1aca05f464d839b01ea15846b083a10aae0e446ae83770f0911fe00e8f230daa01f42db85890aea11fc636822f00b6022c6d982d905ba09f466288750b9e3cfc77a86df02963d0c007801504ee086c0e08d1c8b9f01144388087187a17d42e786d30c0a039a43ac097013a3bd467246d381de03d4028802f193511fe2db8f0300fa08d402f801d1e461b542db82d905ba09f423f8c610da6085463388750ac231ec2ab88ff03f222a243ac39b190205ac4388f47184d21c6022808d01f6021c2f885f50b8e173c2ef86050003013400080e68da7011416f823500be1b4c31a8c7b10de148c1cb8c768e7700c47544635812a18d2123c247010d1b4e0b1816b18c6320436f814b073605f462f856118f603d42ab873a88ff0b7c11a805f0b6a085c0458f4510de219c43a86d30a7e11fc4388cd91e930e6c2b04f4780620152369c6d31e253d1610b823500be022c7a182df10de21d429f8871000a15841cd890e9e870b7c2c485751dea1b7c0a5800f002a04f40be827703823d0464980f50e313d0604580291e7b019c1208f178bd61af43184eb18d5a181258ccb27163e150c58c491781220b9c78948ab85ce34420eec60502471ab42fa401d803a00dc78d807d0b6e0b6416e82df05e205340ee8213024518d60438557048f17e412385d58baa18d2091c5b70b6a22ac03f80851e7e090431785c70d36243c1cd83a50742158448b816319a6333c2ab8523158e048c5ee491799de33b467585570a4623fc2a381e7099233d2487c90f19e605ac65c490f82c6059c66c48ab90b606542c2857d000a025404688ab187a35840f28ea9073213bc0f048ab812a16d4455839f07320e946cc860319de368c29181e5089a239a455c08d0b6a22ac0f281e703b630c462386030abe31641cb8eb10aaa13245ec48ab811a16d402a8c310c060e5c7588c490a46239a002c22f04823c4c3178005008a01242e38cc5199a18ac1cf81ff0a46333a42dc05d00be3392301c095011a31320eec195006e16242ba8f0d04ee072200ecf1b00fa16dc2c485750446077416c82dd05be09f413a82f1029a3c3400e860310b609bc2c4858701523224645822f02c622aa42dc85b122e24440ed8543121d22ae02e8045013a3c4c04a808d11f2161c2c28c2b195200b41cb839900f6006c1c383048c07338479e8602803b088c1788f0d05be3d0400e8561077601ec78b8cc119c202744554f17842a33946628f1719353d0679e82151e7f33940b18cc49e7b33040b18ce0803b088c17885890aea09d400e8ce10c0701743014f17813a23e2786c1511e1923e6022826f01ea0aae15480e70c0218fa00ec21519ca3314022809d11f201dc00e8035005a326c1558c3c91f305440be8c9b04de03d43a787510a7e1d52301c2230b12161c6608ce11a3a011404e88ab00f601dc1b881510152324c00d80f505e60d9c0738d270c06148c2e5865d06c522ae022801d006a00b46498c39055703d415546018d761802452c04d010e) (ReplayFast.packedGroup 6 0x33642268cce9f173dbc7c54f8f9ad635c41cf844d1ad93e367ae844d1ac93e2e6ab82351ae93e2607980e890eb015c43a8cf69f0f31dc642844d06cb148c1b24f6f84663dba100c2010a6e0d8a005c233055e0024005812b06be080a076c3fd01d93e161cb8d6c9f070b9415789269f0308a41168d569ecb021c7a585f10d7618bc7b28d57042a347a7bfcf7f047208ec69d4f7f9aaa08dc6ba46d38da6366a7bec5b51aae35742df844d17b53dee2918aac90d321a40e84f7981f6000a353c6bf0d4e15c22f7c0670bde189a533c5b50b6e299c16182c715653dde2da85b7145a2c141648a88859f0abc1674f758bc618ca37ec5b90afa161c02f806119fe35747ae839f072e0ff420784a91ac2123c37e4f6f847635a27b2c2e504913c961408d6c83f70a046ab40038086000433f8627039e001c00181fa8003010c2f386090001048e09181d294cf16d42db8a67058a287a2fec5fd15213c0e67b82af1ad1322e781808698bf178c2f648e1813a039a36dc3cb08ea1142359c47517dd192635f86488cf316242be828a8bdf19fc2f74661830612b22ebc5d70cc118d631a80ad0162209231ac79101661c422edc16f05d915a633f85d288ff003c016815b02710aae2ed866a84333b3424941c18aea162462f8ef5029a09dc00a800f038103f622886c501ef1afc33c40578aea16d42c485b703fe015c45c80f70276027c07e889f052a09dc44340fd8b1215f414685b700ae0b6207bc1ff120616dc453805711720b1416c8ce680af16dc31a80f719ce015c07e82dc80af03dc15581ff0e5603ec07a805681fb18d407b8ce703fe08642be8589051e11fc2da88e71206060c4758477075233ca07bc635055608640b785b503fe239c48185b7027604dc007809f02fa060439588eb00a211dc2b4849301fa03dc615456988ee1a0c34386bf0d1219e436584510ad2171231ac5b703fe229c48185890afa0b0431a46658d6a1aca31ac2c90c690aae0ff8665110e16242ba827701560aaa332c269043216dc0ff85b51972053409d8015001e027c644826f1982070679181c0843316dc0ff88a71206086416082c51ec908662db81ff114e15d42c4821919be317c77a8cbd191e003c33288e104ee1b1444386bf04a2192415946658e5601440798c34843307fc332872b043216dc45385750b12238436286bf0c920aac055827719e2221a332c21902020aaa02bcc8b00ae30c2155ccb918be322212ac6bf0cc9086610c85b71e4a057c0ff80f90e56238436286bf0c9216dc0ff88a712061b6c33e82b304aa094415548e18b6a239c48185b912023bb4239847708fa23ac470843d094d08660ff82191ecb0bb445c4cf184a20aca10cc1ff043118d6146889e843316242be828d113e0a7448041ff843207fc31a8cf1198e3d94681815f008a16d42db813b002a3dbc6ab822900be245a7b7c5b704213d966788f650b6a16dc09d814d002a027c10885750b1215f41128935051a09dc490829512213d962da85b705be0bbc09d8137029a005404f813d18de327402d808b004e019c2f586bd0c6209041148eab8422355a678ccf11eca16242be828c99e316242be828d0bfb0b7c2db8cf10bfa3aaa7b2c2eb19c316dc6704eff8aae2b1a67ac5b7125e25fc16289348c6b07fc10c8cf50c6a338a67acce70b6e3c6c77f81db19ea24bc4bf82c505d624d267acce70446079c1758cf505c22c3c7b28b169dff339c2db82eb05c233866788a908c6b07fc0e682eb03fe339c2db8ce103fe339c2c4857d051633c2123c0470b6e3c740e7863519c907fe2db82d904323bfc1238ce30456011c7a985b705be0b7413e83a3073a33b46778061012a07fc1208ce50c660844356818d0c46073a123cf1b048d3bfe2c4857d0b6e3bfc77a8015051e08441234f6d83b60a2a678ccf105860b245914cf195020b1451a45fd858e288a10cc2190bfa33c41098f5f1d5616242be85b705d60a345488a23058e355c17382171ede340a678c2190bfa16dc67382eb19c30b845484c6383020bba3b5c3bf0ac117f610986d50bfa339410a821719c2318c01b85b705b216dc03b82f102fa33c43b545fd84261b544b54219842617f436a896b043133c67868c8b020604146188eb319e1086610986d519ca08647b64f738b4611e42e24f6d8bfa33842c4857d0b6e0b7414781db03ce3b447b1c54f1ea517f67b185fd19ce084c7af8d570b1215f414682eb042e28d463782e7029a340a2fecf631eda3dd47b985fc9eeb09f477f8f6b8506331a7afc5b71ed517f613e8eff198e011410985b71a763dd468f81e5032a30fc1078ea701f6355c0468217009a31bc2f08c930d7a32742fe80991ebe0a5414c8b209eeb3bd42c48575034e09d413e8eff013e327413789b1053a28427b9c27d1ee33bfc1754f6f829a31ba7b6c27d1ec616dc16e8ce69ec70b047b182c905860bac5914f6b841e005477a4f69831a083a7b2c4fd16413d8e1608f63058a3d927b3c763054a26527b2c5890afa0a341758a349ec716242be828d15013d8678682f09ebf16d42db8c93193a02dc09e8136992716d42db8c929d4f16d42db801f004231bc64e8c93813e053c09c496b8b1215f42db8f5305ba0b6414781db05e2153c0a68ed103ce191a33ec25305920aca326c64d0ca619f422846c18d861b0477645cd8b9a))) (q (ReplayFast.packedGroup 6 0x35b42ab8bdd1e96148c1098acb841a355a1b0c06d067208d41d685610c360e942db8361042208340c68213121e35544388d4e921f017402180870bea1ab4311806d1e26073c13e8a6686c3017402180870be61af432e862d0c160eb411a8561067201b408f85b50b6e260c438800b9e1635a4781800b155e0ec41b048718b6a155c2df8be28c3716142be8acb1b2908d619c805d023e16dc11a82dd04fa186c78d83a9074e243c66688711ab5186e2db82dd04fa017402183a9074e350c6c7822b02ce3cd40438f591ab508d619c806d0b6a16dc11a8f1b07460e9c30d4d2582c6331a11ac33900da017402185b707520e9c4248d431ad608dc04385f10bea1aec356862f0c4608d4263854f0aa23d2c124821314ce083413e8f1d1ab508d66a180430b9e08d2565c4f91595346e79f8bd6992f35b42918bdc98eb14fc5574acb8aae2b162da8be317ba150c5ec45e98bd22b045628acb17c22b3c4c14be19ade0e646b54acf8b6a16dc15785bf15652b2e5608dab07323652562cd610732356a560c39d074e362255fc3a91f41260e2da85b71b1e35946da839f055e3dec6cd42d180da01746da8d6505a2366c1b2c2f506c9216678d85b50b6e16fc5598be1055e14747ae461b9ad6356c30d8d84909305940b38d708247048c043469f84623c7230dc2af0a422ab21c0c08703ba03a20d8c39b1add01b60d8806d074a0ea41c081b100da0ea41cd83391ea635ba2fcc5b71ac62b020d8c08d036117a61cd83a51b1108e66cc8dab0a4608e2100c60b0c5a19741004239863e16142be85b7047235220d8c06d074206c2119c2e5152106c60d8823302ca01b402e8043010e17cc35e860b0c5a19742f485f904020e946c245f98bd201b41d283a91b2917a60d8823300ba059402180870be61af4305862d0cba17a4100806d07363e72100c2af0466059402e82008bd301b419c82d387360ea46d541b180da0e8403681b11e3617e478d85e883630b4c036869f109201b40b2805d0476010c04385b7041a0844109818d032e0e942f886bb0c5e186c11d8d25004606c42968244909308ec02e81650086021c2fa86ad0c460c7c4248d451e9e074c1428cce90930174021808705ea21242e4c5f30d7a17242f886bb0c36177c02e80430b6e08341088213002200540c681971a36008c006804d035e026c0778269067a0ccc64b8d4d1e0a34fa424c0430b6e133c108818d10d11a7e2f485f9874a356a2f4c33907363582169c06d07523c8419c839b1b5508d602185b71a86356c108818d03a101b6036823505a30e7c6c78339072e368a11ac08d046908e627c84cf157d08d60368d9b046a35c47cf8f52846b3e7c0368db500ba010c0b2823b010e17cc35e860b0c5a197411a8f1b1f26359211acf9f00da36d402e8165008608ec04385f30d7a18b46a782351aca148c1578193040508d60368f9f1b6a01740b280430aa6075611d85b71e96084c1078197043a34c2036c06d1f3e3eac0ea8235000a3e3c19c8f96846b059c02e82af011a08cc0218087046a17dc2df869d0c9e0b4c16885b7053a2b4211ac39f1b2a0ce47cc41d5811a01b47cf823900fa08d47d5839f02ce017402180870bea1ab41c0862306720e5c0ea43819ea635aa0eac235008616dc6a48d6f0326133c16e827d03a908e67cf8fab00da059c02e82af047216fc2db8acb0afa0e7c2c284f9158a14f456783970ac108e611c808f1f3108e66aa8193046616d41cf8043010e17cc35e862d03fa082410b82f9190a0e0c1b7406d9f3e01b411c8f1b000a355a11cc2391f3e01b403e8fab011a08bc2da85b7042200641b78371072e0834109857d073e161427c816700ba010c04385f10d7617a432f8c150d3e0e0c03a85610bf211dc1c08983076e35242678d88870314fc2a08d630242212203ec07d1ae908e60368fab073e3e7c0b3805d008635a469c8d57047202341c08623047216dc16e827d1eb517e62dc85b7072a158403a885902422b2c562853d159d08266ca83331b0501b67d5808d00da3c6c7c683971e363e8a036cf9f05823dfc2be85b51f560e7c2c284f902ce017402185b7010e17c435d85e9041216fc2fc820d042200641b7839700da04845658ac50a7a15845674c15803e01aa036c3710426010c04385f10d7617a42be858509f201b434f80750ac2216642c88550a7a213a34fcc7b067231d22fcc5bf1f3e01740b382c11efe010c04385f90cfe1a7c2be8fab073e161427c8f8d1a72133c60a85250a95082602e85b50b6e35a41068211042600640cb836f1a6e0dc4104802300d632127d5cf9f089a36747d58d5d046a059c02e80431f5e02340434faf9f3e11346ce8fab1aba08d42db85f50d5a188c7d88d6d05ba09f47d780051a893ec62fb869d0c9e367411a8167055e16fc17082d09f5702347d54faf80863c727d6c27f1a893eae7cf844d1b3a059c02e80430b6e3c6c1088d45031a08e404385f50d5a188c0e7827d05ba3e441428d6c9f3f0e747cf4fa984923afc78e4f9f9f3e368c1d383391b1d3e9e63b82251f4b085c7c14fa386723582438c22910e13e861ce8da29f3f11347cf83a3074e36127cfc39d089a0e8c7cec3391b313e6e6da83fd19b93e661cb8daa9f2f35c46b7844d1f093e566b28d61089a0e5c6ae45fb8bf6021a7c9c2af0403148c00582009f23) (q (ReplayFast.packedGroup 6 0x3e04291807d031a05ac0eec3a91ae1063602188a480d30184003816d198e339c2da85b70276027c64e80f30dbe04f40468ea70c56178435e85eb031a05ac0af8d711a0606c40a68c6f06ee01a20c6c16d000e331c67385b50b6e04ec04f8c9d01e6023431585df0d7617c411580610086021a0b6c16d03ba3c6c7c083a3046a16d41cf835b000e010c2be85b70b0e06347858ceb1eba023409d805f002e0dbc1cb83a106e2021c6c485610da6103c2f8855710e216fc35d8bc30cbe11d41db418d8b6a010c2db818d0276023404b809f072e0e84104808700be016c6628d6518da053437e4209808617d435686050672334c1048da283bb05b40ee8235874204aa0eec22d0b6a05b41cf80070b6e07746758d43011a04ec04f861a83bb05b41d1839f0b1215f42c3829306720e5c1d08cd31a9236ac6d1840f050a16fc1fe8a5e831b001c1cb823482db001c02b816d031a3c6c2e4816d031a3c6c16985b50b6e04ec04f808d1ede010c0ee8ccf194a357401080f300be22920eec16d031a3c6c16985b50b6e04ec04f808d1ede010c0308087000e015c78d8365008617c435d85df046e148c0ee8c9a846f17c435d85df008632dc0eec0210bf1063611b818d02d204ac1d28ccc831b05b47bf81dd031917e6079804c831b001c67b82d319da338c030818d05a305a465c418d811a001c02b80430b6e021c2fa86ad0c4632e41428123039e14f40c68858846f05b400380570bf23c6c04685c91ede0b4416985b50b6e04ec04f8097000e015c021867900c2021c2fa86ad0c0a0d9411b85231f363e2465b42378086326c11b8d6486cb0d9466e4679808635746678ca51b36017c07983fd070117e62fc82d1025517e60b68f7f0bf207762da85b70276027c04b8015011a16dc10881dc8bf30c7c2be858509f2001c67b8ced19c6133c33c812b0736158467785f90aae0b3460c4679899e0184046804304fe048a168c33905a1186e666861b19451976672852100ad186e14280f3000517a624c840a846b0ce4677416d808616d42db83a9074e023409585e90276005404f82111f0205b46c28ccd1946018401080f3114905b62db85b50bd204ec00a839d02da08d42718339067e369a0b6c5b70b6a17a409d80150422027c04b83a902560e740468043045a05b402f80870be21aec2ef8339011a35246698ca901e618aa2f4c0070b9f0e741d38cef067233aa169c00710e90b4600380570b6a16dc1cd82d3074233bc6cc813b0a4600541088d6083bb001c02b804302da017c04385f50d5a18140ee85231a8a333c1688ca483bb010c66e8cb705a235520b6c043009605b469c8cc500c20a1404381dd1ea917260b48cdd199e0d962918cc485a30a147a8423787fa3e2211ac5890afa0a340f1420987fa3e24654401d800e16d42db8ce7003a355a0b6c0070b6a16dc6768d5d003b007409d412b82d205b466c4007811a001a076c0431f5101b61728a88801719e4175800994ce3dda003c0071ea6001c00585b705ba0024114839d04fa01746698ac1157e02740b180ec8013001c005839d0b6e0b7413e82d905be010c6b08f1b0daa08446a48213031a08ac7954007801601b41048f1b0bd208dc11a800b0c36017402182091e363e0404385f30d7a197403680071ade01f41b28f84800f08dc11a800b0c36017402182091e363e0404385f30d7a1974316860b00da0abc09581290012001c04d813d03fa084c10b82150b9216dc2da806d055e2acc02e839b072e0b447c385bf00ee32dc01d8d368b9316dc2da8ab3155a158463a8daa846f08d4005861b00ba010c1048f1b1f02021c2f886bb0c5e01b46b48d571f0216d417582e116022c1429f8248846b002c30d805d0086082478d8f81010e17cc35e862d0c1608d411b839d1add08de005806d00ba0abc0958129000e026c09e81fd0426085c10a839d195231ec695803b00ed08d678d839d1ac10826104800b17c2082400582351a860e646a442358016186c11b8f7f046a0824005806d0bd108d62db82348413002c30d805d008608dc7bf80870bea1ab431185f30d7a18b4305831f0b9208241578d3b00fa133c2e742098afa161427c806d00ba16d42db8aad156604ac0948aab000e026c09e854303fa32dc1048213042e00f403b8c848b9315f411b8585063e13e47bf800b0c3601b402e80430b6a16dc2e48d3b1aae01f42678bd710d22f6c0c6853f10b3083c1098f4a8b9301b4005823710b2186c02e80431efe021c4878d39072e172417a8d44921f01b4005823710b215f42c2831f09f2186c02e80431efe021c2f986bd0cba16dc1cd8397121e08d610882350419243e6b482d1099e3df242cc57d0b0a0c7c27c85b51a9215846d584cf1a362f6230dc1650362212211bc237073a002c03685b50b1215f42db8d6f055e0a2c1758a67151108de1ce800b0b6e35246b08d6f046e08441068165046b0634109890e801708d47a9800a86c3084c7b4400b875a08d42b0833900da0d8478d8f8b0c360594005461b8b6a01f46b58d570aae0e7c64b400b80ba010c04385f30d7a1974316860b1e360eb411a8561067201b408f85b50b6e186c1d2898310b2002a30dc5b50b6e36546ad8557055e2aba1b0c3ad046a158419c806d0c360e9442485b500da0ce411a83ad0ac2186c1cf8f7f00ba010c2db836100fa) (ReplayFast.packedGroup 6 0x123c375401d8b6a16dc68e8d3119f60abc226823680170074676800b073633bc671804700c2339c116806905a21882005c127003a33b40308cf319c6339c2c4857d0b0e06c4175828b00160b8413f8a3b08fa11dc5158a2f094610220d8cce70256338c023822d19de1884034c5f50d5a188c671806919cd049e00e8cdf0122339c0b08ce3008e33b4030822d010e17d4356862300d309fc123401d800e017400e8c3f1ada34ec023822b00d2049c0d88d250c4217d417586ad0c0a07540778cc705062382093c127000e30fc69d85750b6a16242be8d71089a0774145873b1152347c13a8c9d04de3dac4c64127875234ec6b8844d05d60e74424822b008e01746b786210be617d435e86ad0c161814663809d0506049c073813d01de06120aec03300a501a600e8d3b0456011c6b6805d1a060574048806900fa021c2f886bb0c5e08d417382490aae06c211acd0302ba01740488d3b008e08ac04385f10d7618bc03e82ef1ada001c61f85b51ae211340ee873b1a3e063c1738869049214f458041dd80fa16142be855f09e235cc2aa8ac480d3340c048815d05de34ec115804705ce077402e85b50b6e11347898a891602084c0fc8aca803b01740038165045a007411c839b00d231246a28d99008e025404385f50d5a181417581d501de333c7d688e083ab06144bb805280d3172400e8239073601a417585890afa07520fec235058a2922092c5b7055e0d6a034c22d02ca01742db8d551b56011c04a80870be617d435e86ad0c1618b4311812500d20b847898361039d04960038c5d02ca01746b48f03032607f41098217190a36cc786813d024a32da167c0070b6e30f462682af0a463bfa11cc5c90b1215f417582391b3a366c2df828b1f5a0b8451d423985d617242c4857d0472075614581d4841b001c61e886d159e31520eac2e105a500762e4822d02ca017400e8d451a120b94048820d1a120b940038c491b3a0bbc2db8d5d0c9e0abc0168a91152e17ac29f839b0ac22a4a00ec2ef0b9200740ea82cf05c2345c2c4857d05260b4e28e8ce0859f08b417282d31aaa16142be839b074a15846a484f9059d0b4e04882e502ca0174106c0470b6e0834119c2131e2507562e482330bf208e404882ef0cba0b941698399008e059402e8da30aae0752169c5850afa13e46c784cf0a3a2c5a11cc65d1b6908ce32e8d108407050428e8814840316dc78f820c803b0bbc2e4822d02ca01742c2857d003a04a411c839b074a15843e084f905a60abc11986210be61af43168203032608046aa4203805a16dc0fe8203042a148c69b8d1705ca3aa4549855b1b710b4e6b48cff1ac20b94167c557163108e600e839b05a508ce11c8d888253001c2db8c5d187a30d429182af046500762e482ef0cf20b3c30d85fd045a04a400e8d4e8b9308b40b2805d0b6e172410682130ff20e741d38d990f821fd23fcc5c90b6e0834109822d02ca01741d387c10016113455f87f5812a0b8478946fd805a1b4a167c2cf0bf11b4e28780548cf30bbc69c82cf0b9d17262c4857d0b6e17246ae82af05160bac7d6865f85c2286a2f5c5b50b6e2a2454b8007189216e46cd847d08ee2a1c54585eb094d193e6ae85b71f4d17261ce85c8859f011c116816500ba197c005844d1a220b9404880870bee1a7432782ce8cbf0eb47ca800a8c3716e42db822502ae186c157865f089a34447d28c808cbf16d42db8a8912560b9410b8c648c3716d46368cff1aca0504172844d102117f600385b50b6e30f461a886d00db0abc03645c98b920ea42fcc65d1a9d17262e485f9075217f2167c27f059d17f6023822d02ca17f430d82af032619746d1805d012a021c2f986bd0c1618b40fe82131b663c3409e8caf024b026c092461b8cba35922fec5b90b6a16dc11283910bfa0abc32f861b1b46085c226892a8cbf320432ec44d0015186e2db8377042e24a22fec5b50b1215f42db8c6d1aca35842268377153a2cfc164828b147917e62e4822d05de0b4c1d481288bd710f40294129808e059402e85cf055e064c2f585f30d7a182c31681fd042636cc09e8129024a02747c845eb8c42343404880868b9f16e425485b519fe35946b082e5089a123c57e42d38b1215f414982d28b9308b40b2805d000e30ec6268c3d008e02541578193010e17cc2fb86bd0d3a182c316864f03fa084c10b8215184e30e401b85c91e1a30ac03b809b027a04922e4c165000e30d417282cf050a30ba1adc5230bf900762268acf00390b4e2dc85b70722055c1ad82af046a17241428d4919fa0b4c63545c98b6e32f466982d318c10d6e6b08cff1a7231b4662837702820a143fc42d382820ddc4034237891e2aa211ac5b50b6e288c50f835d14390826645806a831b09fc0c641c18fea0b1c402418d8502330a0b6c65d19d903ce6b88d030b7216d42548d6f091e2f2200ecdb50b7212a400e8daa80d309fc6aa401d8b6a16dc1578acf1552123c68b400781e6007403485b705b23c6c00382f1029a3c8c2e6896b0382191a003c0691e36001c2e782d281e700741d18f5280d3187c00ec007008616d42db816d19ce331c09d808d002a025c04f80691ada0e7c6b583a3072e0e8400e82111f1635c402f816b0412021a034c00702da331c67385b50b6e04ec04f8c9d01e60234753805700c201a469d8f1b1aae)))) (q (q (ReplayFast.packedGroup 6 0x6360038c5082f3001c626416d800e311a0b4c007188505960038c3c829b001c61d413f800e30d2095c007185503ce0038c26812f001c6184087800e30fa03ec00718b101b6016805280d30234315402b8032072200ec08d1ef1000e1418002801711e44a84009800e16242be85b70016047c175828d00ae00246248d6d199e3c941708a1b003a3c6c6ae81f9010e08947988222803b16242be800b051a0bac2db8009199e3c946b682e114360114116811f00ae35140158d09029a31dc045801d04023572015c0091a8a0bac2c4857d00160a346678f251ada0b842db8a1b0dce05a4022822d023e015c048801d1aba3d7c1098916803b3c740fc8f368013002c08f85890afa0a3402b85b50b6e0184015814d0dbe04ec09e814b002a00246638c6f193a01140458027003a3c6c6ab8523042e01f403383a70bda078c6b586ad0752131c32a83231ae10076005802b029a002463786df029632740138cc7008a16d42db813b002a04f40308d3b05063aac115808b1e3a085c2f740098056002c36f814b029a047c2c4857d051a015c17581b100120d7400e8f1b1f020894034806d03ca191c14080878b6e246c48c82c5124901b6005802b036216d42db813b001e0152034cf1b044a01842db8c8918c2331417080270116085c0b68939124e0b34104401d8016047c2c4857d051a015c175802b036216d42db813b012e003c36f814d00c216e42c3801d031a08b4079839107260e6c759815d02561024077817f00da039c303869d0bee021c045806918fd01b666b806985c22954743402b80c2002c2c4857d051a0bac0b281790056331c681804502be01a469d8f1b03ca3e046ab8d1f042a245a034c2e7023e331c0af804500c2015c2db82830456286c48b821303f23d7c6ab402b82f2002c0b2806105d600ac78d81e51f0201a477a81691f02047c2c4857d051a015c1758097013e01b467d8c8f05c20a0447c406d82d20114140806c80d3018465e81d505ca05b2015c00b0b1215f414682eb02f20594034802a80db16dc04882e51e26021c50d85f503f21ab464d8605027d01a608f805700d201b42dc85750b6a16242db86df0276005404f815b04ee01d40e4417980160594005806d00a900ae17785890afa0a4c030811f03fe00241af801d045a07542da85b70276025c04f817919fa33ec6478285031e00ac0e7800d0ad2189a0bcc5b50b6e04ec04f86df027a05a4116801d01220b940438f130be2084c35d8f5f0c2e05e40788c67042a326a0eaccbd1982058404882e51e26084c10a8f5f198905960308007187e30bc0d8822d008a05a417785c7186a059417282331ebd06c603086df029604f40a68007185e3ccc6138c2b045a01140b480270362322c03341b1800e084c10b8f5f187905b678d80490de233341d3836482cb001c2e38c2f186a05a41728165185603c40038c2f008a018436f813d1df105960038c3d1926309c11282170a4233d209fc09901e2039a093c017001e0c6a079c0f3001101a60348008824b026447c406d805e16e42da85b708fd01a61ae8069050201b2079c35d00db07f45134069998632f4171827f144d007602280471985002e0058f1b02da002c78d80070aea16d42c4801d187e35b46ab806903ca0bac68f822304ea0854079844d1ae20ea403e852300d903ce4858965054624c2034c01d00163c6c6ab8d6d0b1215f4146806900fa148c0798d1f0446085443740f3800e3d1c61f4069800e30fc78d8d5703be00440ca80511a3e088c1d480ef042a3c246b8401d80163c6c2c4857d003a0abc079812703ca0bac111813f00d20ea4146812502c904fe2db813f1a4d01a62c4857504ea0abc03485b71a6204fe1708215124d01a6226806881e7007415785890afa16dc175828d01e60594092813f199d05962db8cdd05c20a0450d40f38b1215f41468009075203ca09fcf250cbd03ce2db80f3111d049e00e82af00163c6c2da85b7024e0bac09f82e1151104fe00383a910d9049e0038c4918ba08341cd8561059d00760058f1b1f02059400e885b000e15d42c48c3d024e07a40f282eb0446347413a82e1027e00b47868c9b04de26d475987ca827f31b4323808b0dba3c4a093c00b1e3616242be82eb05c2331414681fb112103ce1408f9080d316d42db8a8915620a8c4ce401d80163c6c003801d187e35b46ab806900fa148c0368055005e00c401689770446191c09f87e480db01f478d8d57000e30fc0f481e50abe35cc68f82230aaa08544bd4069873a3c6c6ab83a91ae2113429080f2803b0bbc0058f1b000e16dc00e8c491a12357432782e5055e00b454b8a910bd60ea46ce853f0a862a4c54786d30abd0076177800b1e3616242be85b7024e007403682af00d201540f28223051a049468b8d37042a3e0a094c195038901b60b282ef1e363e0442d8d6919fe0244172806d005a01540f481e50abe359c2aa86f31ec901b667f85b902ae080c636401d873a0072034c5b90b6a16dc017802d12ee00cc09f83931012202c1ae8806803b002c17781271e363e0442d83a90c36173c016801d0a9e15940f48054803b16e42548f1b074e01a40b2805503b60794004806d003a113404a821511563c4a093cf1b0bfa0ea4094406d8b6a16dc6868da31ac2113403640698b7212a42db80491ab6363c6c48d07055e) (q (ReplayFast.packedGroup 6 0x2bf4297852d16912bf64708c050a662d5a470c52511c12b3e20b83c308012b2e48b8dc901ea3702562c46704692b062d3859d0b46306a55fc1051b79260e28482d28dbb1424281850d180115a636e85688a3b1b746f5851d1bdd1b7636e89828d2b02cc34a4ab38b5a0a3a169c50d11e9019e00f8066814f029c1694ab1832e0712557c45f079e08ca556c4b700352aae2cc8e950b812aa615f82dc8faf066c10540678112019c02647d18f9e1f5c0d587d0952f00e403b4a939b8203ec70744198832107c2128b76951f11c40ad4a8b88da07fa544c5790ae6103a543c3c507c519761e2865c893b12742de438182be02441c04a6782de125a52fc43f0309175e237864a80d7086c03543b78bae0eda155c2ab0b6529262c78583081d28f619d83471bb1288e5118e6506a6399a511c349069639da50fc333067e0cf47374a1d9b0e0d146bb46dd867a0ce419f8e7c846308c47a046318b5a1b7215ec2bd0c61286e10d8f4a933b37941978dde9307260c1a783511ced260e73883531ce525de2c5857f081513de2ca8ea089e713dc2bf84f292d716642e0496580ea0e5204ec1630139254613784c4927305bc08a493187863b9a495c4630bf124a623685f8924f061c708492581fe370a48dc0f91b7924666e180f51b7d245e083810301f6382a487c3e90b79242e2e285c78b8e1b2a149c25f05251b0623085bc8ba3169c2e88ee68c530f0c77384910cde1a02001c0fb000515d62c5858f0349151e27386c088ab05841718ef885a7115409d423f833a077a0e8c46306d2182a0c9c4cf00c2148c0c9857503a21484314823f05a6151a47cc2a11115238629485271695208e5a8853317fd1c3e47088f90e1e02c441148f9815a02cc3c748e18e961fac05789ce915716dc2de48a58b3616ca447c3d1063121d62d6886c90e311ac254486d87aa08341cf840e90d316642d9485b8b5a101242cc0750449212621f865e902307ec1bcc10d05e10bb60c182ec86ef38841418e4286e70ddc6fb83731be50dde1bb83791c550036168800c90173a4c2e1480985760d841f1435d86ba3a2a402c47107211fe623384390c951fd676983e487e30fc433647cb803e0132384c47708a11bfe0be82ec8de70aac1f2447f88fe1b1a378c19b03c11bae469830b11811b761e681a388120e9420541a18342068c2c846c381ee1a0c24946c1832a079c0f0409d813a0e0235fc0cb03f51af62d085c28d77005c3548e8f01b5014601880508d6b1b04357462d87aa18b2356c4b1096629c2033cc5f00cd0e0602283808d5700fc00d46a9896a16ac2c846a58aae0922351c2d504be07e2350c47100ea056a34fc5071109176e16085da8d3b060c17842818502388a34dc3c308260f9234ac3c30d291a66249869787da1b2a34ac4131ee60f9433386c68d23031c0fe468d819e07f2344c4670b791a1e23382008cff0f5411940e3813e04ca06ec0e3001e037233cc5b508ca16f233ac3cf04010c7601e8318862b0c54009831c8ce700e418bc38305f20c5a335c4770925197e23083cf0469197612a83e28cb70f3c0ff46598b6a16f232ac25903f9194e29d85c08ca316b4207464f84ae191a101c3cd0405192e1e682348c8f16b4146464588e608ca321c6670c951906232862c8c7b16b421d84088c5b04c4119462b878a3b8c33d4627837217ba312c42907ca0f8c055830702b60e540b783ad092d188e1e7820c8c431c2429386fe8c3b035411c461b819208d2306c5cb0c1918662ed849288a70f1422942b985720b7230bc4630459185601c80788c2711ac0ad460f805a01e2305c48907aa0832303c3d508be120c1064605813e052c09945ff8386071412d81fc8bfb15ec2de45f98b2a16f22fbc46d1ded17d623785bc86030c0417f85908be7054c2de45f188d20e322f7c2571d8517b623585bc8937126c0c545eb81b6038c0508ec2889b0bec18d40b780ce02dc22685ec8ba7174c13c42b184a20ac22ecceb904f5174e31282cf055109de13c85d904ed17461b282ba8b9f180413b45c985ee0c6a17ec10300990bee17e82fb0b210e261c485bc8b8f0fb424845b98456022c014821b0b710a46018805285130a242c182908057004c01545b980b63cf22bac04710d1048e02381228ae300bc02940ed845603b2206c0cb081915a627d8ec08a73016c60a452184623d1228ec34f1d790136021804c839f011c0e7406b80b601aa033c05b00cd0d8e030836283a3011c0e841d3808e074a074c04501d103ae02280ea81cf0114073447f8d6a1aa222ec6b50d29116e35a867288b31afc30744578d5a1902226c6ad0bfd0fd635d869a87e71aec32d43f18ca618f21f7c6530c290fb6344868686cb1a2433a43618d1219aa1afc6890c250d6e351869686471a8c32c42ef8d461a32157c6c3055d0b963618690850b194414242d38ca21a82168c67f0c890b3e34e8642859b1a7430c42bd8d7a187215dc6ab0ae10abe3528570850b1a6429c400d8ba6003213dc5d1001909e6023869e84ef02740228f2684eb00b40284247807e3aa211cc59504f108de2db82bc846b164c1f742338b6a1162116c5b508b508362da84568413164c1fa42038b260fc2100c59307d907fe2c983f283fb165413b41fb8b2a09ea0fcc5b7057507762da845c83ab165475b41b180663aca003c00718a9) (ReplayFast.packedGroup 6 0x28e414b877a99df33bc1c94f0985320a943b14789854a1e222e3c5c70b813c161d7843109213c0e767852b0a4a260277fc5ab1ed93be616a86fe9de711f44b54a2f9aaa0a641518a2e9dc713d41d384f09da711e420e8aaa9d9f3074298897c9d9b11e4779497b8a1a142c602496d92f614c4296896c92f7301429a897a8297052c09a4ec1854a1dda5cbc477172d33162c98cc49d7b16ac25b85909aab35545854eb988fa11dc5d24a6594ca2c0a662c46f11551d3666289ac857f0a9c3a6420b84160afa47cc8f9136d3ade15287609d570a6444e475785460a6415287569d0f0a8c7434ea9875e1242753c47d173d0c7623083cf06393a562cc859b16a93a2e14a89229d0f0a943b94e738b52164218ec2010cbe0be418e4985853e261252fc4a914be1292733c7bd08762eba721cecf10d138ae1e18b9a9c470a7c3a54e21853229da3f2c7e50a6a210270ac17f198626c2511ca2313fd3846213830d07c5363e2938d8e9c1f16dc75049c98a662722705c52712e137de4db82a70ea937ce2a185a10b81379629589669b870b54149c1db052524ce29389329b83024c22a4dbf854614d449a497f981214d44bf49118a6a24426dec53313fd36d62148a689b670a8c45b4dab815e1d526d3c5730aee13ba6b5c4691ad533062088cc09b4711e42e04d9d8d6e0d6c2684d9b8966150c6354949929214ac29a8b7a9293251c1ffc52712910d961f6836506c2168c1e1847907fd366612f8d958b560a3a6c7c52b0fc5358629a8d60995332a41384d898b5a10226c2c29914e1360e1df84a89aeb149c6b9c52b12e135c614c891e926714ac4994d6f9ab635b6488853513fd35ae1df84a49ab7149c6ad4d69853a26b26b3c53b0ac135960c184a69ac70a8c4094d61853224826aec41708522e7a6adc52b1219250649f89409693097c16a8236852716ac1494941969214d42998940969325b429b8b489aaf24fc4be853716b124fe29485270a5624fa67ec03700f1337e15189b8998f331c4ea8cfd15d5331e66f8cc69aab0a545364d4f89fa22926a6c2a311d9352603182249a8b347c6034d259a4a2c3a6a1c5290a4e2d3268bc5271a2d334e2ce8afa960b2c146694d3f852a291a69dc2a3117134e6307822698df0e5c6374d3785aa0baa698c9c10a5227fa695c2a315b5349e1518ad89a4b14cc56d4d1f8a662d6268ecbed08262eba68dc2a3180d345e2948ad89a23142c4ff4d0d8b6e097c3544caf995e284a684c5271361341e4ff8d038a66270a67fc579115533f614a8a5294cb0a545324cfb8b3216846004cf78a0a23ba67ac5a909f133ce2368593115533be1cb839499db2f846264c7f98fe2c82388c1750e2133ae2498ecd0b65337666e8b20972f11e45cb4ce7853229ca5d0c43108422e82669cbd91361305600b801301bd2c6658c8c1519a62e32672c2a3117d338e09d815899c30a8c152876e99bf0a8c14c8a2897c30a8c5f04a2d853228b23e6cb2905421f3266ec2a10f8d33661eb801a99af0a8c58a4cd38a4e2dfa667c52717a530561518c14999b0a744d745c38b4a0b1c2e14cc7934a0a744c44c43988626b2651cca31355263614e898c8acf159c2d9462588e21ac435c825507da1892662c2a70e95330e153874e998316a42024cbd8a1a16ca65cc4fb10d132de2a085011e0132be1638994995315bc1f24ca5852a2a0a651c29d131d32761518b10993705d40a44b8b8b4215042e04b83971615045c14c978ab2154c70a4c8f8a7e150c5c24717816602c438b4a098a7e150c50443ff87c60ffc19684908ad30f642c8451d8ad21472229c3c5191e114a649ce931ee5323e33b83e299170f643284c898a863c02642c03f063532065fb847717bd31fe151890098f7149c5724b078a4e2c1a63bc30d1af531d61dd8c6f8746158247fc8ff0a5a23c2636c42907cd2e2629e8b8898d70c842684c6788f2124a632c2c51575318643485b30b3a279a62ec30d1d9531661b086b910d131561d685608cb3118c32c4c518af21962615c52718553136589829514e92c161518b0498930a8c5784c3d987a2c52623c2a315e9310e14e8990987f0a8c6054c3d8546303a61dc85701662e4261cc5410d7930d65fb82a3161130c61518b06985f0a645344c2b8a4a302a5e4c5271791309e152871c982b2b942938ae697c30a645184bdb813e03825ecc29d13292f5e4d98997053a285231ac6350a4e1c3a5e4c52516212d5e292852710852d465b8852716e52d2e4fa852713ed2c664e7852713a11d063a98741053a1cfa582c2991469288e1518b0e943f30742968c06891f123c6cf499b9406149c50849659362149c4d648f9853a266a247cd0f091e36b23fac7f510e327fc2928a008feb14b42938a0e832708a40c946a58b3a1fd2318c0950d490bf621d863081db0244796401d84560072035c08d01d9008601082fc805300a4035462d943e288a310c2a711f114e62388964831f11943164061811214e202fc05d00c233b41cf8ceb00be339478d8ce3074633dc2c2857d031d18260168054839300dc0e4418f899e13e431040e7830221c2040c283031d01fe14180fb0132008404080e7010a01fc0e981cb0099020601086091d723c642f281d301020bf257ec58f051d073e12c8236831f063c0e74acf807603823fac3c3159e105c3fa48e191c2))) (q (q (ReplayFast.packedGroup 6 0x2aca354c2570d5137ee2158f788cff120c33f4bb98862220a2e6c5cd01e515a62d485688dab1b5410a821b1c051b566fd82171c8904be0978bb88b9b1b542e6821702c92a4e549810301ea3722446c2f900351cc6398888c9f3f0c941824f9d874e103a398c2a50e613e6e0ff8f998b1e07f2526c43114993d3e5608f4e9f2f078455948798e3e21e204ec3fd01392b4656882c31509396e1b5838c9cab37b472d806b1ca93e56153873086630cc46f14f9387320e9c2b14e2b88ca38aa054c3d9015138ae1ee812f1eb21194119812f003519063208e2b16dd0306060812d01513e461ce855e91db235c21388ec952b16ac7bb8590944b289454a4f8f85ee006a7c6c2f71f093c2e2188f0a9f1722bc43e4f898b5a15a27c3c0bf00353e1612d825d00353dde1308f7692d325a4213894c9f0716b40d14e6184a220222dfce831cc216fc7404f7784c6006a79ac2a310fd2a5654a82c914713c961d78496973711e45cd4d4d9e6a3c942198b7699cb35344414907911a33944834f31879611f47734f2b88de3a3c00d80c104691e9e4e682a30f4d37de03a8804936f031c0fd47cd8b1e0a2a3bec77d1bee1f323bec77d16520a944db4df7854637da45ec9cd0f4e0a8c14a87ab9e62294a3d3c79b15d6109c585479b88563caa3ccc7990f4e11f43cd472f8f5611d43d24621917a18843974f5d8c421c6a799c8bd11460a6c3974a25858e0b1451240a18142028c2c8439388e20e4a793c46504191c7e152871e9a9b353445a4c39858a30e25dcc3dd04652bb62cd8bb88f3f1e7c793888a91233d74576479f91223cca3c8c79f0f213db67bb842d1ed93e061d08eb49eff10dc3a24735885610dc39a4f7d88561e2e21b878a9ef7149c215842116cd3de62108ae08f3f10b420a879e8f232d9c21187909eef2dac21187949edb10543d14cd3852e1cba4c2c8690b660a8c66947578b3216745e147418eae1d0415389849e9f16845db4c7f98fe28423e6c7cd14313c660d588729d6f146c2774e2385ee0caa6b8c1f3052207ba6b0c4ff182d356e14c890898d716dc2fc4a178546285a5a4ca3b1d85288e23588aa930314f4635493f930206ac50a480b8a9a1582351c535122919061e283cb16d5073e3d68425173d04c6405896f198a202c3518c0718122dec0988bcf039e27fc15282a31ab61ee2098c64104be1a8c4058c0702623d3c5a48a228c83202c3518c0718122dec5388641179e073c49f4d5b9e6e2c3a320c6a3101629c460386410b1e3d3c49fc29913fd1a8e351857b127d1a8e66286a29887107478c491192223adc4c849118532388a351cc430d46202c4888d610a5635c46ad4d73853227aa6b0ccff101624443488f6d1ae6358414f81cf0f1d35ce14f87be988724444058c431ae6244440589330a560a9c39b82a31dd6356a78cc4350f3935ce488880b17c23c64405891117c2202c4888f4f1ae60a747b64f6f883a2d8a7b6ca4f14c2073c53b4d7395ca2c540e78afe9887097c12c8be197c2310a6b0ca61053e1ea2488cd731017202c12f8f5b0a4e3584405852704b2244277cc16f04312ab62d4859112c312d4556480b901625847ad85271eda0a9414c87af1df229aa7b6c80b12c2149c61a480b9eb6258429389f710161a8c3488a6b053e1eba405c9610a4e27dc7ad8b09054e202a7b5c42113b53da618881fe9ecb00fc18c8dbf803207122b7c56f08a125864b08f5b0a4e36fc29a82a51e6e1ce27afcedb13a13c7614f875092c32584293891099ff119467f86408ecf1d9c78e49619e323d6c4bf896107fd28ee0da81bd003525867a781cf12c122ce459829d113125fe293897e91f323e414c82a314753d7615189d69eb725f44b84f1f94322ca414a8a849a7f34fc56f4d5587ae1aa2351c6a30fae3c7a618cc3113e9273e15189ce92e325c42958c06945b35544fc498d945a0a8c4c64a2d945a26a2745c9371d162452652cca5142934fe69f89c694cb29944f84de5837a08e2547c52714d5258629a852712c125f629a852712f924d629a893312690ffe29a83fe92df37945f440fd8b460f2c23e80fd0b8901c60388a8e927f383c49f46998d3217124b6c96d0a4a14ac293896e973311dc23c8b98801711dc005479988ee11e43cc464188ca04c43208f59874208b27a8ce0f12813d3e0988f5090171a443d7467b9016198a333c3d70b21073e23b83c504b210a4333867b0d8e1c24776811f0582073a333c6671e9d3d5676f8b589e9f3d3c1f24f519d8e07527a7c0ab03f93b7e18483af084e3b7c5434f4b88f22e2a0acc03902b108de16d82369e8b16741558eca9e830c247654f3f8d6e0d6c2694f3d852a2be279bc17d05e11c261e287089e6b10b47924f3390ee0a7443c4f31884e29b244ac29911293cb614c889a9e5710c457149cd939a27e421389d4939b10c421589cc949b10ac5264f2791460a5445e489185460a64448471f85461c7a792c7b3084e1e523a0c7670e8122be15188ae9e433c9421384311e411066792842708621e5420c8b6a9e4b3c9c2158f249e4f2d842108b769e4b10545d24f2188362daa78fc2d505113c763a98999053626d278cc0d503f927664ec89f308ea279a4ecc47908ee276234fc69f11113c4e29f8aaa9e1710dc210879a84cf0994133801a8ecf3c2c16f8757052a0a843b34f0b8eae) (ReplayFast.packedGroup 6 0x1d4a41ac5950a12280a3f4c595140614246d740e9813205ac07447d5815e1fa23e8c8350fa221f4059872502fa1f5243ec8e3054622c23fdc2990546292c51580b302fa1fea3aec2990eb91f4641a8595016221fa1f0c5950e9614cc3a1410587c20412397c59311ae164c44a85930b2a21f21f0c4110ae615e40d141058e5e1f4408283e10b2a20d47f3817d19ca10a44714fe787c220d4397879908523fa24c0c09901d51cbe3e8810503060f8420885950e5e3fb43cf472f8fa204140bf818307c216547f48f350e5d1f4608280ab0fa120d62c988ce8fa3104408c4145828a1f422d8c5950062071c0cb81c30c120892082c1050b6220ba3c5c52d0f7916c61f085930b2a10ac39143e18b620f843c580b1085620be3de85270f8d1e2e21589808b6304141f085b10b2610c43ca45b187c2164c2d881050f1916c61f085b10b261e2c5b545b187c210442c981050f1e164c41a852d0f250f861f0882f0b6215ec2c985951fee3f9c34e89cd1e423ff428884e70e762acc3d5826f1a320a0c65f4ffd9fce013c7eb8d7f07320d046d24ffb9afe3fe601f8fd69fef0f8417884110ae6164c2bc8ff18306102c79043e19fce013c1f08fd71fe23f9c02783e11fae104405585730b2615e408c840b1e4205fc7f44ff1882215cc2bc840b1fe13fce296885687c316c41f08d7f065e0d046c883991b490f867f3873b03d23fcc2b9857b0b26165469083e1051e331a7f9cff704de3fca7fbc57b0b2616545598ff707c2331a7fbc5930b2a34f41378cc7085626641418cc89feb139c0f64ff38b2a3fc44f24feb870e0c52652c595194931362ca8c4d14053fa62ca8fea905b165441689dc905f3fa434e8fe9082220bc41ac5bb090e0ef4252482f9fd210442dd85951fe2279441788349fe3164c6fd8595054610ac4e54fef875215827f6c579090e36227f5c9e5106b164c5b580b310693fa620885730b2615e40d18f20907f20fc0598b769fcf1044055811a9fcb16542c989cd12d206ac788cb7f084e2fb25b2c42b1e2116c65b285b0880b0e9c2024f1188622dc25b2cb6509f63c427f1c0330b913c4620885730af23c442044fd78b261722788c39b0ac92d967888b7916ca10442dd8595084e3f8c5018bed01663f5c4224fe396f216ec2ca8509142a2fe405988571faf05fc24384a696f3164c5bc4f118b2610ac285850d16f92d965b2842b0b2610dc285878e96cb164c5b08b6516f32dfc2848b9096cb02c44c04b618f7a14243e449818b2a10b43a948298b2616544ea8795015a20a2427c82901621fc241dc593107614042838b789077164c5be84fd170920c60598a0a8b63164c2ca85b113ca2dac05880b30f4620d420885bb0b263c84417c17f094e0e6c256482d816620ba3d0c79d0a0e1e82407c0b10f911ed62c985951062277c0598b648f33164c2ca882d13b602cc5b0472f8b26165457089a70166203a2fac7990e5e1ed215ec0951e21099e2c985f4845313e411f82870b2106be133801a8323140c4c04023811a08a40c88023042a090415e81ae90733f5c7ec481f907610c441d881f09f63b44286884a903f213c16088690d6a1ae423b8fe307da20e423182f1103e05bc7924fe388e611e423b883110ea20e27f0c3cd1fbf16b420546c18b2616d4360496b88ee25aa016c02d00f518f61e6863c9fbb1fe423384391dab00f410047cd9d920f0c76a45fb88de07fa2f8c3bf0be105862c087cc8127058404985fa9e33076c0f748ef91de3f6a47dc8f51e32222a477c8fb11e6140447748fb89fa141c47d4fdb91ea14244824fd980460132084c0f9020e04246e44ef788ce3bda7ebcf750481025e36f80969fa7003c7e94fd584a60aca48dc10102de245c48d4f11845e3c443184fd3802e0c620cdc19b03bd3f4612b803b03f93f3e27e84d49f9b01b40f64a279f9a289c15189869f9b0a7414c89a29f97033c0fd4fc9854a24227e3cf971eee2aca7e2cf85003602ec0fe4f97896a0c9c27a4c598786105c62c83e49c07095c7018f969f87035477245c18b36150c2e0447f88fe1712354c5950d513f060ed82889a9f1adc6a74fbf8a763c02364c35b0d9124ae2da892a9a8b350c6a24a7b94f62c6c14a8a0a9f7b0e6c1cc84049f77169c4044fb984aa195a7dbc25f051d186e237861a8c3313ec30c85b28db7048436d46198d720fb430c4fb5886208647784fb381660f9a7d8c58d0afe0a3a7d7c3c30de71bcc2d94fad80f2089a7d5cee5038d18c61178630803b0a0c00e439380ea0e4a014c08b005119fe22f867e825f1194097467588c219d235dc0190d7520ce02288329f5306e40fa4fa783723b0a7d2c3cb024211427d1ca431f4314cc5384763946a0a9c3b14f89887e2b127bcc1b903a918461e280af07ca18447774d65887e35927aec17509251ad635a88688e471c8c152887c9dc311dc77043318c5a37741988dee9e9f0e9420442679eee3e22096cd890b1e191a054c267003602e409680a89dc716ac0ed8ee299470b841738e3a8ecf28bc651460b88ca182a3a0c7410ecd3ae62c6857f051939162cc8f4e949b16ac27a40c184ce03023d5ca4d0f55030674780c100352f3601e80de97373ae45cd8bcc9c5738ac00d4ad195a22ca2576c3d7060921e612f8ab28ccf16b4333471f95822bb2310c62110f21c7c7ae4e03832a)) (q (ReplayFast.packedGroup 6 0x142c17880ab0b76165407381150b6218241f08d3302b6089c64181451a25039e178859501d215946898da51b5e0b9c21e80e7136503a607a82f10b2a03a468440f58ae615ec14781e9022903a614e85950a9502d61738d0a80ff315c43f8da480b3010c03f80b50086041417880e900b20a8c07a852d0ef2159427d84730b2a158429d8aab0ef903d62c985bb09521dc4224848e80b302d402182f100b102d6021859501ea1d4c2c98795016a0bc43a0865d04fa0404081808d009a177c300898105ce32ea081c2e71865040605585bb0d3e01b40ad40f5808601fe07a81011975010e2c9859500860af42ea807f072a11ec50189d50ea6040c05787f10756312c0ae830d1af10eae2ca83ab076627e21d5c59503020eac3a0447b8086175403f847b020a1a7c1ca85730b2615e431a81810892367c2ab87988d3f20a405880b30e2918d61ca86350cbb164c3bd80b115d518d6150878a80ff175415e80430b2618d403f8b910166215c0be8b250756329203fc043057a11ec2ea863504de1974089843d0756144428d84c700fe1a7c0be83b3145d1a7e2c983b3107d01fe6258d2919a2079c03f8d468cbb041423d8d9f0aae1d1c6d8406198be018231ac595140618c62968a148bcf0e9c54445d58ac21d1c23dc043175e149c5de42bd8086159415e8bc10a5a2eba1cac5930b2a28544078b90857b15940218105057a09bc1ca847b1b5e044c525447b8aca0af41ca826f0ae615e45bc847b0226367c2058d2d0ab600c46058fd718ed11ee137856508f60d44694834b06a20cfc6bc8ff91b0d11ee5bc8c4b186e156c605830d066e31047fc8c44872b09bc1ca8b6101622de21cacda51a660a4446b42bd8b26165450187e913a9039e1d989aa80870af402180e70b2a2592073c2bd0b2a0a741ca855101ce0eac296899081cf0e5414e82bd01ce15cc2bd85950baa3cd423d898a8bab04142ca85d50bce14346d78da5087a0ecc4c745e78ae615ec23dc47b051d17562a885950d3e36bc6d283b3087a220a23dc10503b620d423d4395857a039c0828595072a159450088890a1611ee6d781131496069c0fa4395857a16541ca89dd0a4e27821cac29d057a15cc2bd859508f60e544cb454b8a4e265223dc5610a7613ec3ae80e687c315cc2bd85950f3e145c28d828f09c6158215ec3e10546010c15e84fb0aca0dbe2858b10857b0a8c14c80e70086164c15e8ae10a9628a215ec47b07c20a8c1378043020a0dbc2ea887d15ee15942b0850f0a762bcc57d84b105790dbe15182990b2a1e7c51b830d0aca143c1b78a328bc73a7c26245d58546152c07345b98672348a23dc2a30532039c0218af10a9628c21f0c2a30532039c021852d15e228c4286854a875715cc2bd83958fa20a3a073c043020a165407480e7054a0a9c68442bd8b3615cc2bd88691e021adc160835b0516073426940e781ce01662ca805901d1039e07380e90b2a18842c9826f05461dbc18682bd0ef21594287877506df12c426282ef1a9d0af629680e98b2a03a43b982a30e9503a62ca82a5054e26b2073c5930b2a13ec285850d0aca2df43dd80b11401010e082859501d2039c488850b0b2a2444021829f05320166293874e80870bac16082df0b260af409e81810892010c6d7805900da0a440f48c7d1a5a16e46a542bd8b26165415e82a50faa262215ec5930b2a1cfc3ad80b30e19010e2c984491b3e313c02181030ed21b343af8f01057a1ad2073c0e908f60b7c08285730b2615e4073836f030211246cf8daf012a0e5462780210bce17543188798872b15cc2bd805903d20a3a1b7c10501d20bac23d80e705aa0b040b785bb0af2061c24384a507c203d408182a5185a06c40368053072a003c00981330466178c780853b0ac20dbc1d583290a22336a2f1c5930b2a27cc4eb87f30c2226821f0c5950b261c3c2f187450eaa0f84186886903a21ac432e87488bc716542c9863481cf15cc2bc81a30b261654224849901ce142c38740e988f60bac16f818302fa03a42a584fb0aca14144168835107602cc40f454b8ae615ec14781050e8e1d742b087d1106d03a623d85730af203a408981a281d30bac23d87fb0f4214ec2b0810505be20dc28880ef098e0b0411780e91896023401085e70baa154c12440e9845e041404a85570c6218cc31785e31d620fd4010854b185a03a435a48379b5e3694089809518ae00847ba86308ff713ec416883505321fea416c5770ae60ca47f38a888ff714142858a6e8fa3146c3dac1db0a211e966068527183d1e8623d875d820a15cc2bc875d0f3336c4202c3a908091d76089874718b615846db8da90a220ca419c8d928e8f15cc2bc83a91f39141e27c851088f70bac160810509fa367c23d84fb0a0e158429d8f010e8e05f42c9859513ce2db405988368e8f16544f382a50f49141e27e85730af6146c28885071d2e04142ca8cd501ea1d743a345078b2616540c1817d0f32141c3fd83b313c5141e2b9857b1d2d11ee27e81050aca11ec6d744fd8b2611140c1844088f715cc2bd859308f60a943e887a102fa1fec74b87b5107613f4416447b8b2a277428389e2857b11ec15e4fe7875213ba525cda51a66235e62b889586720d147fd8d9090ff0ce46c848358b2a142c28289fc8fd328543f488351b4a0c341d98d7f13f206c421e8c570206) (ReplayFast.packedGroup 6 0x112c4d88a13053a265430d8d110d69186e16082c50c8e097c4cf444b8c36112c02b89f70756284a2e3c55f0aca14ec1d685c687573ba424986811d260eaa30dc44b142213ec02b89f7142610c4303caab0a763154721444b93fe14b4507437b887e186a02bc7f51a0e28444f18a291ad610445168e15145a26c44f1837b138635ac02b89e1087a330a1bdc7ed142629b451689b113c6291c4cf82c506f6274422589ed024203f44f08439079a114e75284a488972abc071884919850dee2258a470fda278c184837b13da3d041f389e1015e181c3a7839f087a101a225ca1306c21ae451b886886f70c2451689b11426267c16287ed06e2112c1538121026e1d3c07e845313c20dec21e89f30c2a38da536c4691a0d28b651b8a1313c628b46de8d6b138528b620889e310d21ac422c8255145a1fb46de89c300ae28a44f0816f030610e43a789d1015e3b5c0a389ed023e19fa516c9e3030228b2525c4671ac9291e2db8a471dee2742523cc6f1426278c51b88690d62095452389c308d20efc1c68e9d060e083454389ec948f0c247648a8713c2181c4f64a3789f628be1de856480af284c23483bf00ae2744637838d060e3b241b086b91972159202bc0570b263a6a02bc7ed0b6e16d402b899f024227b2516cd07145311a46c149e393c60efc68349f393da1fb44cf8137024237e24f1c9e30ac1279e27d856493c7278c24389e093c7159427d853b142211cc4f18aab1425278e2108a1089a312c427f84d08e931d2473849ab862a0c6c01c8eb4934731fc69d88868a872f5c2a18a3705462a0a2a1c29505322c9229fc53f182e150c60e453f8a7e150460948f991f23c7a29ecc1b184614f461040e981d2204a4d0c4211ef92646236820092470fac491467784a209c20cec19d051d113e0f181ec86fb04847ea437587960dd41be844f0cee3b22096c2c108e604b24c7c2d504be191a4c0c2530d4d259670185ee92873b942f780cb025124de1628f72924b0c341858b2e8de70f0c2ce86f28adf3bb4159c6c50c9203dc2b782b291af0dcc71446eb91ae1bac4634923807a305418d491b8022005406d46eb86121baa48cc0d1017e258248bc03d0899235e18686ea915f028c66c44ab890e12ac1cc840690ff10841908d9d1de121f629985291811215e04f8134907f00d403c483b8b52076c147858f0b1215ec2c6840b064e2a54027880f03d91d9e3b38a2c8d872894542445188ee1b0c228483597362ff236ec6dd106a142c2828bfe906b1b7441a8c0a906f15cc2be85bc906b1b746b04833822215c2416c015001e0712414c1bb044d209e1898a8a903f3f442f7481784ae032c11c480f807600c408d47ef803602ec7d547d184ae2aca06cc01700260362058c7d1015e02c43f747d1904e02b44e942158fa237f410a8e048ff7215c0568a148fe711d45e147f197962e645f147e98b02163c14647d58642135a3a4c78b068a378a084c1090e91192e21d864a8297027c0a547d3952603fc0858abe8fa3086c10b8e468f4307341444799883a10a4570419d833a0782276c4e909da16420d0c1a104211e5e0468fd884f33afc13c478d8426090a355c2fb0d5517a62f4840e8f171e2c6ee83391cd11e2e19683331bd11df66a6842b086e10c43c6477b9d863b943b8c03b01b519ce3398771054a0a8456f477193460a9c4e3476f8e6e1db629b87808ebf14d43af4769987a28123afc53312851cce29987328ebb3194589475594ee2c541618abc858f0b1c51882c915190b1e16382c514411d263a48dcf01f6387a3a4c10b12491cfe5128ad08e2f12c47e7470d95d6206405989b48d9b0f843cb469f9eee191a339c7870e860a8c3b6465d813220ca329cdb3110918d66db8d91099e3542300c03501c10c5e01c8593062d17562c98fea8a9700f407044cd87ee123422044cb8a96132c2668d928a97354c2648d40891f0384614448580723f5a23dc2f906350f8638b8dab0fe50eae329855e814b02940994395922e246c48c436f82ea3bba170c0b302910af61e1841707c907961e280af07c9072616e82ea82bb160c2c684ee828b076c0f9410383b6143c0f74101837226da07ac01707b604cc30b40e98a5a205a073c17d01921a8205ac369090a083202cc1b90445010e07380b50546016402180ab0b76164c17880f5115e02cc074815b0fa503d602180ab01ce02d4151805904de0a64178810101ea040c2b28d331a52156c1b741019462149c51a40b581ce09bc02c8043015616ec2c98595016a0bc457c8b1315d604040598b0b1032056c074830d028a00dc0ae8d790ce60c6c00c81c91bee0c520aec2f107662c942b281eb022905162c98aeb16260c3469083150d4214d449b40e98c12045205ac0b501ce09bc02c804301d202ac081c5730af60a3c08a81e50b6103a61738cf8816b039c14a82df00b2010c05585930b2a29746638c4d020202cc5368801016a0ebc52386a10a6a248a073c05900860414055859501ce03a44f241018b7610f425640e98b2a0bc44da82e1016a03a421e89f9076628542b283e101ea0b9c16d8d0081d30b9c68740e780860414073859505e2269c17089dd0b2616ec28582e71a1e110425484730d6a279a073c04305e20164055859501ce26b414e80b5110a264407a81190aca10f450083b313e9039e0218059020a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c0fe81bf036e163c4e88fc48f6b11bc32f823507a6338a0acc46f0cbe08d410483d307a204ec0ac46239bde03ec71844bf88ea33aa0acc159063112f618e862289771ed40fa40a788de0dec064843f02fe129c05381548473246c11c42538b3a0f0c12984bd097612fc40444bd8b3a0f0c2d986b104aa260425e8ec88c87031c35041e5824207943218fd4964b260425e8a86962b06e40fd81f5161722a41784b038546015a57ec43b0cbd2646188899081a303447c34afb91ea0a94442449f893e16f20c8c4b303212be6152805695ef119c2fc4377861a0dda575c4690bf12b8675782f08c3b035430e858f04692b760c1811c958b163c562465b88c2196a2a4c6b50a912b46241886c957f01d41134aaf81aa3e642fd4a4789623cfa0acc03d02b108a634681fb04ba28ec15b868d0b1e27444a041ff84521a342c780cf03f62abc52381fe955f08a4236894091fb23d427f88fc948f00fc2ff478b88f233aa114c68d04ba163c52380cf03f63b640df801b13a208a43c5846f03f633f450782248453164c346858f0b12160c2c680cf03f60adc1148aaf04ba291c0df855f0b1e006c4e888e0955f033c0fd82b70b261a342c785890b061634114825d148e06fc00d89d1073a1594470423f8b1a160c2c4858f047e13d2114c51b0a2e0bac2a68228952f146c27a4a938842254a542c1e70a0d291e12d868c942f11bc10449e9822612a24edc50b0a1a284a4bdc299140114264bd8c070a1230724ecc9d913b627a24bbc11305e10b4e7ed850b05a623ca471cbd308ee2fb246bcbf908562dd2002c005001100c60188f2e87e33ecc05983f09163048407e489d8b5a102c4bb85870b1e0272333caf9165211f458141af9d1e07fa04ec667035d017602e809c912f149460346a9912e22c414e88e287bb16d42c883db87ba0f6c00d437f913a23d414e88b686070c0c354437386e6235c6fa837f1c5d26ce20b842911b91de650b8779054a26ca50bc2a3148d27ee5f58bad08f23032406c2a514010b0e5938a1718450ade0dc81fa814b0adc05241c183820b0c40649db93f611f44ed47519d4e2fba389cc6f0c45085e1ea840882870a643a240b781621c4c05987508137155473f4027804e022c10b809b028602da29fc1fb03723d1a29ec53f0a792a0e1c88a97071929f6287855e93af10547658fb906a9174620d83cb08ea1742428c53b13c51c5638a86b0909f00a478b8eba90570f34325843b138627b417b82009037158428846cd96ae21422b7c4770add0f861f086cd105602b44eb4803802e004c070464d82420f143268fd48adf04842b747f7807e17220e0c2c303811f2e0d981bb00350b0e161881b05921fda044c0890f951e561cd87948ff70f343434795879a3a9238ac2551dad02be38a884f015e02b44ea47158f2a1c5405987528f931fec3e442c3858a0b0c40146bd9d261af24e2c52d1389232e463852d119529de69389c090f722b4151887a8d2f3d7434b8df294db27d43f58175135929961df8564945b0a8c56e4a278a5a1494516483d94e6149c53e47c5907a1eec29387c4907b14b429287b884433ce411047af8f0214b43c24177944e34fa0b8c177161220f40b887ae87e30fc41384a47854e1d423aacb11187e2802150c2a10e9b3a1c3a642c7858e1d52516cb0f1a36015a514ca0119ce302a50dc2c519e10a8658987bd0542280a507c5830af6283a509cce7140128462c18a0f8b12163c0d04a07826608b24ffc2c91ee527de6678bde93e72e6c5f249ed817a033400d4365882a0d924f1c5a31b4503d61b580f48e2f166c38b49e188d220da4e8c46d1ed1173679185cc816b117c05a49c388763f824d8c5a91f2d188e2308622933f054441f4995879a3f724c6c4631cb51c7e2cc871e910f26847b6484984c23af23f6c50b19ed1e2e17b82ff03fd1d3e1cf839907211d264c68a6482f7057c07c817a8e2311a4256461b8116286a2b3c58115f90eae1d5844b8f160cf419a832f1bb50eae1d5844b06920d046f0444b9cc60d3c6ec43ab8e9239920bbc3ab02e605dc40a43ab8e221dda10cc0cf0c95015e5088d111422015c4fb83ab13c21074509847904310eae509805713ee0eac4d88a110ace112c10c847713da0a744ca861b10e9159e508844b075626c402b89f7085210d44e8874f0c7a2f6210cca110ace015c4fb821910d1159e02b89f7110e27444ff8849075626c40ba87ed142235b4681830d0a1605bc3508075015631b4113866906c2069c17786b90ace1312443c05713ee0eac4d881770e9e05d43f68edb13c2015c4fb8a1308f227fc42483ab1362284428582e30d6921261d589b100ae27dc0ba87ed02ee1d3c508841d08523d7c4f0470988f2242a1d5c7f5075627fa30dc4631a0d186609087088757186c02b89f7142218644f08a1308f20eaa30cc8871dd23b445088a1300ae27dc2878a070a663ed44e1847703a227b22e3c01104210eae509805713ee16641d585c705821862332cef90b650eae02b89f714261ad427d83aa8c37015c4fb84311421112e2398a130b32015c4fb861b0836015c4fb8a13089619942e286cb07da124c22582e7136119964d88a1305820b8c1628caf133e212434286651422268c1498ef1140d212602b849313ed112e02b861b13ee106c225461b80ae27dc508843113c2) (q (ReplayFast.packedGroup 6 0x1ec3b9837b022e08642cf80b70a1a31ec3cd85b30a4e1ac41bf8255056e3de405580cb1dae309c07a8afe843311b410c4117820211aa016c43d02fe031c309802d022d1dce14e8d168d772b4c5438ad680f70a7403d464382fe190a282cd010f2512ce215842113950df6259850480f7149c1bd877315ca2bc435d807b06f91e4e2ca82b703723a6c0658fac86fb105c2cf850d0b661ac4324881317862bfc68b8c9d058e0df4546477386f61aec67180b68d77167c1bd86bb0a1a11ac4cb8e890b661ac412a82b70156149c62146bb86f602dc4cb853f819e0adc235c52706fd0d7600c87cb0d7501ee05b835d02fe11ac1bd80c703fa26dc0ad8cbb0b12045429f84f700f50dee2938cd680df05fc235815b00de1a841bd843f111e285a1aec59f016e14341ae8799116a16cc35882550f261dca45ac0b70ece22d406382b7132d1dce293877312651e4e05580c70532269434d89a686bb3a24583850d0b3e16cc35886b7064603dc05b80c906ba1fbc2938cd70eef209c0fe435d853202dc0648777060e196c55789a902ee0d744d347778a1a149c5788cd706fe2b646678e8516191dce66b82b706fd1d8e224840a8ec30c8426a45398a7222346fb40b7816e1d8c05b85270ec102de3b98776816302dc05887928ee7149c3b9499387662d022bac3c309661a9c1268fa714b1081674782050ae923f611182271d1a3f32413c58f104d1fb63f688fc92d30efc756461d88de187215ac2b5141d1fbe1e889d0838f1fbc0e3487f8b5a3f1a282c50510fd1dee12b877a912b0d4444a4839811a20e24a2c99314f5169e4a289688323169c0c8483d907a14b42928a70928b10ac21889449a2300f42f54d0f9ef20adc0dc80350bd6341e15b80d71ef2341a2ebc0d50bad342e5848ae70d362bd2667ca11199d08860dc8a0f044500d601a802f044207b2684c1b9056e2afc2f58073044d341e0dc82231e7206e402981ec9a0701b41134d018b123e9a667c96d122f143c667461b8b2a245c6f2844c80b7016c30d4cf784b21954061887699c7033c7cc8f88999b312451d81fa96230c9c588482784b631244138f84994b39742e98e568eef0a7414f8776984f3e1461341d987a22d2204dc55b013506960ec81a4989b0324237815498872bc415e8ae4839f310c0e74c279f8a00545a44b9d9f5225b25cbc8a1053e1cb235fc1bd0d7d069610281a496c302cc15e4b15949e105c52b4a339dae0af45ce4751972e1d42414c06f10511f6600881b31f5908fe2bd823e80cb1f644378065119123466ae88d092f7166c4bd499393260a64666499394660a8c4c940a5814a038c0fe4b118b1e102a515c2a31455296652c891f0a4e248252cc52b05b714d453841f985b609640ea8ec503f1265e49a8c4c905b3b0c0fe8771905a1dc23f2cd8f0fc908e612d82388a1b143450386dc92f716742cf8a589207329411147f9845a197a06cc7f901b21fea3b2c76505323c723b2c997054a1d9243bc59316c1192e21d83cd08da26444f6864a8e3721dc14c829f0e3523ae7c288e7989207f243bcc2710ed229e48188eb114e1f6415988e68a1b279c27d8ce305a6142c2868a7319ee2c445398b1512f533de671896c96c710842158b628ee70a7414f877299cf16242f64ce389f6333a670c06d03e928462ca81b91ef201645088ec299af0a646b44b11853a2c423b0ca31054e1d82667c54d0abd1e3e21b842b0f1d331e4b084f0998702cc57440a18142036a65dc0370076056a4d9c3d91f05233e4d988ce91af10c446b474599c21d12577c9ed1f11297e23383a914bd1d163a282a713492b8e05c81168f331e64577841715c532e62948056995f05d47924ca599fa08924d7c4791eb91dd63ba82a5135d029e23385931156029a64ec5b715d525d629a852712e930761628c1c98ff0b6432742bf85460afa4efc2a313bd31de1718492941b0a8c5064c1d82ea1a623e1ca0d054a1f0a5e3c9d91c2d281e27d8ed091e323c4295886a8ea31d445e3422d879e1184503809f0459279e60e89e709f63e424f3c9e7183927662fa82a513b12bee57d872898db164c2da83cf0b212dc610685bb0b2123467b78b70919f233c20e88d08d770814111401380261aea624c0d7189131962368c5f046a080418889ec98bf11b41e88e8f13da0c4c1044b03896e162c25a89ed046926561118b0304491fee4ca87fa98ab3b5411a47fb86321fea626c933161d246e48d889c9893030c00d426384c60a3a406c80d0f75277664e8a00916f0a9c45b479d8f3a0a944ee4c3f989227723f5cd630fd530f612f85ab1d2d30ce66b8a04984725847714c1d85a61b740ed85ab183a16341474c1d85a61b7427d8ee2982f11e434c4817837a205a60ac2571dca10347614be5961a0a8c4fe49198caa096476181b5037a3de42ca85b7115e2f945568919018602ec5ec4be5915e39ca3d5c9cd05321eaa5f1c3d715592f6612c8ec3037a3b1c32a809f01b52f5e747899085670b24770847702420aca5e5c18705e12f0e2da845f0bf1114e1e6846708a52c9621c87fa88a710e42294483878a2c9210bc483042d1c461df8710978301d4238815696f3161c2fc47b59f9a089a0acc15900ea1ed25b6c31506092c0e01b81c68453149c58141ff819e08a40ff4b61879a2ab2597c0cf1dc92c9e413801a9303) (ReplayFast.packedGroup 6 0xa061c7828105060dcc46688c10d4a230a140c5d305520b3c2f280891bfe0d14700427f914e227a0b1c1631ba50926124828304fe389a124c2811c9504a66e98e510672394a042c57f0b020eec1cc8b6c804f089448183890ac1008e04682491eea0132000c00100460a443564023800220440138001004604a40dc80851d9d04a67a387a28047000401181eb1021008e00087a31e8e00063dd8b9d004e00043c881290a361424311872a800304a40138269000217bc0fd81d515ba146c28480230fe1000609480270a12146c000811c86df1ee429987828337214c5c68ac90c9a2f7a09ccdbf063504a609484410a3614343cc4129943e009e2ca8129004e0a4476181fb0b12160c2c6802f0141009e3218129110e111428682690f76066c6678623089a388c01e836f036a06e418a831b17b203d400b820f0a3a036c09c8e5d070e386471c80271c111136443844509d9066e0cd8129088a221c0c685bf15d60c520cdc6430252221c28684450f76066c1b784ec83371eec0948445110e06342ca819b04b216fc01f831b089a005c17b80db1dca3c1c2d784f30a3916fe3218129088a143444387bb09db39bc6f78331068a0e6473e419b8c861eec0948887088a14340cd881f007e00ec2938def1cde0cc41a28e7d030e0e7416e83a5159616fc3df419b8c8604a4276877b002e0c6c094877b002e1eec443844503360cac19844ed8a4a2e5a0cdc887088a06342ca8ee504ae1dec3d980a309da0cc20b1ce4d06663942094c6430252058c408808581de143416f826900621a7479084411e8e06e472b8ec5010a32920b1c12910221cec094c1290f7607d413486430a1a04a42f781d503f61eec413802385be060c08786051e4238e47188def1c92058c011801d1cba066c72b42d18552174c31f8dc50b9e372a094c0ef0c86143416f82690f761ff40c18f210882000466781bd036a06e403b87ff0bca0b3c154827d1c620a0c0f18e568003060c2208f211bde03bc16f82690002203c71881291562223a000c08d01de0b7c1348213036e00040ef8e57045609043198457055202161418e308003023416f826904fa0aa422b82d11c6218cc000808504811ff608e8643088214343dd879980fa1e623ddc511199e146a321c7bb102607ec3fe85eb088a221c01786430c460b4c6878f028ffb204c0fd83790ff9223e72b828319491ff640987bb03ea1ff2413c11d0d3a1102409c7fd03723c0a279c39d09e51ffe6f780891c111ff629388f48f771eec28d80351e051fce1cc84f88f77146c3dd81fb03aa1a74790844105e204340f68f391422382c78686d48fe3110408e47bb8a3606e44b647b384ae36523d1cb0b03f51396272879b8602006a3cccaeb11c11e2e29987ba88d71494235438b862a17e41c582248eef37546f885231bcd1dce0f181f28d5b07ec01785ea8d531734175403d807a00fc0fd467d804a381a0b6c62d133905a60bc8169065a05b2322c29100a6035c0fd443387d60c443bb4423884610cc20d87a288471ecc2118ba48a7f209c5a4409b81363a0c2ab8e7c8907120c29f46438a4e1ef2172c2e50cc5167e1d78b5a8a7f2e8c5fd847d0fe1120e5cc87f30fe111ae29388f2882f13a4147437d9a0e146a1b7cd1103f500d615b8f79037200d42f542db8612275a10bc5ad087a085a157ca9b08ea2a7a037c0c900dd08661df8f811ad5045e55e8aa71b362ad2080c59b0b3a2bca05bc59d06f901ee08b807b0906040401680b7113e141452c410180f6296403d811714d602dc51a802d0ffe05d4080848304322944214850d113e0adc6678f791f4e032c53c824d1f0a166c45286ad01ea1abc15783c514c50866535850d043211ac52d859d06de33aa080c11700f63e8a016c07b005a0b6c05b84830c862962016c11700f602dc20b82db090604040164417822e01ec52182db150202dc2868a5b014e294420b88690d6209547a041018202227a16dc07b022e29ac16d853f1486045c03d80b71db62944214850d14e20c3454088690d621a2c12a85351c2224842b68575957e069c262453f80f6045c7d04483822e2c1216dc11700f6296c2ce850d14d610742d986b905b629441b28a8085b7045c03d8a5b14d602dc0648483148614fc16d89208a7f10742ce850d0d422a040b7878a89071674286841d0b661ae41f68ea906df11e4540411786de01ec05b8483022e0dec41e44838b3e14fc03d850d0906149c52b837f149e2c5466785b314de15d4358446b843229521b7c07b14b201ec1b7852714d10dbe05b807b022e167c29f852714620dfc23582b702023de47d386b10156032c3fe8a2108b20dbc7c280f514c114fe2cf807b016e14fc52c459f8a4e2f82241c59d0d52333c4bd446b80f614341bf846b199e2294537446b9b6a293a08bc07b022d094e2998986822f149c2948a4080f70a744cb829d00f6045c129846b0f3202da129c29d00f6045c3b9859f016e14345878b090f362a444098ae70852094c2d98af50d621abc3248e9309062c0423183d516460b2433e811f0c8a1712241c2550905204e06789808f3701ec08b8f7911711dce14e87728f33141445c47938a5a2c7a3b9c07b1a4911ae14e846a8c2710a424b446b80f602dc08b81011171045e582807b853a265c05b807b0ee6045c5e4837b887a121c6b54117816e))) (q (q (ReplayFast.packedGroup 6 0xbc401181c7870a17a20cec589033a07f200ac0150b1207f42be858700022f2c0ff82f11d5e068a0cecf610d51028628d81e0802b00542f78219036e189c00085ad04ae207c772859506e622bc0ce82570b2a35542d681c701420b4210cc001002a095c40f8ee50bde08d42ca896d05e217dc7578218806f143c0a24015846a005401b83a703370eec2b040c79aea308453f8c81033500de00a8373046a0e241cf8399018e07ec32a81fd007a0e3c01b8f8501ea0d3413f40c7847e14641a9803b0b92031a1a9c0011d86163c2c1825b06a6032c1928fc4818f2b840634389802a0ca400043858b2a0b3c01d8273036a064c26d84e903e50b3e7fa81f4802b0dcc000801505e20b3c1bec3a91e9109fe235827e802b00541a3c46b11fd0cc629688f4802b005411fc23f06623b0a11fc25b063100560008373047e0e241a381fd1d8600ec7838385002a15341404347800216a42c7858d05e20d1c16781fb1e0e0ea427c423f800216a41b9838b06fa08fc0fe803b070a06640ca8a96847f08fc1c5c001071324640e443858b52165413988af155a02ec3b1437d847e3b0a1b9c9290469028612b8595082e028211ac23511c10d4e2248f4e869b0cc40fd43479d5e102a198c1b5063314443b9423f8a3608fa168c5950892246a167c2cf149207f2167ceaf080d0a062d4896109f100f601e8f8c846b00042ca82f1179608d42f78ee5103e095c0878218846b2f2c0e482f100021954065810f046a0a0419483a7064a158c613851685033fbc203423587320e6c20342198b5a0a3c0ca889d0a8e3e4a0f2c1d50caa00ec00085950aca158428b84d90b5233dc05041e185a601f20a5c5d70efa0632063c14b018e0d4c1a3834d1bb505b6198862d147a05b20dfc84517a62aec3088b7e832715a45f1801a82ab1c6443388630f9e21740f2885e8297031c0a58349068237aa0a5cddf069e39aa02ec735129a10b439e401f8522007a000c14b00ba00040fd82f102fa0a420a5cb0b00b9031e0a580c706860d146f740c79bd20d2c73e405d80ba0004063819300021114223843301aa11bc0c081550b2a3f4c77a85ec8327017400081e1037e035430e8193046906fe00080c7037d078602e800108de11c418a405d83c2017400080c70002111406a8b790bf506fe44381be83c3017400080c7155e3d0c20c81bf831a17e2063c17d018e045202ec00105e20bac0a9805c8327161c1e8803f0bee0c620b4c857041504e674d85f1077e0e7c0b44001800207fc322813882bb122c0ae85f51cf505760df87b107621dfa09cc0010326119c09c82391d8504e60c9800102ba0bac0de813900ee0a020aec13903c200040c982cf02ba00fc7b2807704310b3e0c981390002119c7cd8f6105d60a062e68ef6847316242fc420f9d8607ec2c48595121d078609c896c82bb00fc1f585fe827304e400081ff1a0e05740f085171da10786000819302ba07fc68385950a2a1fb40f0415d800205740c98c6f0b2a07fc683837d05a6078603e868882bb06dc00081ff0b2a0574178818708ce3bdc45585890422240c0fe82390be105760ae820e837f0ebc1d9878482bb06dc000859502ba1a242c48f2303fa08e430a415d837e06dc00081ff1a0e078428d815d05023b940fe8f8d047d0a060df81b704720c6417b851c84730c44624415d87820e641ce815c841f06dc00085950326119c34482f11156161c10886871206128c1c641e1800207fc2234193800207fc5e5415d8622057447341299e16108a042c51103e9000604287a30001007e45481fa8003007c04282390bde000409481f502c7143c227414b9cde39a41a88ddc825302140ea801f010a04a4443814b0472083c17885ef03f63c3436a887310ba0a7c38c414b810a04e611182eb056a3b0a042c01f052204e40428565000104e6178801f0252221c0c6859502710216094801f010a221c0c682f10b2a04e40a581bd00020bac00f8bd90ac20e9c0b18ee505b9058e06d801706360eaa0a5c01f010a0bac3b8805c810b04a4178801f000216540dc81b7037e221c28b818d0272158426f84d90142195404241398942061a094c01f088902162ca82110716089404283ab09c21582042c38900f101961bc82eb00bb3b94013c65505b9007e0008ed1003e1cec408401f8002009c34e850f0882046c00f85ef00473b0c12d844e803f000401382f104e602ec35f81b900ee0bac76281e7036a1a742208f21031a143c077855105be165401180a5029628ec16a836d0b5e186c3cd81630756007c2ae839b1b92378c6f38df11baa37b40b581928047000401382730d7e06e403b82eb1d8a079c34e84411e4203bc2a882df04d2008c2b083a702522aa41d4827d1caa0b4404685d30456389472c805d1c69008e0c680ef05be16542de8023070a0c52013c4fb004e3b0c0fd80ab01961a741758f2108820ad411180770daa21cc43286f310c5009e34e844102361a742208f21031a000417582f101de0b7c2ca8269015600ec01380851e1a3b1409c80650756112c1cf838f0dd637741408e4c80cb15442ae839707320eec0b1801f0eee01946dd40238aa209a41cc8163003e372414182d0803f08ac011801f0cf9021613980bb007616540db840d0a2e153463784b509ca158404284f8804f065478381e105aa084427180270389) (ReplayFast.packedGroup 6 0x3a4410540a5814a14bc5a0421986ea1242033cdef00ce382210ac29d1125083e29988c8840334745bf41fd83fa0802103c52d15990806479852f118d07fe539852f148107f629988ca83f3149c48041e58a6a14dc59a41e183c210d420e872483c32374212872683ab01ec79940d781ae21da0a7cc2b143d027e1ed836b0c2e3c9c0a7839b100900260048627013e3d6a0e4c527171906f61d88992836b14cc5af41698eba303a08bcbb7170e104c5f940f389fe2fca04fc09f0002189c03d40cb855e2a72052cbeb0a662d0a04fcccf01e6095c05281d5036a1954763809f037a006c2ca89411ea205a4231836b07b6032c10640a5814a06e407940a59282029408b80f31f8625b41df800114be158208bc94101e6029408b84471dca035c029815503ae06d40f6415581ae2f5c624411781e62cbc052c96d128203cc05284111e4211a438889a102fe205c03b8154814b25b44a080f304ae000408b83bf0aca0b640528ec2822f03cc4f38001132e25240e486b10d6e1abc12a835b1d26076438f81e10a56045c4b38973126e25520f0cc0917562fa449b8ab683b3149c29a8c5d12ad07262d988a50b3a071e5d9852717510716190871683031d7c0c041c18962134a0dcc00118fd067618e87f88333350c60341859a86347a0c0cb4f0a6e25ca0aec437033105561df8ead08f62a0a09cc537103904d623d8eb48263061425640cb87362a0a016c52d0a6a1f9a004c0010262002401681b9019504c600481311d8616546734131801204d412c8fa7026104d609a82211f4d04d60008009005a032a085c527182503ee07d8c8f170500d601a80c71815032e4be80ca820f2d9478840fb97262e245c740f9882a2dfa017cd5708560162004c02f0011016607c85330a6a24ea017cf79000207e2004c0590012141401740c78a5a14cc5ad405980120adc01781b91f963e9c12d85830b1e000416b86bf018e041c02c810b00f63ce407d81ed0222068a085c00100f61cfa07dc4411e42122c00f8e5e818f00bc00481b90d7e3eb2004c0c700020b5c01786bf0b2a250474d8c2706ce002207cc9470a6e2caa065c07b12e1031e06581bd036a000407c802f01e61cfc07d80c7020f03d47e240cb9d86096c01781fb019602ec00080f901e61cfc07d814b018d03ee0798d5681f300bc0678fcb03fa06d412e80f3199a1fbc6ab40f3800201ea043c5350ed900d6297852d169900be00a803504b219540ea81bd000200bc06d809f046d00be01a802f08ce31aa01ac087006a00040c280f3000204240e040f3805e16540798fa70b12127c7d38589038a00040178aeb01f60b5c07c80ff8f5e14bc3c540fb858e14b42998a4516ba0b2455040f3820e000416b807b0e7e03e40794087810e00bc7d3858915ed021e017808701f62b140fe40fb810e00bc2338001018604e4100813500f60b5c0aa873f01fe389c07d8dd681ff03fc0858dc68273163c0ec4135862214fa043c02f08ce021c7cd84331281041e0008184810f0fac4b6802f0b2a04e44a0402f805e06e40438d03038a34244704087805e3e9c0dc858f04b2340c0e2825b056e00040c48c49010e264409a858f13220f04042810702b904d618e822c820f160c5884087805e0adc1f482391f4d00be0438bd9010e00040c48135033a000416b807b0312041c01785eb00621df465182491471041e000807b0efa03cc16b81890302375c0838e3a830328940c086c2826b1124043c087000204d2043c0010312021c0cec19d0381021e06b80c3010e07240da8a3b1d1e071a0e4c08701ae3b0c2c78f85038f26444a04087841e06d40de88eb010e1fbc4a041c180f603ce39e852b0f8d021e10781bd00ee0fa400081890b2a15c42de82d7010e025c09f80f30282070209ac2590caa030c360813481f3071c08380f91b8d071e70d80fb1b9907160dc88fd0a1e3ea20cec015072906663de84310f5905760948447021226440ae4135826a08da0c0c29b165105563e385290f0d054e5fb84791779052e07a801a81ab1acc5ea40a583ce0a22050cf59046501961b6860a804f0d9c182401f973620d44f98475178900561488053005e07ea000c2f10002019400f4001802a3d0c0008027002a3f0c77580a1002a009c2ca8ee50be60bc2013c015014a060463185dd004d02960008015004e162434881fd01aa0286224814a804f00542fc82f105d6054c013403d87661252011c30b061a24ea00ac0230b123b0c0fe857d0b0e000400a803d037202841788ed11e4617a428b84e10ed620fa01ec19d0047008c2f780010b5a095c00a828f032a3b94178869d103e165401e877b07b2127c7c1403d8b2a2c9406182fb0035008e00a8595007a1a7417582f1004612840f282dc8047005434e8001004606e40e4848708a62f6201ec015000200f40aa8aeb03723c1c28d82d30d3a029418a86eb1c9e38b46ef828301f61c72052c4390f2a029428e415585d6009c00a869d007a0004139803b02aa165428d81c5105a06641e6843908a61e542c884030a39055601d82f1000206d445783190b52071a01ec01503f600f457582f1133e089a052c439164a0bdc3fd403d83c23b0c12d85830b1e07ec0ea801500021a7417582f1058202941038f0d0cfe17a401e8b250a360b4c10a805d02a9078600a800100473b0c2c1858f03f6)) (q (ReplayFast.packedGroup 6 0x24203c40705461fd2203c5270f250f7e00482ec86d714441b583df077e297c3b543df87be101a209c1d703d203d44f6818b831604521efc0090202279c04485b30d6e0d6c1518413039a149c1ef404180e60334189804088270024044810113ce16cc3578527081f3a4c1518b23186a0d4c206cf7305820a22201c2d905110f7e1a98b1709621d821b5c0090a4e14cc1b543d98a5a1de2136c2550a5a0f64258826d098609bc1f3426d84aa18e434584c5195209b41ef86a687ff2e4c5b48b7507b711e47b985db09250f665da884b16c22e121c4c0ff07110f462998672851f09840eb828e870b1314258852d10450bb62968533145a0e22062c11102261a82038c0c500e107660ec83fe847308ac78a41438a662d5209cc50d00f6000420181390a4e2a0209cc07b000204e42938057053220f45358431081904e600084030286104409c823903061c4441e42398a4e3d9a0a1c001080600040a181390472227c38d8183149610fc38884731e2609ca11cc2ed1079050e0a180010805050e1ed8009070a1eac004838502860a6434e8238828704e41c2883d08d200241e88411077e19842158142870b0e141ec80090806103643486b907da0bac17882c102de3c0429d8561075a125c54743d980120bb434e83d885db04e400483bf0ac214ec78085270582015c1768f0888070a6420143db8a4e227a1c2c83d0532101a170c52d0a6a244a157c5db19d509264f7824913a504e615780090a66000409c4249861a09220fdc1fb15a60c3435d42af88060a642998527148501e603c8215055e002446342af805e01e410a8a76847f31644694215842a01e4017823e842b08541518cb8854f075c559423f801217bc1bf4215805e01e42948b0e80f301e410a4229915a0a9c3904215845200bc299852715b5083e10782a315a60dd456a420f93720dd44dd41fb88562b4a0f2c0b302c71c5443440798bde00bc03c853302730854456410382060a645154103934e0a744c54079805e00242998176805f00bc081807903c9040e0178103000207f2081c02f0197149c107402f805e279c00489db140e00be065802f10fa2d3a017c02f019607ec0818b4111c21b042188b3b08ee181a081c1fb020608fc01786c103f6032c1ed82eb02c60b0421d87510d69040e0fd80cb005e002409c810282e724341528736827310c40ae89f50532108453482fd173d040e0fd80cb005e21a429b81390d72259c1f68f251d5205cc239847708f21cdc4af8955087612f2065c0cb082207ec0b18102847f10440b1c2270c1e0bc41708bca8207032c21885330206032c01781fb02c60a6451f842105fa2cca081c00904a5032e2868103019608fc2998789070a07ec5a3802f044e1b041788ed1055e2cfc0b7899f0a1e080c74a84bf167108fe0c080cb91c221a43588649020600bc0fd85331282088c11386c103ee183c1ed82eb05e20abc76881ed0582267c3ec82030a1e1ad415881e31a6e032a0b1c2a50efd040e017800903f6272400488690d7214cc1f689bf0d8226f4774866a805f23840178d37047e2502017c02f140e10340b18299148214dc48f402f87b6040c208802f044e0bc430782e1933e046a11fc2230fb20842081c23f1a6e040c503840d0a663a542d986b108b2192412a840f0446089c17582f103ee018c160816f0562201c1708a98881f14d429980590fba008c7d9423f801208fc0b1c22702c63b42206c1fb0012273420389f5140a270443483af0d720fb453382f082c71f643078162880f0024201c52700ad03fe15280fe87b707ec5e5438b87120f6a0fdc69d03f50dd61868374847310ac7bf41fb83f601e42f7838b010f021c11c40798446089c17582d50b8e01e21f4cd39097607b209cc1390fc5021e152808681b310e406c42538a6a14cc48441fd9d5622120fdc1fb04a607f21ecc52d0ec9094e34e80091222094c29983d887b7280429789c087b31d0c14c875887a30a7c152842f1311050e0a1875a84a70a7c152825283f70f441138ed105e21a74307899f03f601e438d801102c50f460f2869d07a108fe29a85331ab608fa1e8c009122200241c541a5896e06921d8c0091c050eae1e8899084cb2a1428d41a584ca06921cac5b516e10e4e43d88cc871f168c384438b810e14cc29a8fc8871314cc4e243858a6614b45ae42378f02207411b8b348473243429b89c083cb08e40f240878ede021c399437588563d121b9c5b5079e2a521b6c05705463b0402b41918322015a15fc2bf0ee9022674482a301110dae695805686a7311c02b434d96e626bc41242d78b5a0b5a080c59d0b36277c080431d941a2c7207dc42b01f50c6621e811a860b21e421e81e902350b4621882d08327064c00d858f064e103a181c3cd08723e0a17dc2d504210b7608d8fdf00663e3a16bc45f15a10b462108ba6858f21a445287c2856f1c8c21784290e4d0abe30a8226853726e454389bc84ff3cb4441427597720a64218889a84e7228414c888884bb0e741d484a4811310c47b5406180c2022212dcdfb054612ca12cc0091f2a22fa124c42b150d08fe2998535123908e6299853510c108de20f8ecc83cb21ac29b88c681a307944aa40bf817e095c2ca81b701a21aac1818392846b00244b2416d82da15741d5423396ae2102110c2750449080e21d82028417) (ReplayFast.packedGroup 6 0x1c8c15b853310d23c0435c853b07da15841d683bb0299001616089e7079a145c0ac8561030e0e5c13385850732001467a41598a7613841d48cc11e010546398862105d60b04178816f03c221a435a8f010d72276429d83ed0d82158439183ad077614cc0a6c6131189020e02f812b0106145c1dd880a8107017c04141438a4e268a041c08300f23cdc0604083818234dc0418f37120504c602f85168257017c28d40e78a5a1cb4152888881b3095c2ca85ab0ef6365405184dd006206342c840c18a660e4a02fc9e704fa002402f80c101b21544287814301ce0b7c7a18d3705d60c0c06e82c1077a121c2b0853b074e10d464587b50f9606cc0f583d70422216c48184111e020f84035c12b1d3630a464a806b1931039e00489e7057e12c42cd80e708d20efc3b5853b029a089c55f813100da10440f685b3039a3cfa0a6c009057e166c25889e7034e0c0c3a2842b061a178c2d94143887a26cc08e830301c201e43b583a91ad5047621e817f02ce04740f48ab281c300240dd81e703d62acc18c816701c10366060805f0012279c28881db02861a747a182eb0582036423487b5037607ac0a680dd0772121c19484a519160a04208853b1e020f8409585bd1852329c19c8ca0829b164c30f868881b33d0c34e800901b20fa418a81bb03b6121c1948c8b12c21f2c14083a315d9050e28880c100be00241ec80c9887a20ea060c05f018203240a1814d02a22afc5e541518776050c17881b3037607ac0a88449136614e40c3415185e217dc3548075030d053602f80c10192050c69b814d086a1ed20a6c0c900be03040a1814d089226cc2d687cb07ae0c947de8fef0ca1053602f80c10192050c0a6807904461ed478d8266829b0304064805f02860bac1788d370aa2084c13e81b303ce07ac0c3821104ce05347a98165073a180c12582790489050e69b813b81d20eec2b083a70752194421a856681d33cdc3ec842e8193030402f85111b86076c2d68ab304c63a647d885890af6098406481a10445032628881bb0f96064c19383a904c90306004836d001203243d380c100be279c074850f0276079c0f48abf0286054412f864707760b046b38f0082a310d409d41438f4e279c448830d063a2294358825507ce02ac0c5413b80be21e420140e9801203243d380c113ce14440ed8d950b1209342bd8ea10b7a118c074852d0986050c1b086b90275050e12482a304de0f9c57440e98a5a03a4358813b90d20b0a074c63904aa09241518271198603a2064c05f05fa00241b640c1801203243d380c100be279c1ef850f023616cc35882550a66037c232848910e9037e06f81fb05460a6a097c53301be13142b684b107c62cb208dc5990b36050a06fc20f061a337a064c0c100be002476d83d08183017c2d6800900f206cc0f381eb07a2098c0608acf0315030621d89c30c7a047408d83a9093627b4193881a80bf017c0648f43001203041b640c980be037c03a80c9044e21640d981239a6e0842080cdc3042103260608f0b00be037c0648447031a00244f382670e8a0c34091850f02020afc55f85b30962069c2f1412380120f6206fc05f01be3d0c09140df8182017c004813b071220a41be80530a1e002418a84471e16149c06f8017025e0cac4ec8ded1cea0ccc73640df81be1f4c1b7413b82460304223805f1a6e0bc40ac826702a23c8a091c0c101cf00241e840c180be048c2388075019203047a186ff02fa039c113844105aa1a84038815703662b8c04fc13b013e006a060c12300be0304004825b047205fc35080b900e22afc0d983b90a7108e606080c900ea0dc40778213088206347508c7d00c2313a064c1eb157d030606487ef10522afc0d981e70182100a091c05f1e6e048a107c30d06162b4a0bcc5891df63bfa0b3c5890af617b2091c20f00be029c09181e703ae088c662821082470024293809793ce0224211840f0d5d017e004836b056a10cc11c89170f8a0a943fa400783b61ed40f585ab051e370c263827d0b2610e434482eb0dbe3d4c1ce805f012e05e40a6821107520254125812302ce001a21cc1db0f6a111c1d581db03763ddc6ca42398012279c2888d3705d60b041dd85610a760e9c09b80dd110e111478083e1195632b474d85bd06fa118c5e341378ac20b7c10986c10bee04dc791805f086a01b41d487c1012e05e4003814d02ce08e215ac36b0d3a10cc21c85ab122e076c6e18263089e114c0ed822305120ad46ca44539e4200244f381b3037607ac567814b022a149c296816f0eae120c6758bf4889f0dac21984390b56076c131869d122e370c20f82890582149c29686cd158e2f743d2856f17e911362938ba088731a7400489e70a221c7c69b82eb05820eec2b0853b086a10e47908f010b661ac412a852700ae2efc5c7844b96c2215221cc61f0bed10d60f38f3a88670dac03c81b3085f34dc108890286db149c1b64423930a3182107c009041d0dae1b5850f082d0a2e4f08fb708d20b6414585890bf90dae004836b13ce108a207c40f00ad108e080825b0b661ac412a852700ae0d4c1518c5d15cd083e4f38533041d0dae004836b0a1e101a0d2c43f075611b40ed85ab04c6164c58187cb08460b642db825f034a317c2c84425809e3dda211c1db1dfe05841308aee883f16d42c983cf01ea21244f68b26882f)))) (q (q (ReplayFast.packedGroup 6 0x252a011c9e710d21ac400281d10a6a094c02c802300c9003e0058535000a279c007805110d1003e4a7837512b5002e29a800505fa002c2188a928017001417e808901de009c4f3800f12fe34dc43486b101ee14d404b800b12ba254c496847d1f49002e2cc800b002f0abc35a400f8b26118445589e7000a009c17e808912fe21a4358868b0a6a149c007809d1add003e1e784610b26028409980e3001e005c32d8307098a12bc258837312e902764f380ef012e0f3c230826f13ce21a4358864908b2028408f814702de0ba41608cf1125d025e3f087db0da21f7c36788690d720fb43578e930b323dcc23c82cb19d6370424840899e6e009a03ec00912850196345825507c60f9c2b6895080bf09841534027804e00142938535001221ba028c6b104aa076201dc46d087e0efc6b583a11505009e0028935002b0a8c6b740139412015a002c03b004e17bc004800513ce004c02f8aeb00a201f2009c9e7000a009c77285ef036e019400a803b015600245e18012802b00ec0138595000a279c671801500fa3a6c013803b19c6000404b403b804e000401380890bde06dc0048595000a279c01d809d08e213dc455807d0422088201dc027011209642f78ee5007600144f3809d0152036c05180b10c9e0b043be84490d6a11cc6c440b183121064221852702e23902054c1890bde06dc772803b04ae16544f388eb02aa0c4429381711a2a38f400a84471ba216b418083331c7d02760448027012f00240b24089804e00040138ee5019e3bac2f781b70156002400289e700ca017c495815080cb02ec01d82570b2a0ec43e888af155a00c403e405f804e00240654027800a3b4401380e7000a009c02f814505223c6202fc06500be3d0c01389e7000a022406e82eb00f23b4417d854f12063d4c23485bd196214b405840898b261a2403e806d1e45019601380051da2039c0328227004e00146704065804e001476880e70112017c0d9806502462162044c05f004e2f2a032c027000a3b441c4402780be1a7401380051da20d1a013c00500be279c03c80270b56076c6e18f1904c606ec03280891362006a044c4c704263c842208e5704223974293852080cb001401381db05120b0476889e705fa14b43ab844d0b66149c3578bbb17ea324c60f4027800a017c03c80970a5a009c0fa804f12ee02a2013c0891da2235c4f381a70182009c2938c10804f06ec0d3807905be084c4f384b1114a149c35886b70d160d6c262830700ca01f40f9809d039a1a7c3f48eb90e2e0c7c01340658b5a00c413185671f6201941b38f9e813b0b042cd89e703e60734143871703820c7c1998c57013a08bc2c582430ca218bc23983f50a91030646b811b124a16cc74f8384815316b44d98cd90345025e002805f01123b4407782df0426279c13e871f1e4216cc35886b70d5e1ae41ad8e9307da02a429680c103de2afc0e6809707fe070411782430c66115c13682a8818314b4002805f01123b444f381a70e3e3c842d986b907da1abc74986b10d16025c1ff84b1061a1312054c0891e42279c2208ed1062a39bc2968924811301e417e808918ca02a40fa822302260bec17440a993ce3b4438f807918ca10442d986b10d1614b435c83ed0d5e3a4c23681a70376149c04b84b1098a0c1c0d7810f05d20b045dd8c1f1ee62fd204bcc1917e20f6c5da40899da2238203cc1d7036607ba02fc36d0286017c00281db03de06ec43f805f082e00144f385ab03b6098c0f781bb145e022421186af1d26149c1a98057054630d45918851198d01963e5809680bf017c0028a2f080d017e4f3805f00f23b6c0328ce501823e2c03a8429120e21a435886250d1615b4186857480cb01e402f80c500ca020e55f81b31052020c05483bb002e14e2041c2d90186191a032c05f00f23b6c41487a7000a279c08d85b30d62095404181a70a6607bc06f81d700ca38aa062c05f00f23b6c2d680ef000a084c4f382ed06e201d43d380c3051a3bec7508daf190603140308c56818716242bd8ea0812f2acc21281f080f3050c02f85ad000a279c03c8097080e030c12f8879051a07341dd82c10ac614ec78080d6818700140618f3b03dd035e18e859b148e3bc2061c05f05fa025c0d3852700ae0a8c548881515ce094418683f0817f1804113409780be0bf43d3407980be0bf44f38079034e1e9c08d80838b661ac43458255025d017e29389e70112108c35b835b012e0d4c02b81cd0546071458b4041809e0102002c05f000a145c09583bd1015004e7bd80830b32149c15580128107020c155859d0a4e2efa009c14d11a900160028001002616b40ac800504ae3b0c772805f018604c43be8449017d030e12b8fc30186145c00a80d7031204fc293817080270014000815900be001400984430832095c7618ee5026216ac05fc0d9002a063405f81658a6608a2009c00504ae3b0c772803b036e23ac7e181590b2a017c0f081310026111c00a818c82b3001412b8ec3036e3b9401d859502b20ec43238001182a22bc68682d882b3001477280bb019e3bac12b8ec3036e00ec055859500be279c09885ab12c200041ee815182a216642ce88e482a3233c2d985270d621ae412a83ed01060534685834d16cd053676b82bd11b5020e51988d8800b04ac02f89e70106188417882eb02de0b043988151000a) (q (ReplayFast.packedGroup 6 0x10c443486b907da1ad42ed803c817f15444b640ad8f7e0a94607400f884e11e41b2800f0c521b2c338845b076a278c7b982550d0a151434d849301661152051c847140a02cc5c04005814e05fc03a83bf00e204d44b44003800600140fc406d90a602cc5c6406b8a9a145a016c0ad00c5002e16087a08007000c0048005001602fc0518d371e8601ac057859308ce00b41758ed10b7a02ec21a8f53073a1ed41d3813719f901ae00580bf01463d0c69b855105be000c004827d005a0bac76883bd18de15841d4843501761ed40368cfd043e17c46b5892300d5028e00580bf1e86000c0048005014614b43e440a3800a002c05182eb05aa0bc40b782c1001218c41038ff300c7031433b81a7044e088c03181f70292183415840c58c6e18ec2e5835f056205240fb8d48817f002c00280bf05d63d6c05d80750309023e3be8449011d02fe0058003179501963be844900c902ee1128227032e0bea05ac6dd0a22111c0948e808153076c7d885ab09f20e7c1d285670419014e1e7844718aa061c0298108811f1b742888e8280e732ac2de40658dba144470c40518a221b7422381290782008c73e401b87563cac18980d30411002e0018009000a149c66e80568007000c34e80510006002c0048073003628bc032843d1366047407080bf06090196002800b00060144032801b0392097c0c284690ed63a7441b853b016a31bc1d486410be235ac1838411051a0f8c29382c10cc6304c35e8c2080e70194028825f0006002c004800500e6017c21e82170956121c0bf820b1b1101ce06680730a6a13fc4bc40738d4614d44ac8979061a0f0c5608c5d096202ea032cc3d00a3006c0018a37003600b4001800b00ca014421e89b300be299410880e104450196002800b0006019400d81c9001201cc3b5853b051607341868527011e12c4054856b09a61a4c3458255098a317413589e481532ef420a80c4811f2c6c5db8c1b15860b14560867b18b901ce18681b50a66391459b8b53138e2a8c1e1841509623982032c027003500ee2878a6480070014001800b003600ec0e48009140e0c34293853317ee109c039868304aa019454389c703a227c2039c2f102de124c6a28c2103a2320201dc0050012002c00d80031e6e34dc013803b1e42149c5fb82eb0582023c0398bbc811f282c5db8c1b0d2a2132039c30d015100ee7908441172a2e1c5528b6b13aa2ddc258853304a20c8423c85d116622dbc07a837d065639d2006c17d00e1000e002852717ee149c00480570196001400d8003011e00b4005830d096213fc29384271842168429980ef04fa00ec041800d1f66214a006c66906c20bbc2628073035a06a406b83c707921bd437b800d0559035e0d3826f157e089c1f380630cda0fbc64d885280770194362868307ee03bc002827d062a1bec56f86f9007613143478361150e3ecc59e882108ca21d42398c770b8900ee0d3826f0076089c706899f05ce3872065c0050216076c6cc84028187076c287887f037607ba001c003061a023e00580050391000e002800b0036072479080270012032c25880c313f203cc5d28bfd00ca0f0c56083210cae19c434987cd06ae0d5420084d109aa120404785450005030e002800b003607247908027019600242938bbd015313fc25883c315823b24061866906c202a450c40cb9e422fcc58d8bb718360d9476486cb04aa1a0c06540cf88e201d411c874f1ced033629a894c81972edc08b80c11835031e3e581ee818b0f0c7dd40c3884e168419084790f99030623c8c771ee502ee334836101530bbc039c4c504d60aea01dc1ad035209ac40483c707921764075400f884e0f0c23c8ee68017002c233843f001e002c21f8073014e014463287110022075c01d81b3016207b40868f88812f10fc233810d077a12b2039c00b000a028c054843f0756319402f81a50a9e14f436e8511065639e474185271c660fec5de400b800a002c04b801b1a6e061403982eb1da202762fb84350c3d01ce2368041877631d454140278b56076c287826303e6013c611400b805a006c005805105fa11b405e80cd012e164c0048005004e22ac020402780e6009c389831107362632039c14b03ae100a011cb450b3e2fe200dc005029d002e016805108da1fbc0058a8b19de0f4c039801b004e008a005c05108da164c455800a804f0d7400d400b800a009c0288917013a025c004800b0083149c02b8c351842214c5de8b2117be0104564400b8fde0c4c7bb802d012e0024002865f082202ec03c84b918da165c293800b00ae30d461088531642307456440bb8826100a020c17508360f2c0908450804f00b400280a90fde009c02040b18366075c10280228083153c36e85110a7a36e42fb402788da164c2d581db04c61f2c4558041004e25840bc8a948153001406340a3800a3c0a04ec05f079a10ec10189b305b9025e79b8051011311bc2c985bd106e030c77d828c80a300146a2402d800a25f2013c58f05b23bfa011c1d705b20582005c153184100160138001000a35bc002800b0a6a149c15287388017009c00080270d3a002a007c183094e0e6c330400b800a14d400585a70016022400289e7001e25fc011802d00a20eec2b0853b07523c041608647074e2922028c5330a6a094c02c893d03ca1f72016c5350a5a00b4170896303ca) (ReplayFast.packedGroup 6 0x10742d986b907da11e4754400f800a000c003800d007a279c00b801504260dc43b4859d083a16cc35c83ed0d5e3a4c2a88ed318ce11e47b980c10a7608ec72186ef0dda024c1d685630a1e01442e08284801b001400380150006245c17882eb0e3e05bc160800d01d2008c09480ad182e1e72006c007002a0bac1608ed1122e001438f800313ce0eec2b0853b001a3c842d98f010d6202b45d88a0518062e0412a8f37016e112a006cd370139001600380031406003c1508015001a2ebc3b48c070026002c0208d450786168c0018005007629944228c0109f602cc6cd82e507c9004e00180130022075c0d980b103da025c7c440138b26119c21f80a711563194422875d157606744588bd2801f0054006800314061a747a182f105d634dc3de884502de0b040168aba801b000c0038baf17da00343b48007000600545f68baf001a2c4c15085a308f2003c2d581db0a1e00dc0698263180e013c20d8d4312c21a641c78a4d02ea0eb41cf8df71089003e003800314062fb45d7800d054230040018bed08f2003407787050e0e106c0078b7f1a8a000c5898bed011221147ae86811d2637cc603400d8006245c17882eb181e2b040b782c108f2106c34c400b818a2dfa003c8e10026001c00a800d02fe1a8405c80ab08d201d43a7807100061a7401e806f008203bc3b4800b0b56076c4b084f509f6053c62c80c48027000c003800d0d3a00f40098769029e279c3f580c518b202cc3fa404196c603e2005c0030ed21d540288541007a0c8436e851108d2002c2db854f1d0636dc73c849d073e388c1c6400b800609f40058a0316262dfc55d83c30081004e0038015001a1a740d28007001a10fc63281d700061a7401e87550ed20a24160814f17ca108465b400d800600540038013001a11c403a874f002e00f420d82390112110402985ab03b613d413184b5018d014e001803d002e106c36e80cf064201465f28c00801b11c403a817d0dfe003411386a102ae0b540d980b9013d010619085410a06168c61c82c50d8a1b1c324845b08ba286c158840104ee1f52009c0030026289c3aa403d987e2eba00bcc3117d9004e00380ef0006004c79080411b86014400b803d17a22fac5be8a011086032c55c40519b8616ac0ed82630266118c74c80a0808301045f58bad16fa1c0c3808a01181a003c5ff40418dba3c840208c0f1762028c5c0871f1f5d010636e8f210882144402080510a821564741839d1cf901067908bed175e2dfc4228c0108f2037c7a54013802a001c00180130b56076c6e18263083e005c0a7803d01ae2faa00bc003181e2fbc1688bb113ce167400b403d80061d440a789e7008200f45cf40418ea216640cf84211e262fa2009c46d0006144436e807918ca004c4fd8bad181a2ffc0668c048027004c44b84110a9e1b742888cfb0b661abc749805117161d4406d804080a32f9c5d48479007901062a08b8b1cf238cc1fe85251755004e2928c08800f000c15088e100060054009801b05d63d0c1788469077201040ed8d710f6a001c0f580dd0e1e221c222818d00e501062348511008209747a9809b0bee221a020c44509fa3d8c344402393ea1eb41528bec8037203460540138082000c09480ad0026006c7e082c10046279c78086b50a76276423280a880472fb45d78023071d006e1e08129088e144436e80511cfa06f440640138006005415080ad0252111c020813d042601d42388859157e065c00d81010a9e0a4428886dd011e019c009853c8083010400180ad006a000c4f3880d039e21a435c83ed014a14bc11b404180820054109841901ba110c001827d0e1e019426381db1c2608ac0e98f570c6603b44934041802a10e4001804113ce2034785879d058e02b435b835b01c5010600a84390006014c245801f0169009e61980ab0856058a00acf5b004e0052005c59d084232f435b835b13ce0c8465b85410016135a013c0270d3a3d6c001874d1eb6010400180868083009c0708f4308d20102071c59901c60a940c889fc81c71ee46cd87b681c33d6c001880d000614c40b940df87861b14363825508b60f94498883081b70e941cf832b05fe083206cc4671055034e00182c1052605a2013c027000625ba009c2a50025034657f82a313d501663f588690d720fb405f8a6d00b102fe15180b302c62bfa013c941000625b401380bf12e614ac60440bf9eb610c40e889e710d21abc74980030776158429d896b12be14ac5e740598cd627aa013c027000623c2013c0bf00b2076c28780271ae1016605f8f5b0e3e036406989e7086216cc35c800301b601640c0836501a1036e06d800313ce16cc3588255129235bc3f28b6112aa14ac5d540ad815a281206dc4631d460df41b4820c81a7279c218871f0b661abc337800301a6036a06cc6c101b1005600a899681b33d6c4f384310e3e16cc357866f0006036406dcbe518661d4467586b505c62bc47988afe81b33d6c38f843101a7279c0018d37002e3cdc4ec866505e1005e2d986b101ee034c3a8801681a72ec44238abd0db62f5205fc0bf000623cc7ad80bf01a6035e0ed89e708621d5c2d986af1d26000c606840d1759034e05f8f5b13ce10c43ab85b30d6e0d6c0018c0d17fe2eb46cd8c04819b168c6f986c91b35032e059862b0c31014e23080530f7903164e78ae4807b))) (q (q (ReplayFast.packedGroup 6 0x1c030405d8b260d2419e8d77062a0e1c1b8822718e6086c03080ef00b9036e61b8d23067a34b206cc593016a3f9206bc1ab13690356265863481a726540e140c18aa6017a04ec2f1018101e606985950aee15cc0018017018a0144783839d11ea146c03c84f10139034e1ce800301a6079c0ca81e30732369a069c39d0aee15cc0f9839904c903462c985950141033e2c98595005a2c64187803a819b126408a40cb86960d0c62540c991f634b2063c8d10401025e2ca805080fb165403e8595004e11e404b40c58b2a019e0038067105d030e2ca8e8a818300b405fc52d00bd02ee02888fa817311dc1e2847e816b10ac05a40b787160a640ff40b588622d42058c5770a0d024e049865c815f024c1c040ad81260eda055c09304f502a60498f0e814f303c4228bed05662aea052c00100a1028e0018299113101e60f980791da20cc40324079800207cc768869d00060bc40b7827500f2166c03285010b661ae41f683b3092d0286016830d1631024e00180a30142024c15186e100121b5a051c093053a028605080010006024c09c86e905321b92050c0a10dc6002436c40a18126000c14c86e6813f002400340938e0e149c385400f994e155c65a4007800e0a5c14f800e800f024c1528006812703bc033800e805b00b40498a02813b004c020409b800629d2032c065000622ec450829d1209025e00188f88127000c676406380c62852047c0030e5d02260018748810f000c45e40838006284a032c00100ca241203ec0030ecd01e6001827e80e70b2407e407186e2085201bc037133101ae0018a7e8037006c1d4819a803731bc2318c510419001e0018006801f03bc007806b003501be077800f0037000400d406b8012266a033c0030272244200dc0030e36006a00ac00303bd003e00a800e80cb000c13940638026280202fc0030a850166001875302721d2a029ccb3196216f2028c003027207f2025cc3b142901060858c00807b000c1bf40158012005201dc00302ed00de40080b314a500be0018910805b000c5f040278006040c4f28f3d14b9008e08883eb1799007e0018a288037228c669888a802f000c3cf401580060752009c0030271001600f8139000a1d445d8400f80061d02005c0031289001e53f852714e900163a880d48007001400380030b6e06e2001c007000a095c2ca800b1aaa000c3e88c1500f9002e00382350009000e0028009000600040054007800a002400180071dca02ac4f388df11ee08fc47a4007800a095c003868d0012000c005c8f5116e1ca2003c001000b0014001800b0006001457d8f37000a000c0058015000a001c1758ed1017601ac2b083bb19fa00bc6a2400b8ca623d2003c347000b000c00280070026002c7a182a1023a28ba005c00700260014001801713ce003c15087eb042e0c0c0058c3308560dec05f8d30801f005c4f3800700260014001869d05d60c0c05682c10f1e003a00bc00700260014001801705420dec0cc401780061a741788d3706061ef40b782d716fe10b40df4013802e004c4f38007000a0054001801b054230c476d80c3010610c40058be514ee22941d783090d621adc35c825506460fb41f383591e4a02ac02589388037005c00989e7000e001400182eb1e6e0b0401180ad02ba1ad463784770c161ea415289ea802f005c0098003002a001c00282a101862f943f58c3113ce10c445286b10d7209541f6801b14ee32bc78289ad08e618f400583091f65006e0018007002e004c4f38015000a0a840618be5186210c445286b907da1abc74987eb0b5a0bf4619800b00b2118c43684730b823d745874017802a001c0028ed11a6e04ec5e540138026001c00280150006005c15080831a89005e00182eb017601d40cc4013800621140098d450006001c00a80050542030c6008bed162605d450182fd0016041c3b480b3001a2f4c2318875180e11cc34b400d801a19aa009c015000a000c17882eb1a6e05bc1608abb1406211400982fd16fe02cc0314013908a0b040b7802d0f79001e0a789e7000e004c7a1800500061d3421e82171db605fc068800b004e0462009c14f13ce004c002800700061d344ee843d0192017c5f280d9001630cc2a0842b196e04b45554013800e000c34e801b0026005c4f380030d3a001405682eb06061c3c16080dd07721e3c7df8c968027001400380150d3a0c0c05782eb05aa0bc40b782c10006280c42280631575001e47080050026017c325814f002a000c0838037000e277461883b3000630c423889e71866390c239847710ea0342003c05f131e001a01bc14f000600dc51389dc806f0014009805f0c96000c083898f006e2fac5008c0d15722df442180cb03a22f4201bc003000a004c02f864b020e263c29282330fea30245f48ab716f6032c0e88bce8027053c00180131019005e07f838a8027000c2928af90f71003676e8ed6800f084442c4005800e003400289e70006004c01e80170ed229dc210874d10d21ac435782551d2619bc7a080c50b26119c21f80a7115606740688ef31e6214ec53e8050802f00140018007002600f400684210b3a279c01d876b00a214ec190876910d21adc1ad84d7039a0a2a009c007001a00144f380030d3a0bac056879d05821084007cf01077a359a006c00513ce000c006803d002e003c53b87690b3a) (ReplayFast.packedGroup 6 0xae062859500261a740168711017d006600985950b26031434e8b19000a005c02780d10b76006468282e70e1a327c41980298752129a00cc0190009008600280c50b2a005c02785931632034418a860f18e2008468280199d6622a400c4021800a03142ca8017009e164c173870d1032327c0a08bdb19d1004e2c980130e8e1102009c5730b2615e400984051e41004e2ca8021002600ec0164021818a0014014804f0006008401d80390056030c10e8d2c807700141ce82f1075222a46d68cab19aa0e9c02183fd1b1500e600280c50052013c2c9859501a200b46bd852d062a0c6c242805f00ea0e1c6c588030aca32ac37e804306420102010c0c5000a00a402785770ae6164c2ca8c7d011600e4113873b006236bc6a5804704560084068802d1af613fc2e484f50081008610982df04820ea4010862e8073000c0028595005634b410d8915018609bc17888a9195500ae00285930b2a1cec0158daf063635ec1a1839d1b3d00a600285930b2a18242d88051044e23b40644007800a164c7f140058052001c2b083a9000900a61cd8004803b133c02040199af6327c20a8104800b006406e801d0032001c00280291b5a0e646c6859308820ccc1df83151af900a6002801d00320cf41cc8d8c800b007400c8039000a0e6419e8cca800b00e4062801d0032001c2c9800519aa00a42208333077e0c5466440398032001c00283f907fa031401483991b1500a62c98441075a16ec2c985950af20efc34e84a3062a033c01d8b19005a35dc68282db073e0b9c285820d0ccd001600c80290aee15cc2bd8579000600141cb8394805300a434e80c480531654013401d8b7615cc2c985950af2314c6168029189e10241fc801d1e42129c0c180268053006401480070b2611041df84a3062a310417880ce8053037400c401d8b26221a00cc019000e15841d38c2d19a20ce46654019800e00e42b0803f074e012c02680290b261654062801918a6313c00e8c44803303142b28561074e143c2c9859500320ce46cf8da1003b11041fe869d004d006600185931b1a362c0b58441003a35040f183a3003226aa026cd771af20ce4620404b800e158401f83a70b261654183816d088a110434e80a0807f001c2f385608073165401c805111e900e604b81f8805316ec2b985930af2104425284091e4100962c9810507ee3c82010ccd51b5a05ac0544007807200a40f68593000e00846208127062a017462585bb0b2a321401f801905ee0be40158c45072214e419a8601189e30a4062804307ee11040668c2d07fa314a010c05d000e312c2c98595065a0d0c6228c570a22138462d85570006007c18681391721001e014805d0096351c11580211af2032c6d28511098e35e4012808d0b2a001c02685df1e52074c1418cd080430174014804b1a8e02342dd85930b2a0c5409380651b0e0cfc6d28511098e0184642803f00320be401583910a72087c2a58d5f194e08c40e5802080cb164c014803905ee32140f6404b8052164c1a28339009634f46a08315090a1fdc1d3837118d234646a9822f0aae213a025c339069e0d1402e85930b2a018444a8511098e019450e8d7b000603142708d810aae017c00f8f370d3a0bc409c8eaf0096327a032c5bb0b26165418a8127190a00fc3fb801905f200ac1c88539043e001c4018d59194208c40e5806880c300e401481ec8073019402e803900c201e44c1851b1b4901e628d889480c3019402e80608073019402e803900c3312c2ad851b18ad00e6032805d1306037c28d8da500c20d142428d7e8053165401480390a2623bc37880791a66088c05d40798b2a06540694039807200a4042406380c608f402f40779e6e01da031c59501ae2c4a01cc003032a079c3b9802980ba164c2ca807901b600a403f8c571896139c27181e7188a316c1138c37065a155c0628c4100c6017c093803904de3cdc247407f8052084c06d805d0b2a01fc27384e303ce03840718da9045e001c41c82df0181038e2ca83391b2608bc2ab800710720b7c02f407f80ba01e46d280e31b6e13ac03f40e38aee15cc29d80e709dd00a603c805d01c600a427384eb1b4a36dc073c0e7112a34ca073c557045e164c1a28d7f062a12141b8884f190500a602e80e301b601e403f84e303ce03840148d93067236a2070c5b91a5100a62c9859501c2361c19980071af21e5c18a85df0bc20dc41f98f4d005231e418b8d970fae0bd41b185231abd03862ca80e081c7036c03c805d0b2a315c62584e303ce316c61b80e18aae007c009893e81bf017428d807e81b7037c03c805d09ce13ac6d280db1b6d037e03c805d01be138c03f40df8aee15cc75b40db8aae019203cc05d01b601e42aa855b1b5213ac19f8d8680f3036c02e859301960cfc1a88d871af217242758315090a00fc6d4837118f201e469440db80ba164c625855b01960cdc6208c45062a12142e484eb06e2309401f8c5b186e01e6117884e80bb017427d807903ea0b4a030cd330b2a089c05d405d80f2037c07085110a360174627806118820cbc1678c4480c330dc6278593062a0e1c11383b901b1017603c80df01c2146c28882cf0b26165406d805d00c1038662b8d331b5e0e6402e40df81be02762ca809c81bf164c1cd84a3088203761cc8a8880c3362c1998d7b062a0e1c1b88c7d0436)) (q (ReplayFast.packedGroup 6 0x2fdc640800b16b23b7c6628b8c8017002c008c00f0b6e00540038c21003a005c5fb801900362e3421380108033003c00c8057003601b200ec00f1a89006e0078024802b003c2da8005002a118c68f4019801e0024480401390a60acc035400f8006003a006c0031ee1001600280231626004c34e8026800b004c13480671eb600140038bed181e00645d78479001a2aec0118b13000629d403989ff014e047c365817d189a2f041f68b7f018e08645a6400580322ebc5f68013001a2aec6078005108a1b045bf86950592026a00cc00d000629d400d80a7000e00840018a7500360034053800711ea007408383d51576303c16485a517da008c5898b4d075e242c6ab803508e6006200ec3d507ee03bc006846115fa399c116867518aa02f40ce888d07063d6c0d982268037003455d8c0f14ea0b242d28bed002609440028edb000e2dfc05c8ee10d8a1924158851f180d004e0158a02801b006c009802b00462c4c34e8a03003a211400380231626303c5f6802516fe02cc178816f020e003200ec01d001600a200dcd450036053a009c013105d00a66078bed005216dc5a68cff000e099c76f8b7e8057002447a4029891a11cc23c88e3031e2eba013c26900cd00966798d4480470b7c01e80090059001600286788043001432c401f800a3a8200ec0051445005e0028e9a802b00142de4013813e01ba007c00f00f50046774800c801f0044007829914b100460078139000200440098015002e10c461740178272388409c829914d229041d7801708e611e423b8a57000e0f5405b801992060bac15c8c6f03b9005e2978e43140e007a00ac011001e04e400a80b51c42166400b801905e20bac0b782c10d3211dc00d8006803300040078139010614946c24017827230ba00ac1390022003c6178139000210c400a85990d82001c23b819f003e0bc45038664802b04e4710800e8027000409c8f37005d004600081390021003e09c8001001e21c2008c69d005d003e00080a5001e04e4502850d00ae0bac48b82c1191227f2007c4370862016434e8b4a800f27dc0018007001e04e4530400f801e002400181391ae5003e05180011101002e0028e0e800f0224003800911d1001e0008003001222ca002c007002600142c9800b0ac2004400780330b9200646d386dd1b220cd46d24011801603140038411000a16ec1a080d105e219844548025194d003e009800b0ac203142ca8d791b0200442ab869d00bd002e1cc80c5000e10442b985930af2003c00580d11fe20bc2007c005000e004c2bb85730b26003c018824709e2157c06a86dd008203ec6db400f800a3bf42c983150066003c0038013000a164c69a8d23067634cc00c81e90da61dac68c80b50039002e0628007002600142ca8d77067635fc00c80110d3a005c0f4850f1a7a002c2678d808023031400380050b261654012808706f2327a007c003018a001c00985930b2a0c542ea822701b21a743b5807b00c6030a003c013000a15dc2b98595001e36c400880211b5e1b742aa84ef09e2001c0188d7b1a5a130400f40118026003c6d8822f19aa00142a8855f0ac21cec696801103d2352c0628081009e3d5c3198ebb18fa17546bd80d105be1e3403b400f801e0054010839b0026369c2af80050b76164c2ca86dd1b6e336c6d28d91045e01142ab8095065a35fc18a812703620dc40118d1300a603c40af8099015a13340574021802a003c00c80131e9100660098018802b0e94007c0c5002600542af800f0ae600142bb8021022636bc36e839909dd0086009855f0139005606280050e7600440f4801301de013c01380151a6a34b465f8d2f1a3232441178eb3050605ac0108cf8804f15cc00285bb0af2043408882f1081236b4253807c802b0014007873b0022013c0f480150baa009c0898cd51b5a35ec6558d4b050605ac06882df0249009e00780050e76004402780150baa03bc0f4801305e203446c08d3d199235f464f8d05045e0a0c0b580218122024a00ac0050e76004401385110aa207a400985bb0b26005475982f102b6008418a85c90ed62a24220402180420344638402180260084117822b1aa50086427837100e2008200ac0050e76004401385110aa2004c6d88cd51b5a31f4117804502d6016a008c0050c12015477e8011044e16540018051011e228c47a88fb002a0dda013c005001e004c2bb857303d21fca007c013000a16542b0802700520fdc062811302220bc4021800f00bd009e01380130ac215cc2dd85770af615e46d88409094a36b46cf8d8b0aae120c1cf8394804f004c18f8a89004e369c0158db119aa36b46d783fd0992071a015c31f151200a600285bb0b2611144f48440804f0c7c0098561003300142b9851b03d202c2009c59500060314009869d005a04e400980c5003205fc2dd83a9073a12a200cc0130b2a164c062869d1632001400b804f0ae615e400c85c900523acc2058027082a362c66a83fd075236b2014c593018a1654009869d000616ec015870d006e00a42ca8593018a004c34e8b19052a034429d8411087a009c76486631d26170c50c402b8b260014062859500261a7400b804f00320c6c17981270a9617240108003163200b4068848d191a328404882e7009228e44da8819049e00ac208843d07e2009c64381ad035203940bd82cd0155) (ReplayFast.packedGroup 2 0x2149c00240018006002c000800d052a001c0048056800b003c002400d801e2c82005c00f14fd001e00789008003003c0058ac9002a001c610800117ee004c0078c21002a00046408bf7000e0034133801f1eaa2e32000c0010d3a019a005c00f002a001c61080111e86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26373 : (runProg 6 (evenMask 217) (s26373,get4 s26373 0) p26373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h36 h46 h54 h64 h75 h79 h88 h94 h100 h103 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s26373 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4964 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,(R Z5405 u114 114),Z1047,Z1047⟩,⟨Z2213,(R (R Z5855 u114 114) u124 124),Z2213,Z2213⟩,⟨Z3422,Z6977,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z305 7),(R Z5080 u20 20),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1347 28),(R (R Z5505 u117 117) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2420,Z6092,Z2420,Z2420⟩,⟨Z3758,Z7849,Z3758,Z3758⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5188 u20 20) u117 117) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u65 Z1701 65),(R Z5628 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z6314,Z2671,Z2671⟩,(R Z4681 u114 114)⟩,⟨⟨Z800,(R Z5310 u124 124),Z800,Z800⟩,⟨Z1954,(R (R Z5778 u114 114) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6626,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4853 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5010 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5425 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u36 Z2250 36),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3500,(R Z7207 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z421 65),(R Z5099 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1406 28),Z5539,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2495,Z6142,Z2495,Z2495⟩,Z3825⟩,⟨⟨Z609,(R Z5218 u117 117),Z609,Z609⟩,⟨(R u36 Z1773 36),(R (R Z5648 u117 117) u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u54 Z2729 54),Z6370,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4757 u20 20)⟩,⟨⟨(R u65 Z854 65),(R Z5339 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5798 u117 117),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3029 57),Z6678,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4873⟩⟩,⟨⟨⟨Z87,(R (R Z5043 u114 114) u117 117),Z87,Z87⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z5458 u114 114),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5998,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3583,Z7484,Z3583,Z3583⟩⟩,⟨⟨Z473,(R Z5138 u20 20),Z473,Z473⟩,⟨Z1553,Z5578,Z1553,Z1553⟩,⟨Z2576,(R Z6180 u75 75),Z2576,Z2576⟩,Z3880⟩,⟨⟨Z654,(R Z5264 u117 117),Z654,Z654⟩,⟨(R u36 Z1829 36),(R Z5732 u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2830,Z6422,Z2830,Z2830⟩,Z4786⟩,⟨⟨Z911,(R Z5367 u114 114),Z911,Z911⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5814 u124 124),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6744,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4895⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5062 u20 20),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5482 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),(R Z6036 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3696,Z7792,Z3696,Z3696⟩⟩,⟨⟨Z491,(R (R Z5161 u20 20) u117 117),Z491,Z491⟩,⟨(R u28 (R u24 Z1611 24) 28),Z5608,(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨Z2645,Z6240,Z2645,Z2645⟩,Z4255⟩,⟨⟨(R u7 Z713 7),(R Z5288 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1893 u39 39),Z5754,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R (R Z2928 u88 88) u118 118) u128 128),Z6476,(R (R (R Z2928 u88 88) u118 118) u128 128),(R (R (R Z2928 u88 88) u118 118) u128 128)⟩,(R Z4807 u114 114)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z5386 u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z2151,(R (R Z5834 u117 117) u127 127),Z2151,Z2151⟩,⟨Z3352,Z6864,Z3352,Z3352⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4971,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1071 u87 87) u117 117),Z5409,(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨(R Z2238 u75 75),(R (R (R Z5859 u114 114) u117 117) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3428,Z7032,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z5085 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5513,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R u103 Z2438 103),(R Z6104 u75 75),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3763⟩,⟨⟨(R u28 Z565 28),Z5197,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u36 Z1723 36),(R Z5634 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2678 36),Z6328,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4695 u117 117)⟩,⟨⟨(R Z807 u79 79),Z5317,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1965,(R Z5782 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z6636,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5019 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5433,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨Z3506,(R Z7266 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z436 u75 75),(R Z5112 u20 20),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5559,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2504 u128 128),Z6152,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3837⟩,⟨⟨Z623,Z5224,Z623,Z623⟩,⟨(R u103 Z1808 103),(R (R Z5652 u124 124) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6382,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R Z4762 u20 20) u114 114)⟩,⟨⟨Z873,Z5344,Z873,Z873⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5802 u114 114),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u121 Z3058 121),Z6686,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4877 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5047 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R Z5463 u127 127),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6008,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3591,Z7562,Z3591,Z3591⟩⟩,⟨⟨Z479,(R (R Z5144 u20 20) u117 117),Z479,Z479⟩,⟨Z1566,(R (R Z5582 u117 117) u124 124),Z1566,Z1566⟩,⟨Z2619,(R Z6202 u75 75),Z2619,Z2619⟩,Z3884⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5273 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u36 Z1833 36),(R (R Z5739 u114 114) u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2849 u39 39),Z6432,(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z4791⟩,⟨⟨(R Z915 u114 114),(R Z5372 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u57 Z2093 57),(R Z5819 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R Z6760 u75 75),Z3319,Z3319⟩,(R Z4901 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5066 u20 20),Z269,Z269⟩,⟨Z1288,(R Z5488 u114 114),Z1288,Z1288⟩,⟨(R u126 Z2388 126),Z6050,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3712,Z7808,Z3712,Z3712⟩⟩,⟨⟨Z515,(R (R Z5170 u20 20) u124 124),Z515,Z515⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5614,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2655,Z6262,Z2655,Z2655⟩,(R Z4347 u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z5296 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u103 Z1899 103),Z5758,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4812 u127 127)⟩,⟨⟨Z1006,Z5390,Z1006,Z1006⟩,⟨Z2175,(R (R Z5839 u114 114) u117 117),Z2175,Z2175⟩,⟨Z3372,Z6874,Z3372,Z3372⟩,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5413 u117 117) u124 124),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2242,(R Z5863 u117 117),Z2242,Z2242⟩,⟨Z3454,Z7078,Z3454,Z3454⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z5089 u20 20),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5517 u117 117),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6114,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3784⟩,⟨⟨Z587,(R Z5204 u117 117),Z587,Z587⟩,⟨Z1743,(R Z5640 u114 114),Z1743,Z1743⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6340,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5321 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u118 118),(R Z5786 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2964 121),Z6646,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5024,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R Z5437 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2259 36),Z5968,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3546,(R Z7288 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z456,(R Z5118 u20 20),Z456,Z456⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5564 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6162,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨Z635,Z5239,Z635,Z635⟩,⟨(R u36 Z1821 36),(R Z5715 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6392,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R (R Z4767 u20 20) u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z5348 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z2042 36),(R (R Z5806 u114 114) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u28 Z3091 28),Z6698,(R u28 Z3091 28),(R u28 Z3091 28)⟩,Z4886⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z5051 u117 117),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R u57 Z1242 57),(R Z5469 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6016,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z7614,Z3613,Z3613⟩⟩,⟨⟨Z483,(R Z5150 u20 20),Z483,Z483⟩,⟨Z1577,(R (R Z5586 u124 124) u127 127),Z1577,Z1577⟩,⟨Z2634,(R Z6214 u75 75),Z2634,Z2634⟩,Z4055⟩,⟨⟨Z689,Z5277,Z689,Z689⟩,⟨(R u36 Z1837 36),Z5744,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2878,Z6442,Z2878,Z2878⟩,Z4796⟩,⟨⟨(R Z940 u20 20),(R Z5378 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2117 121),(R Z5825 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6791,Z3323,Z3323⟩,(R Z4905 u20 20)⟩⟩,⟨⟨⟨Z291,(R Z5070 u20 20),Z291,Z291⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5495 u114 114) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6070,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3718,Z7823,Z3718,Z3718⟩⟩,⟨⟨Z547,(R (R (R Z5179 u20 20) u114 114) u117 117),Z547,Z547⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5619 u114 114),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2661,Z6280,Z2661,Z2661⟩,(R Z4453 u117 117)⟩,⟨⟨Z770,(R (R Z5301 u114 114) u124 124),Z770,Z770⟩,⟨Z1924,(R Z5768 u114 114),Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6592,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4831⟩,⟨⟨(R Z1020 u92 92),(R Z5395 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2186,Z5844,Z2186,Z2186⟩,⟨Z3382,Z6880,Z3382,Z3382⟩,(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4989 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u54 Z1083 54),(R (R Z5417 u124 124) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2246,(R Z5867 u127 127),Z2246,Z2246⟩,⟨Z3472,Z7168,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z389 1),(R Z5094 u20 20),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1398 28),Z5532,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2487,Z6122,Z2487,Z2487⟩,Z3817⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z5208,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5644,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2717 u100 100) u124 124),Z6350,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,(R Z4751 u20 20)⟩,⟨⟨(R u65 Z847 65),(R Z5325 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5793,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u57 Z3019 57),Z6656,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5031,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5441 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z5976,Z2269,Z2269⟩,⟨Z3564,Z7393,Z3564,Z3564⟩⟩,⟨⟨Z467,(R (R Z5123 u20 20) u117 117),Z467,Z467⟩,⟨Z1487,(R Z5574 u114 114),Z1487,Z1487⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6172 u75 75),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3863⟩,⟨⟨(R Z650 u69 69),(R Z5246 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u36 Z1825 36),(R Z5724 u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u54 Z2795 54),Z6404,(R u54 Z2795 54),(R u54 Z2795 54)⟩,(R Z4780 u117 117)⟩,⟨⟨Z901,Z5363,Z901,Z901⟩,⟨(R u103 Z2058 103),(R Z5810 u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z3198 126),Z6712,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4890 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z5055 u127 127),(R (R (R Z192 u67 67) u72 72) u100 100),(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1268 121),Z5476,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2344,Z6024,Z2344,Z2344⟩,⟨Z3656,Z7669,Z3656,Z3656⟩⟩,⟨⟨Z487,(R (R Z5156 u20 20) u127 127),Z487,Z487⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5602 u114 114),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2640,(R Z6224 u75 75),Z2640,Z2640⟩,(R Z4139 u20 20)⟩,⟨⟨(R Z703 u94 94),(R Z5283 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1844 36),(R (R Z5748 u117 117) u124 124),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u54 (R u24 Z2894 24) 54),Z6466,(R u54 (R u24 Z2894 24) 54),(R u54 (R u24 Z2894 24) 54)⟩,Z4802⟩,⟨⟨Z947,Z5382,Z947,Z947⟩,⟨(R u121 Z2125 121),Z5829,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,Z6856,Z3333,Z3333⟩,(R (R Z4917 u20 20) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5075 u20 20),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1339 u94 94),(R Z5499 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2407,Z6082,Z2407,Z2407⟩,⟨Z3735,Z7832,Z3735,Z3735⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z5183 u20 20) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1692 65),(R Z5623 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6294,Z2665,Z2665⟩,(R Z4545 u124 124)⟩,⟨⟨Z779,(R Z5305 u124 124),Z779,Z779⟩,⟨Z1931,(R Z5774 u114 114),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6610,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4835⟩,⟨⟨Z1032,(R Z5401 u124 124),Z1032,Z1032⟩,⟨Z2196,(R Z5850 u124 124),Z2196,Z2196⟩,⟨Z3388,Z6928,Z3388,Z3388⟩,Z4955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4965 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R (R Z5406 u114 114) u124 124),Z1049,Z1049⟩,⟨Z2232,(R (R Z5856 u114 114) u127 127),Z2232,Z2232⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z308 7),(R Z5081 u20 20),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1349 28),(R Z5506 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2428,Z6094,Z2428,Z2428⟩,⟨Z3759,Z7851,Z3759,Z3759⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5189 u20 20) u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1703 65),(R Z5630 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2672 36),Z6316,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4683 u114 114)⟩,⟨⟨Z803,(R Z5311 u127 127),Z803,Z803⟩,⟨Z1957,(R Z5779 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6628,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5015 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z5427 u117 117),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u36 Z2251 36),(R (R Z5872 u124 124) u127 127),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3501,(R Z7223 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5100 u20 20) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1407 28),(R Z5540 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2498,Z6144,Z2498,Z2498⟩,Z3830⟩,⟨⟨Z615,(R Z5220 u124 124),Z615,Z615⟩,⟨(R Z1791 u39 39),(R (R Z5649 u117 117) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2735,Z6374,Z2735,Z2735⟩,(R Z4758 u20 20)⟩,⟨⟨(R u65 Z856 65),Z5341,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5799,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3030 57),Z6680,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5044 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5460 u117 117),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R Z2291 u124 124),Z6000,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3585,Z7493,Z3585,Z3585⟩⟩,⟨⟨Z476,(R Z5139 u20 20),Z476,Z476⟩,⟨Z1554,(R Z5579 u124 124),Z1554,Z1554⟩,⟨(R u54 Z2579 54),(R Z6184 u75 75),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3881⟩,⟨⟨Z657,(R Z5267 u127 127),Z657,Z657⟩,⟨(R u36 Z1830 36),Z5735,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2836,Z6424,Z2836,Z2836⟩,Z4788⟩,⟨⟨(R Z912 u114 114),(R Z5369 u117 117),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u57 Z2086 57),(R Z5815 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6749 u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4897 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5063 u20 20),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5484 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6040,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3707,Z7798,Z3707,Z3707⟩⟩,⟨⟨Z492,(R (R Z5163 u20 20) u124 124),Z492,Z492⟩,⟨(R u28 Z1612 28),Z5610,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2646,Z6244,Z2646,Z2646⟩,Z4263⟩,⟨⟨(R u7 Z716 7),Z5289,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1894 u39 39),(R Z5755 u114 114),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2929 u88 88) u128 128),Z6480,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩,(R Z4809 u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5387,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5836 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,Z6865,Z3353,Z3353⟩,(R Z4931 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4975 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5410 u124 124),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2239 u75 75),(R (R Z5860 u114 114) u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3443,(R Z7038 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z5086 u20 20) u124 124),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R Z1389 u92 92),Z5514,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6108,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3776⟩,⟨⟨(R u28 Z566 28),Z5200,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u36 Z1724 36),(R Z5636 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2680 36),Z6330,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5318,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1968,(R Z5783 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z6638,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5020 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5434,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u36 Z2256 36),Z5960,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3517,(R Z7267 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z440,(R (R Z5114 u20 20) u127 127),Z440,Z440⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5561,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R Z2505 u128 128),Z6154,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3840⟩,⟨⟨Z625,Z5227,Z625,Z625⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5711 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6384,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4764 u20 20) u117 117)⟩,⟨⟨Z882,Z5345,Z882,Z882⟩,⟨(R u103 Z2024 103),(R (R Z5803 u114 114) u117 117),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z3059 121),Z6688,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4882 u127 127)⟩⟩,⟨⟨⟨Z141,Z5048,Z141,Z141⟩,⟨(R u24 (R Z1208 u20 20) 24),Z5464,(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2295,Z6010,Z2295,Z2295⟩,⟨Z3593,Z7601,Z3593,Z3593⟩⟩,⟨⟨Z480,(R Z5145 u20 20),Z480,Z480⟩,⟨Z1568,(R (R Z5583 u117 117) u127 127),Z1568,Z1568⟩,⟨Z2620,(R Z6206 u75 75),Z2620,Z2620⟩,Z3885⟩,⟨⟨Z679,Z5274,Z679,Z679⟩,⟨(R u36 Z1834 36),(R Z5740 u114 114),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2850 u39 39),Z6434,(R Z2850 u39 39),(R Z2850 u39 39)⟩,(R Z4793 u114 114)⟩,⟨⟨(R Z916 u114 114),Z5373,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u57 Z2095 57),Z5820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z6767,Z3320,Z3320⟩,(R Z4902 u127 127)⟩⟩,⟨⟨⟨Z270,(R (R Z5067 u20 20) u114 114),Z270,Z270⟩,⟨(R u28 Z1290 28),(R Z5490 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2390 126),Z6052,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3713,Z7810,Z3713,Z3713⟩⟩,⟨⟨Z517,(R (R Z5174 u20 20) u117 117),Z517,Z517⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5615 u124 124),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2658,Z6268,Z2658,Z2658⟩,Z4393⟩,⟨⟨(R u7 Z723 7),(R Z5298 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z5759 u124 124),Z1902,Z1902⟩,⟨(R u57 Z2941 57),Z6576,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4822 u117 117)⟩,⟨⟨Z1012,(R Z5391 u114 114),Z1012,Z1012⟩,⟨Z2177,(R Z5840 u114 114),Z2177,Z2177⟩,⟨Z3373,Z6876,Z3373,Z3373⟩,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4985 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5414 u117 117) u127 127),Z1076,Z1076⟩,⟨Z2243,(R (R Z5864 u117 117) u124 124),Z2243,Z2243⟩,⟨Z3456,Z7103,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z343 7),(R Z5091 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1393 u75 75),Z5518,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6116,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3786⟩,⟨⟨Z590,Z5205,Z590,Z590⟩,⟨Z1756,(R (R Z5641 u114 114) u124 124),Z1756,Z1756⟩,⟨(R (R Z2714 u114 114) u124 124),Z6342,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,Z4748⟩,⟨⟨(R u1 Z823 1),Z5322,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),(R Z5787 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6650,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4865⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5025 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5438,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2260 36),Z5970,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3547,(R Z7292 u75 75),Z3547,Z3547⟩⟩,⟨⟨Z459,(R Z5119 u20 20),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5565 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6164,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5241 u114 114),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u36 Z1822 36),Z5718,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6394,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4773⟩,⟨⟨Z891,Z5349,Z891,Z891⟩,⟨(R u36 Z2047 36),(R Z5807 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6700,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4887 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5052 u117 117) u124 124),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1248 57),(R Z5471 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩,⟨⟨Z484,(R (R Z5151 u20 20) u114 114),Z484,Z484⟩,⟨Z1579,Z5598,Z1579,Z1579⟩,⟨Z2635,(R Z6216 u75 75),Z2635,Z2635⟩,(R Z4121 u20 20)⟩,⟨⟨Z691,Z5278,Z691,Z691⟩,⟨(R u36 Z1838 36),(R Z5745 u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u54 (R u24 Z2882 24) 54),Z6446,(R u54 (R u24 Z2882 24) 54),(R u54 (R u24 Z2882 24) 54)⟩,(R Z4797 u124 124)⟩,⟨⟨(R Z942 u20 20),Z5379,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2119 121),(R (R Z5826 u114 114) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z6814,Z3325,Z3325⟩,(R Z4908 u20 20)⟩⟩,⟨⟨⟨Z292,(R (R Z5071 u20 20) u124 124),Z292,Z292⟩,⟨Z1322,(R Z5496 u114 114),Z1322,Z1322⟩,⟨Z2401,Z6074,Z2401,Z2401⟩,⟨Z3719,Z7825,Z3719,Z3719⟩⟩,⟨⟨Z548,(R (R Z5180 u20 20) u114 114),Z548,Z548⟩,⟨Z1659,Z5620,Z1659,Z1659⟩,⟨Z2662,Z6284,Z2662,Z2662⟩,Z4457⟩,⟨⟨Z771,(R (R Z5302 u114 114) u127 127),Z771,Z771⟩,⟨Z1925,(R Z5770 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6596,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4832 u114 114)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z5396 u127 127),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2187,(R Z5845 u124 124),Z2187,Z2187⟩,⟨Z3384,(R Z6909 u75 75),Z3384,Z3384⟩,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4990 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u24 Z1088 24),Z5418,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u36 Z2247 36),(R (R Z5868 u124 124) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3488,(R Z7193 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z392 1),(R Z5095 u20 20),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1400 28),Z5533,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2489,Z6124,Z2489,Z2489⟩,Z3818⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5209,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5645 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6352,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R Z4752 u20 20)⟩,⟨⟨(R u65 Z849 65),(R Z5326 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5794 u124 124),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u57 Z3020 57),Z6664,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4869⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5037,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5442 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2272,Z5980,Z2272,Z2272⟩,⟨Z3569,Z7457,Z3569,Z3569⟩⟩,⟨⟨Z469,(R Z5124 u20 20),Z469,Z469⟩,⟨(R Z1495 u94 94),(R (R Z5575 u114 114) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u54 Z2561 54),(R Z6174 u75 75),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3866⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5258,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u36 Z1826 36),(R Z5726 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2825,Z6416,Z2825,Z2825⟩,Z4781⟩,⟨⟨Z902,Z5364,Z902,Z902⟩,⟨(R u103 Z2059 103),(R Z5811 u117 117),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u126 Z3205 126),Z6727,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4891 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5057 u20 20),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5477 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,Z6026,Z2346,Z2346⟩,⟨Z3661,Z7682,Z3661,Z3661⟩⟩,⟨⟨Z488,(R Z5157 u20 20),Z488,Z488⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5604 u117 117),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2642,(R Z6226 u75 75),Z2642,Z2642⟩,(R (R Z4173 u20 20) u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z5284 u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,(R Z5750 u124 124),Z1871,Z1871⟩,⟨(R u24 Z2897 24),Z6468,(R u24 Z2897 24),(R u24 Z2897 24)⟩,Z4803⟩,⟨⟨Z952,Z5383,Z952,Z952⟩,⟨(R u121 Z2126 121),(R Z5831 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩,Z4923⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5077 u20 20),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5501 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2411,Z6084,Z2411,Z2411⟩,⟨Z3737,Z7843,Z3737,Z3737⟩⟩,⟨⟨(R u28 Z554 28),(R Z5184 u20 20),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1694 65),(R Z5624 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6296,Z2666,Z2666⟩,(R Z4547 u124 124)⟩,⟨⟨Z783,(R Z5307 u117 117),Z783,Z783⟩,⟨(R u54 Z1934 54),(R (R Z5775 u114 114) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2953 121),Z6614,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4836 u124 124)⟩,⟨⟨Z1038,(R Z5402 u127 127),Z1038,Z1038⟩,⟨Z2198,(R Z5851 u127 127),Z2198,Z2198⟩,⟨Z3390,Z6955,Z3390,Z3390⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4966,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1054,(R (R Z5407 u114 114) u127 127),Z1054,Z1054⟩,⟨Z2236,(R (R Z5857 u114 114) u117 117),Z2236,Z2236⟩,⟨Z3425,Z6980,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5082 u20 20) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5508 u124 124) u127 127),Z1358,Z1358⟩,⟨(R u103 Z2429 103),Z6100,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3760⟩,⟨⟨(R u28 Z562 28),(R (R Z5190 u20 20) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1706,(R Z5631 u127 127),Z1706,Z1706⟩,⟨(R u36 Z2674 36),Z6318,(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R (R Z4685 u114 114) u124 124)⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z5314,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1961,Z5780,Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6632,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4856⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5017 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5429 u124 124),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2252,Z5954,Z2252,Z2252⟩,⟨Z3503,(R Z7234 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z430 65),(R Z5110 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1410 28),(R Z5549 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2501 u128 128),Z6148,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3833⟩,⟨⟨Z620,(R Z5221 u127 127),Z620,Z620⟩,⟨(R u103 Z1802 103),(R Z5650 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6376,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R Z4759 u20 20)⟩,⟨⟨Z859,Z5342,Z859,Z859⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5800 u124 124),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3031 57),Z6682,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5045 u114 114) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u24 (R Z1205 u20 20) 24),Z5461,(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6002,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3586,Z7508,Z3586,Z3586⟩⟩,⟨⟨Z477,(R Z5141 u20 20),Z477,Z477⟩,⟨Z1557,(R Z5580 u127 127),Z1557,Z1557⟩,⟨(R Z2584 u58 58),(R Z6188 u75 75),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3882⟩,⟨⟨Z663,Z5270,Z663,Z663⟩,⟨(R u36 Z1831 36),(R Z5736 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2843,Z6428,Z2843,Z2843⟩,Z4789⟩,⟨⟨(R Z913 u114 114),Z5370,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u57 Z2089 57),(R (R Z5816 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6752 u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4898 u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5064 u20 20),Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z5486 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),Z6044,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3708,Z7799,Z3708,Z3708⟩⟩,⟨⟨Z509,(R (R Z5164 u20 20) u127 127),Z509,Z509⟩,⟨(R u24 Z1614 24),(R Z5611 u114 114),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2647,Z6248,Z2647,Z2647⟩,(R Z4291 u114 114)⟩,⟨⟨(R u7 Z719 7),(R Z5290 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1897 u39 39),Z5756,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6484,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩,Z4810⟩,⟨⟨Z999,(R Z5388 u124 124),Z999,Z999⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5837 u124 124) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3355,Z6867,Z3355,Z3355⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4978 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5411 u127 127),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2240 u75 75),(R (R Z5861 u114 114) u127 127),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3451,(R Z7045 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z5087 u20 20) u127 127),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5515 u114 114),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2454,Z6110,Z2454,Z2454⟩,Z3780⟩,⟨⟨Z583,(R Z5202 u114 114),Z583,Z583⟩,⟨(R u36 Z1726 36),(R Z5638 u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2683 36),Z6332,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4736⟩,⟨⟨Z811,Z5319,Z811,Z811⟩,⟨(R Z1971 u118 118),(R (R Z5784 u117 117) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z6642,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5022,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z5435,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u36 Z2257 36),(R Z5962 u75 75),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3519,(R Z7270 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z452,(R Z5116 u20 20),Z452,Z452⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5562 u117 117),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R Z2506 u128 128),Z6156,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3854⟩,⟨⟨Z631,Z5228,Z631,Z631⟩,⟨(R u36 Z1819 36),Z5712,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6386,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R Z4765 u20 20)⟩,⟨⟨Z884,(R Z5346 u114 114),Z884,Z884⟩,⟨Z2030,(R Z5804 u114 114),Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z6690,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4883 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5049 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,Z5466,Z1235,Z1235⟩,⟨Z2310,Z6012,Z2310,Z2310⟩,⟨Z3596,Z7608,Z3596,Z3596⟩⟩,⟨⟨Z481,(R (R Z5146 u20 20) u124 124),Z481,Z481⟩,⟨Z1569,(R Z5584 u124 124),Z1569,Z1569⟩,⟨Z2623,(R Z6208 u75 75),Z2623,Z2623⟩,Z3991⟩,⟨⟨Z680,(R Z5275 u124 124),Z680,Z680⟩,⟨(R u36 Z1835 36),(R (R Z5741 u114 114) u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u103 Z2857 103),Z6436,(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z4794⟩,⟨⟨Z917,Z5375,Z917,Z917⟩,⟨(R u121 Z2112 121),(R Z5821 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,Z6784,Z3321,Z3321⟩,(R (R Z4903 u124 124) u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5068 u20 20),Z271,Z271⟩,⟨(R u28 Z1291 28),(R Z5492 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),Z6056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3715,Z7812,Z3715,Z3715⟩⟩,⟨⟨Z519,(R (R Z5176 u20 20) u124 124),Z519,Z519⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5616 u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2659,Z6272,Z2659,Z2659⟩,(R Z4445 u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R Z5299 u114 114) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u103 Z1908 103),(R Z5760 u127 127),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u57 Z2945 57),Z6580,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4827⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5393 u117 117),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2183,(R (R Z5841 u114 114) u124 124),Z2183,Z2183⟩,⟨Z3375,Z6878,Z3375,Z3375⟩,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4987 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1077 24),(R Z5415 u124 124),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u36 Z2244 36),(R (R Z5865 u117 117) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3458,Z7166,Z3458,Z3458⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z5092 u20 20),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u28 Z1395 28),(R Z5519 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2479 u64 64),Z6118,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3787⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R Z5206 u124 124),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5642 u114 114) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6344,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R Z4749 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5323 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1976 u118 118),(R (R Z5788 u124 124) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6652,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5027 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z5439 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z5972,Z2261,Z2261⟩,⟨Z3550,Z7339,Z3550,Z3550⟩⟩,⟨⟨Z460,(R Z5120 u20 20),Z460,Z460⟩,⟨Z1484,(R Z5572 u114 114),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6166,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5243 u117 117),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u36 Z1823 36),(R Z5719 u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6398,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4774⟩,⟨⟨Z892,(R Z5350 u124 124),Z892,Z892⟩,⟨(R u36 Z2048 36),Z5808,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6708,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5053 u117 117) u127 127),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1254 57),Z5474,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,Z6020,Z2334,Z2334⟩,⟨Z3645,Z7627,Z3645,Z3645⟩⟩,⟨⟨Z485,(R (R Z5153 u20 20) u117 117),Z485,Z485⟩,⟨Z1580,Z5599,Z1580,Z1580⟩,⟨Z2637,(R Z6218 u75 75),Z2637,Z2637⟩,(R Z4123 u20 20)⟩,⟨⟨(R Z701 u94 94),(R Z5279 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1839 36),(R Z5746 u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u24 Z2885 24),Z6448,(R u24 Z2885 24),(R u24 Z2885 24)⟩,(R Z4798 u127 127)⟩,⟨⟨Z943,(R Z5380 u124 124),Z943,Z943⟩,⟨(R u121 Z2121 121),(R (R Z5827 u114 114) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,Z6825,Z3326,Z3326⟩,(R Z4912 u20 20)⟩⟩,⟨⟨⟨Z293,(R (R Z5072 u20 20) u127 127),Z293,Z293⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5497 u114 114) u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2402,Z6076,Z2402,Z2402⟩,⟨Z3722,Z7827,Z3722,Z3722⟩⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5181 u20 20) u114 114) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u1 Z1672 1),(R Z5621 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6288,Z2663,Z2663⟩,(R Z4461 u124 124)⟩,⟨⟨Z774,(R Z5303 u117 117),Z774,Z774⟩,⟨(R u54 Z1927 54),Z5771,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2950 121),Z6600,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4833⟩,⟨⟨(R (R Z1022 u88 88) u92 92),(R Z5397 u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2188,(R Z5847 u117 117),Z2188,Z2188⟩,⟨Z3385,(R Z6911 u75 75),Z3385,Z3385⟩,Z4952⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5006 u114 114),Z35,Z35⟩,⟨(R u54 (R u24 Z1089 24) 54),Z5420,(R u54 (R u24 Z1089 24) 54),(R u54 (R u24 Z1089 24) 54)⟩,⟨Z2248,(R (R Z5869 u117 117) u124 124),Z2248,Z2248⟩,⟨Z3489,(R Z7194 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5096 u20 20) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1401 28),Z5534,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2491,Z6136,Z2491,Z2491⟩,Z3823⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5211,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5646 u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u54 Z2722 54),Z6356,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4753 u20 20)⟩,⟨⟨(R u65 Z851 65),Z5332,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5795 u127 127),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u57 Z3021 57),Z6672,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4870 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5038 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1197 24),Z5456,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2275,Z5984,Z2275,Z2275⟩,⟨Z3570,Z7466,Z3570,Z3570⟩⟩,⟨⟨Z470,(R (R Z5125 u20 20) u124 124),Z470,Z470⟩,⟨(R Z1496 u94 94),(R (R Z5576 u114 114) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u54 Z2566 54),(R Z6176 u75 75),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3868⟩,⟨⟨Z652,Z5260,Z652,Z652⟩,⟨(R u36 Z1827 36),(R Z5730 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z6418,Z2826,Z2826⟩,(R Z4782 u124 124)⟩,⟨⟨Z904,Z5365,Z904,Z904⟩,⟨(R u103 Z2064 103),(R (R Z5812 u117 117) u124 124),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6731 u75 75),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,(R (R Z4892 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5058 u20 20),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5479 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨Z3663,Z7683,Z3663,Z3663⟩⟩,⟨⟨Z489,(R Z5158 u20 20),Z489,Z489⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5605,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2643,(R Z6232 u75 75),Z2643,Z2643⟩,Z4201⟩,⟨⟨(R u7 Z707 7),Z5285,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,(R Z5751 u127 127),Z1879,Z1879⟩,⟨Z2910,Z6472,Z2910,Z2910⟩,Z4804⟩,⟨⟨Z958,(R Z5384 u114 114),Z958,Z958⟩,⟨(R u121 Z2128 121),(R Z5832 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z6859,Z3341,Z3341⟩,Z4926⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5078 u20 20),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1341,(R Z5503 u117 117),Z1341,Z1341⟩,⟨Z2413,Z6086,Z2413,Z2413⟩,⟨Z3741,Z7844,Z3741,Z3741⟩⟩,⟨⟨Z555,(R (R Z5185 u20 20) u124 124),Z555,Z555⟩,⟨(R u65 Z1695 65),Z5625,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z6300,Z2668,Z2668⟩,Z4595⟩,⟨⟨Z796,(R (R Z5308 u117 117) u124 124),Z796,Z796⟩,⟨(R u54 Z1936 54),(R Z5776 u114 114),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2954 121),Z6618,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4837 u127 127)⟩,⟨⟨Z1044,(R Z5403 u114 114),Z1044,Z1044⟩,⟨Z2207,(R (R Z5852 u124 124) u127 127),Z2207,Z2207⟩,⟨Z3413,Z6957,Z3413,Z3413⟩,(R Z4960 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4968,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5408 u117 117),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2237 u75 75),(R (R (R Z5858 u114 114) u117 117) u124 124),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3427,Z7012,Z3427,Z3427⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5084 u20 20) u117 117),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1378,Z5512,Z1378,Z1378⟩,⟨(R u103 Z2432 103),(R Z6102 u75 75),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3762⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5192 u20 20) u124 124) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1712,(R Z5632 u114 114),Z1712,Z1712⟩,⟨Z2677,Z6324,Z2677,Z2677⟩,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5316,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1963,(R Z5781 u124 124),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6634,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5018,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5432,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u36 Z2253 36),Z5956,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3505,(R Z7261 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5111 u20 20) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1413 28),(R Z5553 u114 114),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2503 u128 128),Z6150,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3835⟩,⟨⟨Z621,Z5222,Z621,Z621⟩,⟨Z1805,(R Z5651 u127 127),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6380,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4761 u20 20)⟩,⟨⟨Z864,Z5343,Z864,Z864⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5801 u127 127),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3032 57),Z6684,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5046 u114 114) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1206 24),(R Z5462 u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6004,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3589,Z7510,Z3589,Z3589⟩⟩,⟨⟨Z478,(R (R Z5142 u20 20) u114 114),Z478,Z478⟩,⟨Z1560,(R Z5581 u117 117),Z1560,Z1560⟩,⟨Z2613,(R Z6200 u75 75),Z2613,Z2613⟩,Z3883⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5271 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1832 36),(R Z5737 u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2848 u39 39),Z6430,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4790⟩,⟨⟨(R Z914 u114 114),(R Z5371 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u57 Z2091 57),(R Z5817 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R Z6755 u75 75),Z3318,Z3318⟩,(R (R Z4899 u117 117) u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5065 u20 20),Z268,Z268⟩,⟨(R u121 Z1280 121),(R Z5487 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3710,Z7801,Z3710,Z3710⟩⟩,⟨⟨Z514,(R (R Z5168 u20 20) u117 117),Z514,Z514⟩,⟨(R u28 (R u24 Z1623 24) 28),(R Z5613 u117 117),(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,⟨Z2649,Z6260,Z2649,Z2649⟩,Z4319⟩,⟨⟨(R u7 Z720 7),(R Z5292 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z1898 103),(R Z5757 u117 117),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u57 Z2939 57),Z6488,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4811 u124 124)⟩,⟨⟨Z1000,(R Z5389 u127 127),Z1000,Z1000⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5838 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3357,Z6870,Z3357,Z3357⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5412 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2241 u75 75),(R (R (R Z5862 u114 114) u124 124) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3452,(R Z7049 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z341 7),(R Z5088 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5516,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2463,Z6112,Z2463,Z2463⟩,Z3782⟩,⟨⟨Z585,Z5203,Z585,Z585⟩,⟨Z1729,(R (R Z5639 u114 114) u117 117),Z1729,Z1729⟩,⟨Z2699,Z6334,Z2699,Z2699⟩,(R Z4745 u114 114)⟩,⟨⟨(R u1 Z814 1),Z5320,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1973 u118 118),(R (R Z5785 u117 117) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z6644,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4862 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5023 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z5436,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2258,(R Z5964 u75 75),Z2258,Z2258⟩,⟨Z3545,(R Z7278 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z453,(R Z5117 u20 20),Z453,Z453⟩,⟨Z1461,Z5563,Z1461,Z1461⟩,⟨Z2507,Z6160,Z2507,Z2507⟩,Z3858⟩,⟨⟨Z632,(R Z5231 u117 117),Z632,Z632⟩,⟨(R u36 Z1820 36),Z5714,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6390,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R (R Z4766 u20 20) u124 124)⟩,⟨⟨(R Z885 u20 20),Z5347,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z2041 36),(R (R Z5805 u114 114) u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6694,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩,(R Z4885 u117 117)⟩⟩,⟨⟨⟨Z181,(R Z5050 u127 127),Z181,Z181⟩,⟨(R u57 Z1239 57),(R Z5467 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6014,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z7610,Z3610,Z3610⟩⟩,⟨⟨Z482,(R Z5148 u20 20),Z482,Z482⟩,⟨Z1574,(R Z5585 u127 127),Z1574,Z1574⟩,⟨Z2632,(R Z6212 u75 75),Z2632,Z2632⟩,Z4053⟩,⟨⟨Z683,(R Z5276 u127 127),Z683,Z683⟩,⟨(R u36 Z1836 36),(R (R Z5742 u114 114) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6440,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4795 u117 117)⟩,⟨⟨(R Z938 u20 20),(R Z5376 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2115 121),(R (R Z5824 u114 114) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6789,Z3322,Z3322⟩,(R Z4904 u20 20)⟩⟩,⟨⟨⟨Z290,(R (R Z5069 u20 20) u117 117),Z290,Z290⟩,⟨(R u28 Z1302 28),(R Z5494 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3716,Z7813,Z3716,Z3716⟩⟩,⟨⟨Z546,(R (R Z5178 u20 20) u114 114),Z546,Z546⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5618,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2660,Z6276,Z2660,Z2660⟩,(R Z4447 u114 114)⟩,⟨⟨Z758,(R Z5300 u114 114),Z758,Z758⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5766 u124 124),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),Z6584,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4828⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5394,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2185,(R (R Z5842 u114 114) u127 127),Z2185,Z2185⟩,⟨Z3378,Z6879,Z3378,Z3378⟩,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4988,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1079 24),(R Z5416 u127 127),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2245,(R Z5866 u124 124),Z2245,Z2245⟩,⟨Z3469,Z7167,Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z5093 u20 20),Z387,Z387⟩,⟨(R u28 Z1397 28),(R Z5520 u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6120,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3789⟩,⟨⟨(R Z594 u75 75),(R Z5207 u127 127),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R Z1760 u100 100),(R Z5643 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6348,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,(R Z4750 u127 127)⟩,⟨⟨(R u65 Z843 65),Z5324,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5790 u114 114),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z3018,Z6654,Z3018,Z3018⟩,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5028 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5440,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2262 36),Z5974,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3563,Z7373,Z3563,Z3563⟩⟩,⟨⟨Z461,(R (R Z5121 u20 20) u114 114),Z461,Z461⟩,⟨Z1485,(R (R Z5573 u114 114) u117 117),Z1485,Z1485⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5245 u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u36 Z1824 36),(R Z5723 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6400,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4778 u114 114)⟩,⟨⟨Z895,(R Z5351 u127 127),Z895,Z895⟩,⟨(R Z2054 u39 39),(R Z5809 u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6710,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4889 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z5054 u124 124),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u121 Z1265 121),(R Z5475 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2342,Z6022,Z2342,Z2342⟩,⟨Z3653,Z7628,Z3653,Z3653⟩⟩,⟨⟨Z486,(R (R Z5155 u20 20) u124 124),Z486,Z486⟩,⟨(R (R Z1602 u79 79) u127 127),Z5600,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2638,(R Z6220 u75 75),Z2638,Z2638⟩,(R Z4131 u20 20)⟩,⟨⟨(R Z702 u94 94),(R Z5281 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1842 36),(R Z5747 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u24 Z2888 24),Z6460,(R u24 Z2888 24),(R u24 Z2888 24)⟩,Z4800⟩,⟨⟨Z945,(R Z5381 u127 127),Z945,Z945⟩,⟨(R u121 Z2123 121),(R Z5828 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,Z6852,Z3328,Z3328⟩,(R (R Z4915 u20 20) u114 114)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5073 u20 20),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5498 u114 114) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2404,Z6080,Z2404,Z2404⟩,⟨Z3733,Z7828,Z3733,Z3733⟩⟩,⟨⟨Z550,(R (R (R Z5182 u20 20) u114 114) u127 127),Z550,Z550⟩,⟨(R u65 Z1689 65),Z5622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z6292,Z2664,Z2664⟩,(R Z4463 u124 124)⟩,⟨⟨Z777,Z5304,Z777,Z777⟩,⟨Z1928,(R Z5772 u124 124),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6602,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4834 u117 117)⟩,⟨⟨Z1023,(R Z5399 u117 117),Z1023,Z1023⟩,⟨Z2189,(R (R Z5848 u117 117) u124 124),Z2189,Z2189⟩,⟨Z3386,(R Z6912 u75 75),Z3386,Z3386⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5007,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5423,Z1108,Z1108⟩,⟨Z2249,(R (R Z5870 u117 117) u127 127),Z2249,Z2249⟩,⟨Z3498,(R Z7198 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5098 u20 20) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1404 28),Z5535,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2493,Z6138,Z2493,Z2493⟩,Z3824⟩,⟨⟨Z599,(R Z5216 u114 114),Z599,Z599⟩,⟨Z1765,(R Z5647 u117 117),Z1765,Z1765⟩,⟨(R u54 Z2726 54),Z6368,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4755 u20 20)⟩,⟨⟨(R u65 Z853 65),(R Z5336 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5796 u114 114),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z3022 57),Z6674,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5040 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1198 24),Z5457,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2281,Z5996,Z2281,Z2281⟩,⟨Z3581,Z7472,Z3581,Z3581⟩⟩,⟨⟨Z472,(R (R Z5126 u20 20) u127 127),Z472,Z472⟩,⟨(R Z1498 u94 94),(R Z5577 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u54 Z2572 54),(R Z6178 u75 75),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3875⟩,⟨⟨Z653,(R Z5262 u114 114),Z653,Z653⟩,⟨(R u36 Z1828 36),(R Z5731 u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2827,Z6420,Z2827,Z2827⟩,Z4784⟩,⟨⟨Z907,Z5366,Z907,Z907⟩,⟨Z2070,(R (R Z5813 u117 117) u127 127),Z2070,Z2070⟩,⟨Z3231,Z6733,Z3231,Z3231⟩,(R (R Z4893 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5059 u20 20),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5480 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3689,Z7791,Z3689,Z3689⟩⟩,⟨⟨Z490,(R (R Z5159 u20 20) u114 114),Z490,Z490⟩,⟨Z1606,(R Z5606 u124 124),Z1606,Z1606⟩,⟨Z2644,Z6236,Z2644,Z2644⟩,Z4221⟩,⟨⟨(R u7 Z710 7),(R Z5286 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,(R (R Z5752 u124 124) u127 127),Z1888,Z1888⟩,⟨(R (R (R Z2926 u88 88) u118 118) u128 128),Z6474,(R (R (R Z2926 u88 88) u118 118) u128 128),(R (R (R Z2926 u88 88) u118 118) u128 128)⟩,Z4806⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5385,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2145,(R (R Z5833 u117 117) u124 124),Z2145,Z2145⟩,⟨Z3351,Z6861,Z3351,Z3351⟩,Z4928⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5079 u20 20),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1346 28),(R (R Z5504 u117 117) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2417,Z6088,Z2417,Z2417⟩,⟨Z3756,Z7845,Z3756,Z3756⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5187 u20 20) u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1700 65),(R Z5626 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2669 36),Z6304,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4675 u114 114)⟩,⟨⟨Z797,(R (R Z5309 u117 117) u127 127),Z797,Z797⟩,⟨Z1937,(R (R Z5777 u114 114) u124 124),Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z6622,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4852⟩,⟨⟨Z1046,(R (R Z5404 u114 114) u117 117),Z1046,Z1046⟩,⟨Z2210,(R Z5854 u114 114),Z2210,Z2210⟩,⟨Z3415,Z6974,Z3415,Z3415⟩,(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26373 ok26373)
