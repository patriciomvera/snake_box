import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053958870097805396) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 14227865684) (lf 11476983971) (lf 11476983971)) (node (lf 1053962173263995074) (lf 972868789043773462) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 679987)) (node (node (lf 385035) (lf 7527082315773431414812) (lf 385035) (lf 385035)) (node (lf 1053937981860438178) (lf 1026937271326900308) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916691) (lf 118761215098916) (lf 14295916691) (lf 14295916691)) (lf 3391773)) (node (node (lf 117110136283283) (lf 963862687287787560) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 7674539163777948139528) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 1044949476047454278) (lf 120410617757850) (lf 120410617757850)) (lf 3375445)) (node (node (lf 837756402579759250) (lf 128654940913716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15235342531) (lf 6493920523659648335884) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3441023))) (node (node (node (lf 1335443) (lf 774702703623634968) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 983136) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 936861435992506508) (lf 127557845565462) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147479)) (node (node (lf 927837191354318982) (lf 837755299040804892) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11068316686594672459788) (lf 1026940569861783642) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 118761551708308) (lf 7674755353052736733222) (lf 118761551708308) (lf 118761551708308)) (lf 3162411)) (node (node (lf 10256777031044682629126) (lf 117659287601196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120606745) (lf 855758700152127496) (lf 8120606745) (lf 8120606745)) (node (lf 122609909481630) (lf 8781650092559614853200) (lf 122609909481630) (lf 122609909481630)) (lf 3375457)) (node (node (lf 88521223348365) (lf 7896125296833490157620) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 7674566187574735667212) (lf 125908377247941) (lf 125908377247941)) (lf 128108541542568) (lf 1053928081825431563))) (node (node (node (lf 1630343) (lf 954846689523990552) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 116554675683400) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 7305766425083811184672) (lf 14027448519) (lf 14027448519)) (lf 3318163)) (node (node (lf 11879456905) (lf 85769960816668) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 6272523563778688778248) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 1071975469979385898) (lf 119311441649815) (lf 119311441649815)) (lf 3277113)) (node (node (lf 2214797321) (lf 94566053642284) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454634) (lf 6494019600652427411464) (lf 104466155454634) (lf 104466155454634)) (lf 15772475619) (lf 3441003)) (node (node (lf 6375858207) (lf 981883681256456244) (lf 6375858207) (lf 6375858207)) (node (lf 963883583311200390) (lf 972891878117212172) (lf 963883583311200390) (lf 963883583311200390)) (lf 130857656139978) (lf 12080021515))) (node (node (node (lf 1155085) (lf 1053925883742339096) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 963882476886474828) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223433) (lf 891803990382395428) (lf 6510223433) (lf 6510223433)) (lf 3260687)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 6272568599774962565128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564376788) (lf 972886383914434622) (lf 14564376788) (lf 14564376788)) (lf 3293511)) (node (node (lf 1269787) (lf 981879283209945132) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 1044943974328483848) (lf 105015844126878) (lf 105015844126878)) (lf 15571132612) (lf 3424633)) (node (node (lf 53328528777241) (lf 128655343566906) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291179273090748661770) (lf 972891878654083092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407344877742) (lf 1106016)))) (node (node (node (node (lf 548869) (lf 126450683084807) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 119861129461846) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 7305793441184017317910) (lf 44535388921869) (lf 44535388921869)) (lf 2023603)) (node (node (lf 647215) (lf 810733702887145500) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 981902372954128470) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 122060286967844) (lf 14698569923) (lf 14698569923)) (lf 3211553)) (node (node (lf 117110136348821) (lf 98967589650476) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187605) (lf 6125039683181291503624) (lf 3557187605) (lf 3557187605)) (node (lf 6510338139) (lf 1044957172628963398) (lf 6510338139) (lf 6510338139)) (lf 3490133)) (node (node (lf 981886983952621714) (lf 8043618184630142189620) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1613893) (lf 7453151215494289850380) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 10200743943))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 15436021862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 972868789312208922) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 3288473613) (lf 837755300651417628) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 126451891093600) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 1044949473899970598) (lf 1761367) (lf 1761367)) (lf 3391789)) (node (node (lf 7895918115861830975622) (lf 126455380754476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 171531867324440) (lf 936823494652755976) (lf 171531867324440) (lf 171531867324440)) (node (lf 193520556818464) (lf 130857454731374) (lf 193520556818464) (lf 193520556818464)) (lf 3490145)) (node (node (lf 86321998758028) (lf 8633995059783214399540) (lf 86321998758028) (lf 86321998758028)) (node (lf 125358554316997) (lf 882782497342259212) (lf 125358554316997) (lf 125358554316997)) (lf 1925227) (lf 92368037412904))) (node (node (node (lf 79791760533807327459983364) (lf 918817893310365720) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 1053959967663112264) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 1044942876427452448) (lf 14966972619) (lf 14966972619)) (lf 3514795)) (node (node (lf 14027202705) (lf 774711499716657192) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 7453115184498247565320) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 7674728336952530599984) (lf 118211661586583) (lf 118211661586583)) (lf 3522875)) (node (node (lf 88520954929289) (lf 918828890037256236) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 1044931879700398088) (lf 855786745484361882) (lf 855786745484361882)) (lf 15772442787) (lf 3375473)) (node (node (lf 14966595743) (lf 981883682867068980) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 127557845483532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071985919098699946) (lf 954862082686615563))) (node (node (node (lf 81000834017446539126980612) (lf 6641602571436743295004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 981896877006602316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 1071947978161569828) (lf 114912791199888) (lf 114912791199888)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 128654135607336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390276241) (lf 7453160220494521352200) (lf 97318390276241) (lf 97318390276241)) (node (lf 14564360344) (lf 8781587032269226901566) (lf 14564360344) (lf 14564360344)) (lf 3457353)) (node (node (lf 85231410240267290920763402) (lf 8634103141776224976940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1450145) (lf 1044949471886704648) (lf 1450145) (lf 1450145)) (lf 65427854647335) (lf 3187075)) (node (node (lf 88521357631641) (lf 14362001480) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416455883) (lf 8781650059574266019860) (lf 120410416455883) (lf 120410416455883)) (lf 1076488969238724782) (lf 15301640203)))) (node (node (node (node (lf 548875) (lf 128651921129578) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 14362280022) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 7674737329858134196246) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 135255098540210)) (node (node (lf 1433745) (lf 119857237147676) (lf 1433745) (lf 1433745)) (node (lf 33538124898341) (lf 1053959967663194198) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 130857453862948) (lf 46734814781461) (lf 46734814781461)) (lf 3260709)) (node (node (lf 954862087519248530) (lf 8043591158634331406380) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 33538661720085) (lf 7305631303900850290696) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087639) (lf 1044949476315889738) (lf 6376087639) (lf 6376087639)) (lf 3490135)) (node (node (lf 15944730714125) (lf 918833285130944564) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 1044916486805815308) (lf 55531042054213) (lf 55531042054213)) (lf 9076870068535266394278) (lf 774704900767711243))) (node (node (node (lf 4630618117) (lf 10201137176) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 954865383637680186) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 8781587012478017601562) (lf 7449747535) (lf 7449747535)) (lf 7449862207)) (node (node (lf 3288604689) (lf 8412634117704157593628) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 666609718516678668) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672278) (lf 972874287944171562) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211569)) (node (node (lf 1253401) (lf 8412553061706957799468) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 6272640657369000624136) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 3424613)) (node (node (lf 2214846487) (lf 8412670159695316156468) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 7231889365801174908940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545429098570) (lf 954857684640038923))) (node (node (node (lf 756688309946753158) (lf 8634040080386325397528) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288670217) (lf 119854821228616) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 7674755349754201849888) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 5903624711100845686792) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 1044949474571059248) (lf 135804116066455) (lf 135804116066455)) (lf 3277119)) (node (node (lf 119307817394325) (lf 8412670155297269645356) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074925) (lf 972881982243979272) (lf 4094074925) (lf 4094074925)) (lf 1603345245797105700) (lf 3482023)) (node (node (lf 12819095703) (lf 1035926878395613236) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 7674539170375017906196) (lf 44535120437257) (lf 44535120437257)) (lf 909415) (lf 98965107179572))) (node (node (node (lf 112711552966797) (lf 7822194192156302082076) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 1053954471044661324) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 118759067353124) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 46732801155093) (lf 1026913080728682536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1044917586049024008) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 7674755369545411149892) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244363)) (node (node (lf 102815008792731) (lf 12080185396) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 1071975467697684488) (lf 5033730115) (lf 5033730115)) (lf 128108608643271) (lf 3416479)) (node (node (lf 10805813401) (lf 15435874376) (lf 10805813401) (lf 10805813401)) (node (lf 129207314784459) (lf 972865490508840982) (lf 129207314784459) (lf 129207314784459)) (lf 202317522141232) (lf 983047)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369177608216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 128657491050586) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912724082829) (lf 8191291199919214952470) (lf 114912724082829) (lf 114912724082829)) (lf 958517)) (node (node (lf 1695879) (lf 10469965852) (lf 1695879) (lf 1695879)) (node (lf 33538124849165) (lf 1026940568519573594) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287650685190164) (lf 7674728331454972461094) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227943)) (node (node (lf 47830836371475) (lf 102266124582956) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148162708) (lf 1044923083607244808) (lf 12148162708) (lf 12148162708)) (node (lf 122610177982670) (lf 999917878491463760) (lf 122610177982670) (lf 122610177982670)) (lf 3473755)) (node (node (lf 10478020867438799912972) (lf 1026919677798449204) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 46734412128261) (lf 7674521151578461880332) (lf 46734412128261) (lf 46734412128261)) (lf 9076870067985174806694) (lf 85770967253020))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 1026922977675739194) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6375989319) (lf 7305658338692754096160) (lf 6375989319) (lf 6375989319)) (lf 210014103650366)) (node (node (lf 10805715085) (lf 954848890963263516) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 5460866824533992112136) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 972891880130478122) (lf 122610110881991) (lf 122610110881991)) (lf 3424565)) (node (node (lf 2214797335) (lf 918828887084433452) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276715) (lf 7674593206973476683784) (lf 105015911276715) (lf 105015911276715)) (lf 15504023779) (lf 3408231)) (node (node (lf 4228112411) (lf 963869282746941492) (lf 4228112411) (lf 4228112411)) (node (lf 118211393151171) (lf 972874285930905612) (lf 118211393151171) (lf 118211393151171)) (lf 131407411962059) (lf 94566053412871))) (node (node (node (lf 106507) (lf 8634058094784834912280) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 126451891093576) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223439) (lf 8781587015776552484896) (lf 6510223439) (lf 6510223439)) (lf 3260685)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 972858892499451912) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 7305793463174249873470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162439)) (node (node (lf 972865490711134356) (lf 8043744281021662281772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 7674728314962298044424) (lf 1564735) (lf 1564735)) (lf 127558718603460) (lf 3506547)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 7305793440084505690132) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 14227767303))) (node (node (node (lf 918828892453732493) (lf 8633850931400998748188) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082649251) (lf 981901275053113428) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586579) (lf 936857579513495588) (lf 6107586579) (lf 6107586579)) (lf 3277083)) (node (node (lf 99516071190675) (lf 8412634124301227360296) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 6125012661583527231496) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 999917877686157380) (lf 122610245001371) (lf 122610245001371)) (lf 3440973)) (node (node (lf 120409073885339) (lf 119858847760436) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 5903624713299868942348) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 3539325)) (node (node (lf 1335331) (lf 13690994764) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 891795194289356822) (lf 129207314768067) (lf 129207314768067)) (lf 974931) (lf 918836583665713163))))) (node (node (node (node (node (lf 90117) (lf 116557293224020) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398212802) (lf 1044926383081701398) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13651122103079349665842)) (node (node (lf 385031) (lf 8043591149838238384156) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 8634112170965712289876) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698602707) (lf 999913472794427428) (lf 14698602707) (lf 14698602707)) (lf 3490077)) (node (node (lf 99516339658901) (lf 92367030583336) (lf 99516339658901) (lf 99516339658901)) (node (lf 837768498751226002) (lf 1044919785072312328) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 999919527894007962) (lf 999917877820375110) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391829)) (node (node (lf 981871590655615122) (lf 12080578612) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161633475) (lf 7010429357724455305228) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3473791))) (node (node (node (lf 1597587) (lf 7822194189957278826520) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 128658162139236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114362968260748) (lf 7674566195271317061658) (lf 114362968260748) (lf 114362968260748)) (lf 974951)) (node (node (lf 1187857) (lf 8412553052910864777244) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1035947769116541018) (lf 97318390292621) (lf 97318390292621)) (node (lf 972894631594852500) (lf 972888581327110182) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195179)) (node (node (lf 118207768879251) (lf 119858310889516) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120508441) (lf 882780298319003656) (lf 8120508441) (lf 8120508441)) (node (lf 1004422578034032798) (lf 1071984268622544976) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408225)) (node (node (lf 720662262378037388) (lf 8043699249423435006004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561924366530) (lf 1044923083875680268) (lf 116561924366530) (lf 116561924366530)) (lf 128108541542568) (lf 85770967646236))) (node (node (node (lf 1122313) (lf 963853888912949272) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 116556286296136) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 1044939577892519968) (lf 14966989007) (lf 14966989007)) (lf 3326211)) (node (node (lf 14026940553) (lf 8634103132980131954716) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 6493884492663606050824) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415255) (lf 8781650071668893925418) (lf 135804250415255) (lf 135804250415255)) (lf 3309881)) (node (node (lf 88520954929301) (lf 8043699245025388494892) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466155454618) (lf 7674611221371986198536) (lf 104466155454618) (lf 104466155454618)) (lf 15504007363) (lf 3457387)) (node (node (lf 10805829787) (lf 8412697181293080428596) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1044949472155140108) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857656139946) (lf 98960878764043))) (node (node (node (lf 42334217707533) (lf 6346436651858344083484) (lf 42334217707533) (lf 42334217707533)) (node (lf 127555161366664) (lf 963882478497087564) (lf 127555161366664) (lf 127555161366664)) (node (lf 53331750363153) (lf 909818389160312868) (lf 53331750363153) (lf 53331750363153)) (lf 3293455)) (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 7010438362724686807048) (lf 11879702701) (lf 11879702701)) (node (lf 119311374647448) (lf 8781541996272953114686) (lf 119311374647448) (lf 119311374647448)) (lf 3342663)) (node (node (lf 50029859676187) (lf 8634058105779951190060) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819243169) (lf 7674755336560062316552) (lf 12819243169) (lf 12819243169)) (lf 1892455) (lf 3449251)) (node (node (lf 53328528744465) (lf 12483231802) (lf 53328528744465) (lf 53328528744465)) (node (lf 99740291233317385855918090) (lf 1044949472692011028) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1076488969238724782) (lf 786443)))) (node (node (node (node (lf 548871) (lf 128649974775819) (lf 548871) (lf 548871)) (node (lf 1017911383730471075) (lf 14362083414) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 42336231399437) (lf 7453367393773962166294) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 81605370723245044590002182) (lf 102265050841116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8412697199984778100822) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 15571025956) (lf 14698569875) (lf 14698569875)) (lf 3244321)) (node (node (lf 810733705035423890) (lf 810742495758942252) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094074917) (lf 6272613635771236352008) (lf 4094074917) (lf 4094074917)) (node (lf 6510338135) (lf 1071984267951456326) (lf 6510338135) (lf 6510338135)) (lf 3359063)) (node (node (lf 1286173) (lf 837768493180338228) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 7674512144379207122956) (lf 46734412128323) (lf 46734412128323)) (lf 131407143297191) (lf 10201653272))) (node (node (node (lf 2483101701) (lf 810731500642664472) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196643) (lf 15704457322) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436465227) (lf 7674638252865355120666) (lf 5436465227) (lf 5436465227)) (lf 16577773782)) (node (node (lf 2214731785) (lf 981870486714122268) (lf 2214731785) (lf 2214731785)) (node (lf 11611226252) (lf 128650914381920) (lf 11611226252) (lf 11611226252)) (node (lf 52232641470535) (lf 999917875672891430) (lf 52232641470535) (lf 52232641470535)) (lf 3457325)) (node (node (lf 963853893275631750) (lf 128654404042796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405189057927249944) (lf 118756382900232) (lf 1405189057927249944) (lf 1405189057927249944)) (lf 1585320401457250336) (lf 3514795)) (node (node (lf 87971467526284) (lf 918833288083767348) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 936825693676011532) (lf 1630279) (lf 1630279)) (lf 61030076801099) (lf 810742494416699399))) (node (node (node (lf 79791760605864921497911300) (lf 8634031073187070640152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670245) (lf 117655797940296) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 7674737335355692335136) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 7822194198753371848744) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 7674476113383164837896) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 7674737344151785357360) (lf 135804653068487) (lf 135804653068487)) (lf 3277117)) (node (node (lf 119307817394327) (lf 7896161321232462676012) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094124085) (lf 7231979435594699227144) (lf 4094124085) (lf 4094124085)) (lf 8634112179769926238370) (lf 3408241)) (node (node (lf 10671579287) (lf 1053941275965521972) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 5903633724897170210836) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 981883680853491723))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 112158239883340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912791199888) (lf 936842186350477348) (lf 114912791199888) (lf 114912791199888)) (lf 3211543)) (node (node (lf 1220629) (lf 11275272232) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 7674521149379438624776) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 127557845893182) (lf 1794139) (lf 1794139)) (lf 3490121)) (node (node (lf 85232590831888008332066826) (lf 1026915281094344748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752126112) (lf 8781587002582412951560) (lf 12752126112) (lf 12752126112)) (lf 13208400242012121219142) (lf 3219847)) (node (node (lf 10805829789) (lf 14630469704) (lf 10805829789) (lf 10805829789)) (node (lf 129206509478091) (lf 1071984264596013076) (lf 129206509478091) (lf 129206509478091)) (lf 7449747505) (lf 15436144742)))) (node (node (node (node (lf 286739) (lf 6346382606463792283672) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 14630518874) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 8781541974282720559126) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991349)) (node (node (lf 1695889) (lf 10469769244) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 117655798022230) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304900) (lf 972870989140803622) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309861)) (node (node (lf 954862087519273109) (lf 810742497369554988) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 93091568025196665124454420) (lf 7674566185375712411656) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 105784551419033653416149022) (lf 8781587038866296668234) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359067)) (node (node (lf 18143888187405) (lf 954862082686779444) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734143692805) (lf 8781316788803793485836) (lf 46734143692805) (lf 46734143692805)) (lf 8781695141208057757862) (lf 10470088732))) (node (node (node (lf 73735) (lf 112160387203096) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 963872582892437562) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5302214727) (lf 999917874867585050) (lf 5302214727) (lf 5302214727)) (lf 210014640652382)) (node (node (lf 5436088337) (lf 8633995046589074866204) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 936825696159399948) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 7305793452179133595690) (lf 122610110882003) (lf 122610110882003)) (lf 3244337)) (node (node (lf 13745439023113) (lf 8486340038001930223660) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 7231871349203642138632) (lf 32439015923739) (lf 32439015923739)) (lf 6913040483) (lf 3457381)) (node (node (lf 4228128799) (lf 8634031088580233429044) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 7674611223571009454092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1630363545429098538) (lf 981879282806915083))) (node (node (node (lf 83572548509830) (lf 963853891194765336) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318121824393) (lf 8053850184) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 1044946174962384928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326217)) (node (node (lf 1812127763) (lf 810740296735686696) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 7231790284410349322248) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 999917876343980080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309887)) (node (node (lf 119307280490633) (lf 8486457131592242069548) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 1044939576281907208) (lf 4094074909) (lf 4094074909)) (lf 13134604253569890156580) (lf 3506545)) (node (node (lf 14966579351) (lf 1053941276905127988) (lf 14966579351) (lf 14966579351)) (node (lf 1477224663142154308) (lf 7674566191972782178324) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 909391) (lf 12482723851))) (node (node (node (lf 94568470151309) (lf 8043555121041219354652) (lf 94568470151309) (lf 94568470151309)) (node (lf 102815948431523) (lf 8634040113371674230868) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 127555160375332) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 46732801187861) (lf 92367030386728) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8781325793804024987656) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 972891881875308612) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342667)) (node (node (lf 120407194837147) (lf 112162266251316) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 1071984263790706696) (lf 5033746499) (lf 5033746499)) (lf 128108608643239) (lf 3441021)) (node (node (lf 10805813393) (lf 15704342600) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439491) (lf 8191075027137100775446) (lf 120410416439491) (lf 120410416439491)) (lf 202317522141232) (lf 1106040)))) (node (node (node (node (lf 1204359) (lf 6862945483724127797272) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14630715482) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 1044949472826228758) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 1433759) (lf 7527109337371195686940) (lf 1433759) (lf 1433759)) (node (lf 11068316686594672508964) (lf 1035947767908532314) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 117112149942421) (lf 972885282792177702) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 11543314476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482900) (lf 747672307484622856) (lf 1482900) (lf 1482900)) (node (lf 1004422578034032798) (lf 127557846040656) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490139)) (node (node (lf 88521223397525) (lf 1053941275965325364) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 6272586616372495335436) (lf 117111747289283) (lf 117111747289283)) (lf 128108608659625) (lf 918820090991050759))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 1053944575440011322) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 7674593220167616217120) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 11879456909) (lf 963856090218020892) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 5534653800828964536328) (lf 4228243499) (lf 4228243499)) (node (lf 135804653084887) (lf 8191291210914331230250) (lf 135804653084887) (lf 135804653084887)) (lf 3522869)) (node (node (lf 1677910025) (lf 954857684640268332) (lf 1677910025) (lf 1677910025)) (node (lf 105015911276699) (lf 972868788104249352) (lf 105015911276699) (lf 105015911276699)) (lf 15772459235) (lf 3457383)) (node (node (lf 6375596059) (lf 8412679166894570913844) (lf 6375596059) (lf 6375596059)) (node (lf 127007486173379) (lf 1044942875085275148) (lf 127007486173379) (lf 127007486173379)) (lf 131407411962027) (lf 94567060668460))) (node (node (node (lf 221195) (lf 981868289704280088) (lf 221195) (lf 221195)) (node (lf 96768366002312) (lf 128650914381896) (lf 96768366002312) (lf 96768366002312)) (node (lf 53331750395977) (lf 999917875270238240) (lf 53331750395977) (lf 53331750395977)) (lf 3162383)) (node (node (lf 12013707411) (lf 11274879016) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 5903633718300100444168) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061472918) (lf 7674728344649111994430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211591)) (node (node (lf 972861642219094152) (lf 8412679162496524402732) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1432179320012783646) (lf 972885280778911752) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15571132642) (lf 3252619)) (node (node (lf 53328528793629) (lf 117660227125306) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829174317131) (lf 7453367392674450538516) (lf 58829174317131) (lf 58829174317131)) (lf 131407411994831) (lf 14228185172))) (node (node (node (lf 112161730035853) (lf 774704905868115996) (lf 112161730035853) (lf 112161730035853)) (node (lf 129205167055019) (lf 1035944469373648980) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430150867) (lf 118760543928356) (lf 14430150867) (lf 14430150867)) (lf 3293467)) (node (node (lf 117108257235091) (lf 918826691014000680) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 6272586614173472079880) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244874) (lf 127557845942340) (lf 122060489244874) (lf 122060489244874)) (lf 3457357)) (node (node (lf 102815008776339) (lf 12080382004) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 666609713080860684) (lf 15235326147) (lf 15235326147)) (lf 135805324288199) (lf 3359103)) (node (node (lf 2617548835) (lf 125358016593996) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 909809593067274262) (lf 981897982156300482) (lf 981897982156300482)) (lf 974899) (lf 128649974579207))))) (node (node (node (node (node (lf 155653) (lf 117656804851798) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 7305766419586253045782) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 385055) (lf 810733701276532764) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 1035944470581657684) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430134467) (lf 127557308121124) (lf 14430134467) (lf 14430134467)) (lf 3522845)) (node (node (lf 117108525703317) (lf 1026913082071089192) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 8781343808202534502408) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 127557845958726) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 981886983952629915) (lf 7527109350565335220276) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15235375299) (lf 7231790286609372577804) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 3506559))) (node (node (node (lf 1597603) (lf 8043555118842196099096) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 15301804132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713499443340) (lf 8191075029336124031002) (lf 112713499443340) (lf 112713499443340)) (lf 974935)) (node (node (lf 1140957193) (lf 8486340029205837201436) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 1053962167626055770) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112082825364) (lf 972891879862042662) (lf 117112082825364) (lf 117112082825364)) (lf 3244331)) (node (node (lf 118208171548823) (lf 11543511084) (lf 118208171548823) (lf 118208171548823)) (node (lf 171527303921688) (lf 891787497707962376) (lf 171527303921688) (lf 171527303921688)) (node (lf 53332689952801) (lf 127558248759390) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 87971467575444) (lf 918833286473154612) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358017388738) (lf 747674506507878412) (lf 125358017388738) (lf 125358017388738)) (lf 15638249640) (lf 11275395112))) (node (node (node (lf 40133852274697) (lf 1053925882802536472) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670247) (lf 981902372551442504) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 7305793446681575456800) (lf 16040730831) (lf 16040730831)) (lf 3350935)) (node (node (lf 11879587985) (lf 1053928082765594652) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 7231754255613330292744) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 972881984928333872) (lf 122609976631495) (lf 122609976631495)) (lf 3359035)) (node (node (lf 84122774184073) (lf 918828888426643500) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155389082) (lf 7674638242969750470664) (lf 104466155389082) (lf 104466155389082)) (lf 15504007331) (lf 3506539)) (node (node (lf 10805829783) (lf 8486484157588052852788) (lf 10805829783) (lf 10805829783)) (node (lf 1035945575395639430) (lf 8781587004781436207116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130857655943338) (lf 918833285130780679))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 981896875395989580) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 936839987327189028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326223)) (node (node (lf 12013756563) (lf 11275075624) (lf 12013756563) (lf 12013756563)) (node (lf 11879702697) (lf 7231799291609604079624) (lf 11879702697) (lf 11879702697)) (node (lf 119311374647448) (lf 972891881472655422) (lf 119311374647448) (lf 119311374647448)) (lf 3408201)) (node (node (lf 50031738724379) (lf 981879284820557868) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 972891877848776712) (lf 1564849) (lf 1564849)) (lf 56631493189671) (lf 3473785)) (node (node (lf 10625473221738958618640) (lf 13690830920) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291233317385788735498) (lf 999917874464931860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131407344681134) (lf 15301640199)))) (node (node (node (node (lf 155659) (lf 126452897874022) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388872717) (lf 7674728322658879438870) (lf 44535388872717) (lf 44535388872717)) (lf 1859763)) (node (node (lf 1187975) (lf 10469572636) (lf 1187975) (lf 1187975)) (node (lf 33538393350187) (lf 981902374564741206) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043744303020015894674) (lf 130856380121124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277089)) (node (node (lf 954848893111279762) (lf 7527082324569524437036) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094074901) (lf 7010483398720960593928) (lf 4094074901) (lf 4094074901)) (node (lf 6510338127) (lf 972891882277961802) (lf 6510338127) (lf 6510338127)) (lf 3408215)) (node (node (lf 18143888236565) (lf 8412553066105004310580) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 972858892767887372) (lf 46734412161093) (lf 46734412161093)) (lf 135805189808295) (lf 10200743947))) (node (node (node (lf 4630585349) (lf 8633886957998994522136) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774371) (lf 918836583665827898) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465223) (lf 972891879056736282) (lf 5436465223) (lf 5436465223)) (lf 206716307161204)) (node (node (lf 3288473609) (lf 85768350007324) (lf 3288473609) (lf 3288473609)) (node (lf 11812577420) (lf 1053967665184194660) (lf 11812577420) (lf 11812577420)) (node (lf 52232641372183) (lf 127557845696550) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 963857191877664902) (lf 11543707692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 127552475922440) (lf 1531963) (lf 1531963)) (lf 1585320401457250336) (lf 3375461)) (node (node (lf 1302559) (lf 8043735278220454035508) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 118756651335692) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 810742494416699403))) (node (node (node (lf 79791760605869320014209030) (lf 8043744270026546003992) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 119853210615880) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 972886381901168672) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 1204243) (lf 7895981175048344272936) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 972854494452875272) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 972886382974910512) (lf 122609976533143) (lf 122609976533143)) (lf 3162431)) (node (node (lf 119307280507017) (lf 8043735273822407524396) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 7305766411889671651336) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3441009)) (node (node (lf 12819095707) (lf 98964100350004) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 7674521155976508391444) (lf 40136939708425) (lf 40136939708425)) (lf 7449960551) (lf 1026919677798285319))) (node (node (node (lf 112710479126669) (lf 774704902646890524) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1026932873280389196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027440272) (lf 118758664650788) (lf 14027440272) (lf 14027440272)) (lf 3227927)) (node (node (lf 29139004497941) (lf 918826688061177896) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879653521) (lf 972859992011096072) (lf 11879653521) (lf 11879653521)) (node (lf 52232909840411) (lf 972886384317087812) (lf 52232909840411) (lf 52232909840411)) (lf 3162443)) (node (node (lf 85232590957989897410068490) (lf 1053936878858616876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 999917873659625480) (lf 1597507) (lf 1597507)) (lf 13208400242012121219110) (lf 3375485)) (node (node (lf 10805829785) (lf 786504) (lf 10805829785) (lf 10805829785)) (node (lf 120410282221763) (lf 7305631311597431685142) (lf 120410282221763) (lf 120410282221763)) (lf 24696963152) (lf 15704580202)))) (node (node (node (node (lf 548883) (lf 85772107743256) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 125358956118106) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 7674755344256643710998) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 958565)) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (node (lf 33538393350181) (lf 1026938370838528086) (lf 33538393350181) (lf 33538393350181)) (node (lf 1531287650685304852) (lf 1044931881713664038) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162407)) (node (node (lf 1237015) (lf 8412526040109193527340) (lf 1237015) (lf 1237015)) (node (lf 1482930) (lf 972865489569316872) (lf 1482930) (lf 1482930)) (node (lf 122610245099727) (lf 999917878088810570) (lf 122610245099727) (lf 122610245099727)) (lf 3391835)) (node (node (lf 10478020867438799962132) (lf 981883680853655604) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 55530236715013) (lf 7231799293808627335180) (lf 55530236715013) (lf 55530236715013)) (lf 9076843046387410583718) (lf 837755296490422279))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 981886981401952314) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989323) (lf 127557845598234) (lf 6375989323) (lf 6375989323)) (lf 210014640652350)) (node (node (lf 5436219409) (lf 918820093944234012) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 127557308424272) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748167) (lf 7674728333653995716650) (lf 119311441748167) (lf 119311441748167)) (lf 3309873)) (node (node (lf 1677910037) (lf 8633913990591875072044) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455804051498) (lf 7305658325498614562824) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7181475939) (lf 3506533)) (node (node (lf 6375612447) (lf 954862085102796852) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 972870987395973132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1630363545428901930) (lf 1026915279751708683))) (node (node (node (lf 92368641532038) (lf 981868288093667352) (lf 92368641532038) (lf 92368641532038)) (node (lf 128104984289447) (lf 125352379449416) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 972891879459389472) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 5570224147) (lf 8043591156435308150824) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 7305577260705321746440) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 127557845778480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 119307817394313) (lf 8634031084182186917932) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094009373) (lf 8781505937789120135176) (lf 4094009373) (lf 4094009373)) (lf 1603345245796859940) (lf 3359091)) (node (node (lf 14966841503) (lf 12482838586) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142154248) (lf 972865490374623252) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 909359) (lf 1105992))) (node (node (node (lf 112160656195725) (lf 8412490002516081475612) (lf 112160656195725) (lf 112160656195725)) (node (lf 129204227498147) (lf 963886876543598676) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 127556100014116) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 83417800140907063963435012) (lf 7822338313941447966760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 5903651732698609958920) (lf 3557187619) (lf 3557187619)) (node (lf 1558295504352788506) (lf 8191291225207982391364) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375437)) (node (node (lf 102814874558611) (lf 116560312827956) (lf 102814874558611) (lf 102814874558611)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (lf 135805726957799) (lf 3473789)) (node (node (lf 10805780625) (lf 983112) (lf 10805780625) (lf 10805780625)) (node (lf 129206509461699) (lf 1044923084546768918) (lf 129206509461699) (lf 129206509461699)) (lf 24696717360) (lf 983051)))) (node (node (node (node (lf 1335431) (lf 6641602569237720039448) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 15301640288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 8781587010278994346006) (lf 114912724033677) (lf 114912724033677)) (lf 991351)) (node (node (lf 1695903) (lf 7822257242551085383708) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672508940) (lf 1053962166686449754) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311307415701) (lf 7674737338654227218470) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 112161729380396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557105689) (lf 765686706262540296) (lf 3557105689) (lf 3557105689)) (node (lf 122610177982622) (lf 1071975472529522768) (lf 122610177982622) (lf 122610177982622)) (lf 3318163)) (node (node (lf 88521223397517) (lf 98964100153396) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 7674539165976971395084) (lf 125907840311491) (lf 125907840311491)) (lf 15638249700) (lf 918820090991050763))) (node (node (node (lf 1237127) (lf 128653061865496) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 981896874993221704) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 972868789714862112) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 14026940557) (lf 8486484144393913319452) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 5682227753418909384712) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 999917875941326890) (lf 122610110881943) (lf 122610110881943)) (lf 3178809)) (node (node (lf 2214797333) (lf 94564443029548) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 1044926382142177288) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3359083)) (node (node (lf 4228112407) (lf 8634040095779488186420) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 972886380558991372) (lf 127008023044291) (lf 127008023044291)) (lf 131407411765419) (lf 12080021511))) (node (node (node (lf 352267) (lf 1053925882802733080) (lf 352267) (lf 352267)) (node (lf 127555161366694) (lf 954875277631717452) (lf 127555161366694) (lf 127555161366694)) (node (lf 5436448841) (lf 127557845647392) (lf 5436448841) (lf 5436448841)) (lf 3211535)) (node (node (lf 14161191059) (lf 112161460944936) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 675614713312362504) (lf 3288703017) (lf 3288703017)) (node (lf 9076798001593970114710) (lf 972885284402790462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227975)) (node (node (lf 972865490711134344) (lf 8634040091381441675308) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325103) (lf 1044942874816839688) (lf 12819325103) (lf 12819325103)) (lf 127558718603460) (lf 3375481)) (node (node (lf 53328528793625) (lf 12483035194) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829979623499) (lf 7674728321559367811092) (lf 58829979623499) (lf 58829979623499)) (lf 131407411994799) (lf 14362402902))) (node (node (node (lf 253969) (lf 98966515908636) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 116556286394452) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 127556636950564) (lf 14698586323) (lf 14698586323)) (lf 3326235)) (node (node (lf 99516339626131) (lf 8412670153098246389800) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 7010456377123196321800) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244826) (lf 1071975471724216388) (lf 122060489244826) (lf 122060489244826)) (lf 3490125)) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (lf 135805324288167) (lf 3383707)) (node (node (lf 2885984291) (lf 13691191372) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228418) (lf 936831191234150422) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 811091) (lf 9060679752))))) (node (node (node (node (node (lf 286725) (lf 119855828107354) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 14228062292) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 7674701301061115166742) (lf 44535388921925) (lf 44535388921925)) (lf 2023635)) (node (node (lf 647199) (lf 8412526031313100505116) (lf 647199) (lf 647199)) (node (lf 1053944579064422562) (lf 1053958869091172436) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134419) (lf 1071971067906097188) (lf 14430134419) (lf 14430134419)) (lf 3178785)) (node (node (lf 117110136316053) (lf 1053934679835361320) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074931) (lf 720650709586149384) (lf 4094074931) (lf 4094074931)) (node (lf 53332690034775) (lf 1071975471858434118) (lf 53332690034775) (lf 53332690034775)) (lf 3473749)) (node (node (lf 981886983818403986) (lf 7822257255745224917044) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 7305577262904345001996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941383) (lf 9060286475))) (node (node (node (lf 106663500726406) (lf 8633850929201975492632) (lf 106663500726406) (lf 106663500726406)) (node (lf 10847144907794660253702) (lf 128658296356966) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114362968211596) (lf 7674593216869081333786) (lf 114362968211596) (lf 114362968211596)) (lf 7986798679)) (node (node (lf 2214731789) (lf 8633913981795782049820) (lf 2214731789) (lf 2214731789)) (node (lf 11812577450) (lf 125352379449440) (lf 11812577450) (lf 11812577450)) (node (lf 118761551593620) (lf 8191291208715307974694) (lf 118761551593620) (lf 118761551593620)) (lf 3260715)) (node (node (lf 711652314142883974) (lf 125355869110316) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 171531867422760) (lf 909801896485879816) (lf 171531867422760) (lf 171531867422760)) (node (lf 193520556818512) (lf 1071978771601277022) (lf 193520556818512) (lf 193520556818512)) (lf 3473761)) (node (node (lf 87971467575436) (lf 8412634130898297126964) (lf 87971467575436) (lf 87971467575436)) (node (lf 125358554259650) (lf 765688905285795852) (lf 125358554259650) (lf 125358554259650)) (lf 15638233256) (lf 11274616843))) (node (node (node (lf 79790579942186610048679940) (lf 83570937364504) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 117654187327560) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 7674728328156437577760) (lf 13893198023) (lf 13893198023)) (lf 3482023)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 7305541231908302716936) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 7305793455477668479024) (lf 122609976631447) (lf 122609976631447)) (lf 3391803)) (node (node (lf 119307280507029) (lf 8633995055385167888428) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816283967642) (lf 972874285662470152) (lf 102816283967642) (lf 102816283967642)) (lf 15772442819) (lf 3285391)) (node (node (lf 12819112095) (lf 8634058110177997701172) (lf 12819112095) (lf 12819112095)) (node (lf 1035945575865442438) (lf 999917873928060940) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 129207784521898) (lf 918833285130780683))) (node (node (node (lf 80999653353768227677749252) (lf 756690507358601244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 8486484170782192386124) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027440332) (lf 127554489204772) (lf 14027440332) (lf 14027440332)) (lf 3195157)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (node (lf 11879686313) (lf 7305586267904576503816) (lf 11879686313) (lf 11879686313)) (node (lf 14564376728) (lf 1044949475510583358) (lf 14564376728) (lf 14564376728)) (lf 3424585)) (node (node (lf 50031738740763) (lf 94566053838892) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 8191291192222633558024) (lf 1564833) (lf 1564833)) (lf 61029808136231) (lf 3506553)) (node (node (lf 10625756950164884619280) (lf 14227767368) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113813212455107) (lf 127557845549076) (lf 113813212455107) (lf 113813212455107)) (lf 131407076245678) (lf 15301927012)))) (node (node (node (node (lf 286731) (lf 128650914381831) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 126458199326806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495239061920104516) (lf 1044942875756363798) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1728691)) (node (node (lf 1302673) (lf 112160655638556) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 1026938369496318038) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 127558247759908) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 954862087250813074) (lf 7822230229749414133804) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3557072917) (lf 7231844327605877866504) (lf 3557072917) (lf 3557072917)) (node (lf 6510338079) (lf 8191291228506517274698) (lf 6510338079) (lf 6510338079)) (lf 3424599)) (node (node (lf 18143888236557) (lf 837768494790950964) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 8191020978444014092300) (lf 55530505183301) (lf 55530505183301)) (lf 9076870068535266394310) (lf 774704900767711239))) (node (node (node (lf 2483134469) (lf 810731503863889944) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 918836586618650682) (lf 127005338443943) (lf 127005338443943)) (node (lf 6376005711) (lf 1044949473094664218) (lf 6376005711) (lf 6376005711)) (lf 25502318652)) (node (node (lf 5435957257) (lf 85769960620060) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1053968764695822438) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 1044957170481479718) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3178801)) (node (node (lf 963857191810515078) (lf 7822257251347178405932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064422427) (lf 1071931485487136776) (lf 33539064422427) (lf 33539064422427)) (lf 193520556703776) (lf 3391845)) (node (node (lf 2214846491) (lf 954862083492184116) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 127552744357900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 58830516477995) (lf 837764092583575563))) (node (node (node (lf 92919001391241) (lf 963853889584152600) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751766537) (lf 1053962166686400584) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 1044943975939096608) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 1543675923) (lf 774711502937882664) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 5534689829625983565832) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 972891880533131312) (lf 135804653068439) (lf 135804653068439)) (lf 3244351)) (node (node (lf 88520954912905) (lf 954857685445673004) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124061) (lf 7674701293364533772296) (lf 4094124061) (lf 4094124061)) (lf 1603345245797105732) (lf 3457393)) (node (node (lf 14966579355) (lf 1026919679140855860) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 972859992816402452) (lf 44535120453641) (lf 44535120453641)) (lf 909419) (lf 1026919677798285323))) (node (node (node (lf 112711552868493) (lf 7527046286976412385308) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 1035940072535146572) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027423888) (lf 936845484885409828) (lf 14027423888) (lf 14027423888)) (lf 3277079)) (node (node (lf 46731190542357) (lf 954855485617012776) (lf 46731190542357) (lf 46731190542357)) (node (lf 797232803100295312) (lf 8191029983444245594120) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558297154224275530) (lf 1044943978355015748) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195211)) (node (node (lf 87421711769747) (lf 102266661453876) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 127557845450760) (lf 4765294659) (lf 4765294659)) (lf 131407277777123) (lf 3391869)) (node (node (lf 88521223381137) (lf 15301640264) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 7674566193072293806102) (lf 129206375243971) (lf 129206375243971)) (lf 24696963120) (lf 15704342539)))) (node (node (node (node (lf 548899) (lf 702645109585575960) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 126458467762266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082885) (lf 972891878788300822) (lf 114912724082885) (lf 114912724082885)) (lf 958549)) (node (node (lf 1433735) (lf 128653330300956) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1053959968602800214) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 7305793449980110340134) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211559)) (node (node (lf 47830836387863) (lf 810742498980167724) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148162708) (lf 8191075019440519381000) (lf 12148162708) (lf 12148162708)) (node (lf 122610245099679) (lf 127557845991498) (lf 122610245099679) (lf 122610245099679)) (lf 3440987)) (node (node (lf 10478020865789331144716) (lf 98962489540660) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55531042086981) (lf 7453160222693544607756) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266164902) (lf 837755296490422283))) (node (node (node (lf 319495) (lf 10201333784) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 102262635233338) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731147) (lf 127554086535200) (lf 7449731147) (lf 7449731147)) (lf 210014640521278)) (node (node (lf 9731940489) (lf 8486457122796149047324) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1071971068376105040) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 7674737340853250474026) (lf 119311441748119) (lf 119311441748119)) (lf 3391797)) (node (node (lf 18143619768329) (lf 837764096744439852) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584825526706189451290) (lf 7453232278088559411208) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7181492323) (lf 3359079)) (node (node (lf 2080595991) (lf 8043744285419708792884) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 7674638245168773726220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1630361895557480490) (lf 1053936879865249836))) (node (node (node (lf 92369178402950) (lf 8486484142194890063896) (lf 92369178402950) (lf 92369178402950)) (node (lf 128104447402121) (lf 1053968763756265544) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 1044949473497317408) (lf 53331750412361) (lf 53331750412361)) (lf 3244301)) (node (node (lf 10134659219) (lf 810740299956912168) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 7674512142180183867400) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 1071975470382039088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3547567)) (node (node (lf 720660063086346376) (lf 954857687056285740) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658617006051033448476) (lf 7453367386077380771848) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 128108474425541) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 112162668904506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1477224663142137864) (lf 1044923084412551188) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 7449960551) (lf 13691314252))) (node (node (node (lf 112161729937549) (lf 8486276978811053899804) (lf 112161729937549) (lf 112161729937549)) (node (lf 129205167038635) (lf 8634058127770183745620) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 891820483057057828) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 86321931657363) (lf 918826689403387944) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 693629111821877256) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 1044949475913236548) (lf 122610245066907) (lf 122610245066907)) (lf 3391821)) (node (node (lf 120407060603027) (lf 117659824472116) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 131407277777095) (lf 3506557)) (node (node (lf 725166411895472272) (lf 116561923440716) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314800843) (lf 8781370837496880168982) (lf 129207314800843) (lf 129207314800843)) (lf 974947) (lf 102263641669690)))) (node (node (node (node (lf 1597575) (lf 94568200896536) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 15704342624) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260804) (lf 999917874599149590) (lf 114362968260804) (lf 114362968260804)) (lf 8121147495)) (node (node (lf 1695919) (lf 8043618171436002656284) (lf 1695919) (lf 1695919)) (node (lf 11068316684945203691532) (lf 119854821277786) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 118761551708356) (lf 972886382303821862) (lf 118761551708356) (lf 118761551708356)) (lf 3326247)) (node (node (lf 10256777031044749778950) (lf 116559775957036) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120606761) (lf 792708304429416456) (lf 8120606761) (lf 8120606761)) (node (lf 122610177917086) (lf 1044957173300052048) (lf 122610177917086) (lf 122610177917086)) (lf 3342687)) (node (node (lf 86322065875085) (lf 7822338320538517733428) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 7305631306099873546252) (lf 125908377182403) (lf 125908377182403)) (lf 128108541542568) (lf 1053928081825431559))) (node (node (node (lf 1368199) (lf 10201530392) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 112158239719496) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 1044926383752790048) (lf 14027448523) (lf 14027448523)) (lf 3227907)) (node (node (lf 10805715081) (lf 1026906483659112476) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 630578717038575624) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 127557845729322) (lf 135804250415303) (lf 135804250415303)) (lf 3211577)) (node (node (lf 1677893641) (lf 1053936877918814252) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 8781397851398063046664) (lf 102816351084699) (lf 102816351084699)) (lf 15369789603) (lf 3391851)) (node (node (lf 6375596055) (lf 963869284357554228) (lf 6375596055) (lf 6375596055)) (node (lf 127008023109831) (lf 972888579582279692) (lf 127008023109831) (lf 127008023109831)) (lf 129207851638955) (lf 12080701492))) (node (node (node (lf 614411) (lf 83570937561112) (lf 614411) (lf 614411)) (node (lf 127554691580040) (lf 954875279242330188) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223437) (lf 765703198936973348) (lf 6510223437) (lf 6510223437)) (lf 3244303)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (node (lf 3288702993) (lf 6124994647185017716744) (lf 3288702993) (lf 3288702993)) (node (lf 119311441764505) (lf 7674737351848366751806) (lf 119311441764505) (lf 119311441764505)) (lf 3260743)) (node (node (lf 972865490711117960) (lf 963864886311043116) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325087) (lf 972886380290555912) (lf 12819325087) (lf 12819325087)) (lf 15369781444) (lf 3408249)) (node (node (lf 18143888220177) (lf 125356808634426) (lf 18143888220177) (lf 18143888220177)) (node (lf 99739700883462732043010058) (lf 7674755343157132083220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407344877774) (lf 14630838362))) (node (node (node (lf 647185) (lf 810733699665920028) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 8634103163766457532500) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 936859778536783908) (lf 14295916739) (lf 14295916739)) (lf 3375389)) (node (node (lf 117108525670547) (lf 954855488033030184) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 7305604282303086018568) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 972891882009526342) (lf 122060489179290) (lf 122060489179290)) (lf 3244369)) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 6272559594774731063308) (lf 14161600707) (lf 14161600707)) (lf 128108608413863) (lf 3408255)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 7674593214670058078230) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 811059) (lf 1053954470104891403))))))
set_option maxRecDepth 524288 in
private def p30259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52601e81c50292049a748c2b501620b82350c6a104d538f60dc8e431c7a0792721c1b9006e390a723c0d3006a391a747c01b00460f0a1e4c041079137361238dcc8d9f19b43674e8d8a3e1484724c4830a011b4e38e86d29b9b02b47264699857e00dc0dc8e490d323732745c1b70d391a6634c875b0d9d3a260de869c8de71b543794e87839e39e2742c023074d015601d80549d0707140504e8188a2398a73fc44d0b3108a601b82288cc302fc6f9408b8cc2022a73ec0c91cf711040504e79819239de22180a09ceb096402a465b8066022c019865b0ed2192c023823d046539ce02e8e1e9ce31b6432546418066017c3208e5a9cdf38f40f34e5586e639526fecdfd011539b615c8dcc9cd703247334e698db61bbe3b586ee9ccf0b140504e658492380e019808b0cb61da4325804b000e393a36ec08b1c06047232fc08b0cb6197c3b4875b0c961b740248009075d398e01f82c7014139860dc805b01a6387a72fc5ab1a8501a601480689cb710ac01983731cb539760198e5b879e0ec272cce590115375e6eb808a9cb3197c326804a8ccb19940454e57806604dc08e4e558b5a0f9237fc64d0dfd394e14582e09c7f04dc71f4e518cb6022a727cdcf0445393609d869c8eaf1dc43ab86029c9700cc121802b008d3926198835a9c1319343594ddd826e02ac12382b30d3b00cc704871d0d3a088400980071bb9382601986510ce238226fecdfd044d1b463a386d09bc3022c6f081e69c8f06dc02e833102d2390c722c66d0ced1b8e36a86e28cbb19740454ded8662022c6f681689c47388c0f246578c9a195a721c0d3023509a619882689c8311dc28384f08d8f1dc43634e3f806602ac0d881e5023638f6336868a9c7700ec06080549c7318742848dc29c6f07c40d24e35858e08ca6c3c62f0ebe1dc43b746498c921c22237c46f0a511c563b887148ec31d8c3b046638cc6022a381c7710e051a863508d8705c138ce312850b0c6d38c60e6836080a700ec0294dfb817237ea3bdc77d0ef636e2717c445014138b6228851e9c5702dc0394e298ed21a82713c1ff0ace08a2712c75b0d31388e345864d8eb61932710c13703c9387e01a808b1c060482362c77d0d89387604e83609a87180c3178d430ea9386e70b86369c33184c6dc8e178c5e350c3bd4e0f9a6a1cb26edc6031bb61cb2700c05d006e07fc707826b0d2e1a8e3b586a29bfb380434c4695806e383a322c38f1ae91906371808b0c8a199231dc6950d3a18ec320864b0dc237f270ac65f011537f66fe804a9c271d6c36e4e118d3a1c743704e0f83fe088a029c13100a538361b984ad076d382e09d8dca9c13011c002811a8cab019c17086550ed61ac2703c43f01413816701808a9bff37fc045466d8eb619b2701c66d1c031d6c32f4dff8cc235f408d46b58c821ad26fec009076137ee0d080728cd31da43344df9806a00ac05581371b97011c0458dcb0c9519e63a386789bef1b643434df5836e046a6f9c03b00a537c63b4869480a300ec02846758ed619d236cc7690db137be0458ded8cea1dac32e4deb80ba0ac46f4c0b11bc9375e6eb86629bcf1a543b486869bcb07946f1c08b1bc3372c3434ddf81ae049a337c66f0e8e1a6a6eec11b008e199e33487690c9503d60f280f50d121dac3334ddb8efa1d526ecc0b10d5d375e1108dd58c821a726e9c77f0e7f1dc439f4dd1816607926e7c69d011619043314dcd83fe0882357c2e101161abc6e5c7690cb53726047874f81220d8202bc03b00ad191e323874e9b8f187431a8d379a6e18b26e2c455083d370e2308d929b83080c10286108c9319243b3404f809e05726dfc1e10a5136f603684269b77187c3164db98c3a18da35bc7710d6d36be31383ad095d14ae317852b1b5e1dba6dbc1031b6b0be418b4db38a4e36c63818daf8ee21c8a6d6c1ef1b5704140d24da988f6137c08284a09a0f0eb468347058ec61c126d3c7010e271df4389470b8efa1c2a6d2c343068a0bfc14046b98ec61ae26d1c20905a20a026d0c1f300da069a6cfc2cf04fd367616682809b370e8420f4d9987e2107a6cbc6330bda36563bd877d0e91364e316852708df1d843b1872488cf119c049846e9b23185c23984929b1f008c1d14d8d859e0a026c5c4cd098a03a226dc37d09b53626223837d0805361e3b486ae8d9b1da43664d85812602740fb4d8380820f0c31483c09b0300ec05f814f00a535fe36f8d7d8e8e19ba6bdc3c30ae315c42bd86109af30be418a4d778132009a6bac6150aaa35ce31787310ec61dca6b8c041088e0f026b7c449080535b622880a09ad703742464d698c0a182c26b4d678392146a6b2c0bf007605540294d6382a213a26b0c44308d9357e16585e689b7111c1fd44d589b6181c26a4d5d888611b4047851e9ab707240fb4d5989ae13543148d569a9b0ddc6a64d578882147602083750785146628e809d0a313556220846c9aa700ec06180549aa30724221851e9a9f00ec06180529a9b105c21f83fa9a9711041e04d498c1e0c526a3c4ef1a8b18bc3898d438efa1db26a0c20104fd34fe1ee85b49a7b1d7c397c7710e5d0a6e14d862f0d561d443ba4d3b87ba13d269cc0dd01ce069269bc75d1a6b1df43bd4d3388fe12040134d3184020b3411d4d2f8a0e11dc277462d8c2618b2696c45d08c229aa695c3ad07a5) (ReplayFast.packedGroup 6 0x1cec2e785b11f5b17dc3194fab80e206aa7d4c4511abd3e9e69a86329f4b11846cb4fa38a6615427d0c47309291c762b6871d0e593e662398f989f3f1cbc2a84f9d8a1638cc2948f9b8e521e127ccce33092a3e5e38287809f2b120c27e4f9381b206027c8c5cf0c693e3e23e849e9f1b0df41e14f8b8a9e3e2639887409f0f01c41564f859ef6126220cc41908cd3e0e3aa86470be93e0620d8f7f86ee0e8a7bec60d0abd3dee384876e9ef314242944f7788fa12827bac75f1e9d3dce381872f0a9e17f42494f7188fa12927b7cf4f1edb1d7c7b5c6130e553d9e30e853b07e213ec7b385c09ed3172c31944a388f6128a7b3c5cb1ecb14143194f638eaa1cec2db4f6188f612827afc1791ebb0fc42804f5b8a0a36e27acc3a10abd3d5e13b83468b6b173c2da4f558a7617027a9c7250ec218b27a8c3f109f53d3e30e862c9e9b1c8c2934f4b82f213f27a4c53f004d3d1e28484f29e8b1c5c7a1c70509293d0629f853d004d3cfe38f87589e7b11542934f3b88fa13ea79cc10906313cde07981969e6b09dc2e14f338a76156a798c75905e61b1419b4d879b0e18b2797c27706813cb637d87189e570be41a04f2985e60cda793c05f00b23c82792c10906353c8e3b087409e43117c2084f1f8a6a16da78ec47509e938c6167833d1c613c6e01b86e11c26375470a800f04453c6602f84370dd93c5e6d080a0976f02bc05280ad176d3c561d88e719ce2012a789c1c9018e39da6bfc035095a1dac6bf81209e230ad41ad4f0f8a821702786c2b51e17198c369835a9e1339c4024414981be0522783c5151e0b120c27d4f038396037c0c04eeb81823baa780c1bd02353bfe093812f097a057a77ec0d90386066c0c04e958302061407384fa8b0f152474a45818b02161c308438187020dfc3084efb8dc60eba6f6c05d057637b2721ce430cde088277cc24103f6088277bc41f00ed3bd61248e6c9de7393c1d14ef188820f0a777c4450bcd3bb623d849e9dd7096402a4ee988ea13ba755c1fb1d56392a773c44f07853b960a98df29dc700f40e880a09dc3074c0934edf8a76156276ec6c10d213b6e16582ee9d0700f474146d18da2022a76cc28905dd3b5e1af80a08cb319640334d6d83aa35b276ac10d0226036c18a4ed38bce17942a085c68da31b4474f4ed186de0eba767c0c11be53b3606b812e9d33074401e8e989d97158c1e14ec988a23aba763c375078135b616b8d6c9d8b15042ca4ec39bea1bfe337822688cb1bfc2324ec18886148275fc5631d5d39f673e8e6c9d7b1b0434d433585e60cd275dc4cd07813ae622084689d6f0dd425c83c09d6b00941d24eb38dda199432586e3009600241d74eb1895a0482757c2d70bcd3ab6254851a9d57192c6f882209d530cb41b04ea7811e0d82752c44f0a393a8e0e88ea181ae049a73ec69b0d820c9273acd730aa53986736866f1be91a8602e86a09cbb19a46fa4e57816e015232cc6590d1a079272ac375074d394602e828b03fa1a82727c37b06f21842713c0470cce37d2706c76f1c031ca42934dfd815200bc14b86549bf31bf43b74ddd9c4a39b26bdc1371be9196e01f865a8d430ac4350465580b219523bec0371c9d1de601b8dfc8eef01046bd46418866190231dc0390c751dd60d88df884d30174134477380be39523b8c2bf1cc11db601c8e268ed710d47064769808239d23b1c0411cf91d6e0d88e568ea306c46ee4747885a3972034c05900d11d0e15c8e00809700cc02540478066011a024c03300910136019804c8aa718542a9416980b605a2110c037044109ae02e826a82d7016c0b5416d80b605b21d9c03907650ec601c83b080cf016403343e180be0f821d7c039075d0ede01c83b6876b00e41da4225806e0892111c0370445089e01b8226824300d4090411d806a047208fc035023d046e01a811a87bf017c1ef43e380be0f8a39ec45f081d0c4e30c83128933185c24c44978c2e125a24ac617092909b602e826c87cb017c1f244938c2e124a2aac6150aa9153e30a854e8aa318542a8470f8ec61c3a373c7630dcd1cc63b187308e571dc43b646f78ee21bda354c7710d511a063b886808c7f1d6c31f46ed8ed2394236bc7690dd91b2636b86c88d771b5c35d46ad8dae1ab2342c6d70d091ca639587288e371cac38d47118e561c42384c72b0e111bf639586fc8dd71cac37546838e561a0a39dc7510e851cde3a8873a8df71d4437d46e98ea21ba2399c7510e65190e3be86428e3f1df439e471d8efa1cda36ac6d50e3d1b0e38e86c28d271c7434943578e8e0d5a360c7470d811a363a3868c8c7b1dac31e468f8ed61a3a317c7790c5d1dbe3bb862e8edb1dbc31747598eda18ba3aac7750c5d1b2e3b9862e8c071d6430146438eaa180a1abc6cb06ad006632180188c7f18fc00c463d8c7a0062711c0ab0066388a74fc33103720aec1ad4e6d806e39b26fac0d3006a37d271ac03f1c69352e0208d4a9d3b031c6b04233807e08ca11dc03f047508de01f8236846b00fc11a4239807e08e21e1c0410785049e01e8126825b00f4096412f807a04ba095c03d025504a601e8128878b01041e243c780820f1a1e0c041078135c61be8d709a6300fc6984e9b816e37ca74cc2d71c5d3a5e29e83869c47388c0234ddf838a00f40a18dde9d2b151c01346ab8ea21aaa749c53b0b8d)) (q (ReplayFast.packedGroup 6 0x40fe2e7903ea0bf06ec82f4feb88763faa888c0c91d713f761648fdca2070724290416981a605a2134c2bb04d11dce21987728edb0af43b6476b80721daa863c1cf218d42d60e790b4828707140a1506783a2419a3b4c0c10ed1430e1a5910289ef073c27b4da38ae6430a6a0c5bb1b4532de1668d40996b32dc65a83cd168544068808076a21f0e9424f510d8502027c1fe510b8ace18ea884c17909fd441e0bc910589fa183c1a3510380b6017479451018122024c140802507f943fe22890fd85a2028275bc44d1d6d43ee22f8526a1f318641a58754a1ef05e486c50f58dfa1d4a879c2c70471197e32f800300223c22878c60d0b2943be056863aa1db199c02450eb85f20d0a874c12d1d9a057a873c0bd00f13a461458e9097b3112c16885bd0bc518ee5ec863aa0a707fc8294fd1872e3f42872c35306aa245a56ccbcb15da04d456c4cef879e33ba52bc5d10b9e295a84ecb6f213a3412476c397072223b2033c02900cd13de07384f6a1c719bc08f50e183f6437e15f8220a1bb02dc03a50db81ae051408650d988fa13f286bc1cf1f2543563088e4f21a715140134d378c3a34dc31950d186ea352a867c34706c143362bb8ee69b3b08046ce50cb857e1de2033c0a500ce011a864c1410156011a863c44909f2147a2f0c54707de17022efc5df013e1782862c277054d1c762998fa30ba21c72861c6050c1609546e082c7046943063478696979f2b6409d8bcea0d7159c83550bf833a01d285ec475092542ee23884dca12f07ec84b50b99f8614ba85bc4eb0a3542d627c8182a16706c405886dc8cb3029c32c50b1807a010426a8099012a3ddc28f50af837e42b6256811c99df33bc1e88d008b2f06f42cb4b138ab2182c2524b1189d2139c23d84a4961f2c3c58983cb162142ae1e58aeaa1533f2c2f650a78ba215aa852c041007a182c30284dc8dd71bac1e950a38c1e182426e50a1815a091c15986ed0dba192c0028046a13f0f3467d509d879e346a84dc1ff0ef91a5615c86949d57090c75550998d1e1ac284bc23f20e142565b1840b1595311662283cf188d424e3af870309311b7e36f8e131afa3854006811ca12314e42ad508f8c16181426c46eb8dd61d9a846c5a70b4a14e42af508b8dde1a5a34ec5330a9d165e15f869c8b27165c3028592a11313ec0c150878c3a18ca842c3f10b81420e15f8e04a10301c421343df86e60f7a7f4c1b71fd13c5623087e097b3005c0038f1495ab03ac0ec815695a7010456983cf07a22f62569c04100762b541e58ad2959f00f401d8acea0ff03c424c4ad1808200f423d84d8959f2f2c568813d02722b3a568c03d179600ec56d813515a12f2e0a0813f02762f2a83ec2290cde048283dc179034941e61ee84109efb3df418a5077807a00ec83b8aeb02722c4a83bc14102762fba83ac041007e14e42ca50738c9e1b7c1e783af00120122788c1b31e2141c6159877c8c7718ec111506f8c16183c105506d83f641ae1608222a0d3127c087506785a60d82832c41b20c70ddc1fd4de58366379227bc4f7031141866e08232a0bf13b40b6505d836e034c090505b817206740395059837a033c09a811aa0af036c17d810aa0ab0ddc0134143828604a2829c2b9045141460de8120a09f0fa4783504d8eaa1cec2d847198e761c62825c03f014141261c890478a6a153a822c48309f63e3426e5043871e153a820c1c71f8140fe284903f0bfa17e42d88dd30c6540fe2848faf205d40f61c88f72892317f42488552a06f0d5481b503b80ee069a81cc3f1084940de03290358eaa1bec20a503387d6108a7c5c5cf0a6a3e2c2d8503185fa040418c502f8a1213ba6fccdf90e7940b62e685370b6140ae03882a8a0530b642f750278e621d3214dc2d905352e6622e85ec972b409c5cc84071729409e204840b1819409622f8e0ca047141427f50219f8614a280fc5c50b8e15042f3501d9a6a18d280dc7090925180e24a87090c054066083831aa02f0e9425250158e563dd2809c60d0629404624a900f8e1240363b3862ca01703ac0d450098c5e1a140cb50078a6a1542802c3dd09dd400e23a8494a00300a4023456f8ade18427ffc7551ffb191c2f64ffb8eaa1ccc2a74ff98e7616ca7fbc2671e7f3cfc2d94ff59c2e18d232bc50909e101a601480490cae01a25cec193031a2e727a1cf430d953fce7bd84929b0f184c6c348fd859a080411a48f58cce046a477c8fd11ea0e3c4774ff18bae1cac3bf8fde9fdf081c10486109cd310cc1b983b71cd20f927f6c43706e6159c1db4feb8ace0ed27f4c0d30db93f9e7ca84029fcb017c21a86ec9fc702ec15180769fc3073419e81809fbf188c31a4fdd818a071c0504fdb818a3f660e480a09faf113c1e34b499fae2d241248c949faf09141288b3c9fab1dec3ae4fc9807a3f227e9c4831e953f4629a85529f9f10242038b849f9b17bc7e5c6470ec93c2678483ae80331bcc00c4fc9808213527e3c0c701722e2a738c42d079e39c41da4fc5879e0ed2033c65700cd3f0e394876e9f830b3c0504e45819e034c5bb46dd806a1b720b4c1b702d2391408e4fbf812602442f24fbd85d601bc1544fbb856207f4145826a9f73024c02a4fb78396037c0974fb5897211341e34f8d888e3e32702c1b11c0a047a7d9c33d1b3d3ec61ac826506813ebe38d87850e32) (ReplayFast.packedGroup 6 0x1aac189829f00c2402a23cc0eb03b206920edc2db00c6287c3fd81db08f20e0c1bb8f4b07fe200421f835112d2251c4b1845f072e142467a41db80c6287c53b83510f6e076c0bc910707d213f46d0860f0dce0d0a0edc3d903b529de0318a7702f2441c8d483e909fa183c1a18d8d059e00748b58ed694ef018c16d8a1f0ff620061ec86190eb21c4c89b91c88ff718644aa8a7f06a2085440091070ff64432400c3d914ee1b2c3ac85090e621c4c27785fd0aa11fee4008179220e0fa48d484fd0c1e0d0c8b586e786be3f0223cc401221a441a16dc2db240a28aa16dc06305b6104e883904122190b6e03182db143e0f6454391bf15490f5653b847915050b6e0318a1f07b218040edc35112aa456c4b14195804e0bfc86a406380c643dc90981db032a0e248fe896d23d22ab20edd21300c643dc8fe861907b22aac0ca8389074237e4538419580c643dc23e84fd242647f40b0861907b206543b786830dfa2314538841312d90656031847d21ee13f49098aab08fa129407591fd02c218643b786830e5223140cb819500c2029c0f081db084e1154293850d12da115402c86190d961b9c7c182dd05b60ca435e86ed006600e41ea87faa42b116c81b521380c643dc902d1fd0c03186480a40638c020e24902806312da2ab4908c35123d308546ba4601a40a018c7d391e9094a180455251eb83c24082300c0eb07b218644b68aad06a2085436587590d721c4c3008312a3d30f6455284710c32203c8f54fa7a40a2aaa031c06307420ddc200406387b22aac8f483ff0802027c214843f004a018c5524ded8eb2188c2e8850b1f4d018e140861900c6203e1a8896c88f3142489e40638ede1bf43ac871312da203c538845f0a1240bc7a38411197617e423c806300ca37b470d51e9a41a47a47ac520f895e1c3c38b520d8c16157a905d1c7240d482615b86aea40f38e449f52058c3224ac901c351202947a61d084a522ce183429f83851b1a100c06c809d087e47a40c15201824e1372413c321104d47fe0f08194a3fb0d4c8fdc35110f147361c791cc9517142454551f980aa05728fbc6b923eb17fc18951f386a221ea8f8c10509cd47be05d8072a3db14442848a92a3d7351481751e9804e0ddc213819f094936361a38d8d0685479e1908838a3cb0d4c1a88874a3c70c7c47351e188b6149a300c601205d477e69e862ca3bb0d641a251d38c1a0d022a9c6b90e620c4c8e98552a3b70e24252441386aa104a8ecc53f0ab5475e6fd8426a3ab18a4308441380ca104c0cb91d3871203ac252514ba29636e28e2d1cb0501374e2d88dd3210d40b68168dd32389406e10a892a8e6b0e44824901b0e6946668cc862ca3a30d443b751cf83e206aa8e6c45b19e9472e29f855ea393258c4e38aa5238f0d447b743098ede350c3848309092947162eb86230c65470e23a8ff2a3830e5c7b951bb86a246ea8dfc617226e456c6a251bd82c20d128ddc215234146c68d88734a373142c3194f499e92156a89ac7290e221c2431284730a1644d2820d1a907d205e488384fd0c16183c1a1855f059e106c14081a722d600748204ff38c2e3fca8b5c06d034e45ac0d451b786b20d028dac7550e7640b28aad15506254436886910102f2069c0d481f1021d44360108023221946ce1898601092d46c63848498a35f3dcc7ba51ad84c6437415651ab82c23e528d4c48b02fe13f28d3c50b204146961be844707f9468e3078342a34314d48cfcd730aa1413629a904ca33b105c21f849f08fe11f4201519b9bbe13528ccc75f0e2a34ba8cbc43f08d946563148598a3270b9c12e51919a66127c2508377231f03fc013518d863e23a28c5c6250a22386a8c4cf9b0a4d461e4e38e3913354616201843f084d460e0f090b89ea73d4c29451818b9e144469b4a8b8a162a2a151c2a306d545fe3a08731208d45f63098615139d45ee30986190fa145e604e8126a2bb026c04e915ca2ef1c547a651758046043a8b9c0210311459e00f9166a2e31214013516fa29a27328b6c1e9014145ae0f7810ea2d305c40d351678132100a8b2c46d018e069a8b1c34f1105458631484d2a2bf0e141bb8558a2bb0a1c0128402a27726b489d89b2a2b711d489b914f0e2d45662e88dc6a2af072c06f8182a2ab180424a5153818e11b28a8c44b0bc9453e382830d0929453681f89c8a2970d648a4c1610685451e2998ffaa28b1cfc8a1c74b0bd9450623085eca27f0b9c156513d8c461744319513ba07e26ba89cc2bf1c9933166698cd70c62331289bc475205d44d624984af0796149a899c027060244c624386109b4f11d46d38f1ca25f40bc6d3cda7092544b65218a851a0e29d2874d0e902b93ca61a58f28a2570bac15651298b9e34da893c7090ece3d3a892c7011a6a3f7a891c5cf1b8d448629a8756a23f38cc4de51178c26185c4da4fdf8ba23f7a450c34b06a62282702c0351c0929ce5438a83222e29ca7c4cf890aa14476381873f092617f42db511b86420c7c40c4f638c2a3d8a88cc201059a0a1a683c5d71a0d3cc61a58f309ec714d47b151178ba244562858d36a2270b442f24eff83a63bfa6f6c1b91bd93a2e1248e8a8cab02a432a50a78c46429a839c0af20e539361248e4c9ce302bc7384d7f837e35fa721c2bf1c8537361598dcc8c8302bc3204cef88aa33ba84fd09f1a09))) (q (q (ReplayFast.packedGroup 6 0xd641b38ad910be448c42e5187a38a025c13c9218a1ef43dc8b7c53d0abd43de0f884f509c2461403689a121ee107c23680992396486287bd18522ce100c90c91bd013e0274010853f106a471409785590c560d1c2cd819f1cae056a4d0cd39091913d68c389a109ea11f487b81790a02112441244f589ea26841d0916ea44f117c2308990a44b14244e352239c82141c8bb51f18a6e17342d951c9893e47c425249a189ea268423e90f702f2127c25285050a0229dc07f81090892148425d88352392272c911899d2252266a911d2212252260a910c9d3243b18746e149cb939627328e4cd8d07da46f44a187d0a30f0be479c4d3f87ba47224dbc50b0a1226da4d0c4f5134211ec25281091a7e45be8b789cb230e447e2e78f4f1a6e1d9428486471346443622f85ec939726944e589970b9e3d3c854c45d215134fe4d08f5908f6129407f853f0a7a34fc6bb80951b5b147c85249a19b5a04149108dad020a487427a8dad021244344d0816106860d6488f52218c1e48724a3c3dd128d453604b8280a23f45bc8c08f4f0eba34d4891911e934336b423884f5021244344d04d3b834a06a40f98076934346048a68f4f0ebe1d943b38d3b0e2a191c39483591342117c29785f503b226a616c836a934326a44d089a29b5b129c6d684e6a43f071c0d24dada21a481c6d64d3b8eba34d43af8715223e268471989b69343390469d89a0a29b274c4e489ab07ba45328b7c9d3139226ac1ee916ea40f07c40d580771f6e481a886d10d202a4876273849ea30327044dc89cb2302273290dd1bd068548668de802702ea363290bc0930a35484e4b28e4112bd481e05b8156a37b0bfc1808026a2f336241ff917909b936b608281a91b5a01da8c2d18508493ff621280bd08d935063108a0a8dcf0d046a0861089eb13d423e81790a0243dc2248825094a29dc290849f097620d407f8da90a0a1b9c7fe87f3004e0fb48de91dd86a224b28dec619204a27f28c7c61923793ff630e8943107a18041a88ffd12c7173c22f91dc907b0c8441e494387da009c04b8f4f1b4a1d741ac877a8dcf13d487b847d02f214042248a770a4236a437348258742201e1bb83fc8dcf1aac51044f58dce201c41285050c3213d44b1918f240e481422f894312c9481e30c8949147e0d446968e0ca31f18748c7920692c718641968963237b29c44b6845f12870d44706483585fe14fc30848259aba366a407c50722ee34ba403c835074213d430c8825101e119c8de8943100d47f628586250b9e18ca403d1fd0ede1ca422f85270a1647f41cf8389206a42e403081d9034e06ac0ba849b093a173c68e85df100e2a343148194a3fb0e8453451bd874218648de835123f946f628487550eb21cec69a87132379203e412883509ea203c5524e018ede142c700480f8c321424407876f0e5243ec1d08a70904b20d41d0882509e9481e903920b8b9e117c3a65207947a473e2e784610e99463e8c78351239d48161ee903e9ffb370c49c49638c32062c7fe920312c53ff630e86190a12481c1a887590ede386c8108d350e520c840d990870a4e0b0c059835b03ca1b34343494386a2259241ac943106a286a4acc45f1ff9250e41a84f50dce14244ac8351101e250c8fed03f07ba25224a1cd9b12861154393864723d3173c2f649598a1218643aa87590ede1cec69a87130e52250c4ac91bd8b9e18cc31c85f70bf20d642d984f11f4f09948de49598c321dbc394850921f629c24a1cf3d1b3520d627a8835104b3e9c300835112c6250c2e7845f23d225646d48321104947a628591dda312421a42cc32110b13e9e30e85091f4e0d4490591cfa07e370c1ee8938a393116c6874fa78a1218643ac8d35210e173c284861d1b8627ca5f4c105239d20d637384f51b36109422a80bd127a2fa450c85cf0bda1d2469a90870642142c41a8da914112fa62848fa7231e0d441868321103e04142e78be8a31f142430c91158eb234d487ac5cf210d3e9e7d38351240d3e9e28486191c1913d627a8a128e9b17b43a687611e9d34fe305853f0a7a463c25244f59f4e13d437390f5222a18643aa87590e7634d43898a6b0b9e0f7469f81db0b6209941ac85fd068a058469d50f58c3243d488ac35112cd43d66cd8455128b173c7ff493d888a11b227ad11507120e8427a8351128a24f42e783dd08ba103c87a85ec89eb186427a5115a22a456e1a88924a22b186488a84f58eaa1d6439d8d350e2627e41ee84f4a22b0c8441b910d820a435625290158c163d62805c3010c2133d62e885ec950716542c88a7f889e0f02373c6e70892431c28f8a77813607546d246e7860a1b9a3dbc06307b21b9c20987b7129a40fc4a747b780c61b9c50083510c320f644a389fe8dcf1edc37390f700c6248c1ec903e8f6f018c37390f706a218641ec89470f6d25a6189828b0bdd251e3ac87130eaa1cec2848f47205e05842fe85f90b6e386c400c26523b91ede3db8da914361fee19088348f6f173c50d911514111b9e49290f700c60d4430c87590e2634d43aa873b07b213d627a8a128d570c8441b44f58b9e16d40ed85b104ca0d642fe834505b7058427a41db8b9e16c42fb863480c724ac03182db03b628148fe86190d56085436587050d7247f437380f322a91b9e7b788c48d57186480a8aac853f186436587550d72) (ReplayFast.packedGroup 6 0x26d44e488c713a51ede300806312f61edc408911f138d20464b98811240a266a408c475071a116c40890bd07ba1c0c9128f4c8f6f180403187b6905f45dc817460180c61802408c38d08b6124c20786fb0e0d180627a882f10a2204430048c788ea0f741c6912e90230d44491881108ea0d448df8509229e0f7439291e1127d20461a8891c8c031864300876f0e1220445288a69071a116c24c90b9206a03ac0ec80610355204630c876f0e3627f4408838d238520464088a5a90a313d4417915b0c321dbc38489f913da284c1c690bc905f28044ff882f06a2247a417c61913ee251c502481187ba44da3dbc4f5133e26b44d983dd22751dee23a84f08e0300941d146578bf23fca324c4750cad0f561ce855e80c719243808da100c60f547e98483209e145c282850107b20fb43bd87b706ba166c050882f101a40b4408482f803600744a143d58c921c0427a87b70b360f544178389073a1dec1ac8367034a03ac4288aa313a2449424c48518c3a424c316482f905e157a1eac59b07aa29e23dbc82f0ab50f562cd83d48c931c04417806309ea1924241850107da1dec2af83671f02069a324c7011b4220bc03184f50abe156c1c4839d0b4a1dec314835d06be0d9c0d281a701d62144238860f068e36346ce801d1b4e2b641df87b70b96192446384970e0e191c539899d22822732463cc5b13691926380882f0abe0e742ad85a500c618a442884710ef60d9c0d280eb0712231c7a78649092d231e380882f0abe0e743bd835909ea231c5544851a0163312380c06310a21c042ad48c789ea216a380c17902c2018c27a88510abe0e24463859b0e0235ac4c18f4f0ebe1d943818647217a27044ca89c508c233d2380cdad14f228844b284750e01259630c8aa514a225942e7846106a23ffa53cca8514fa29e45438a430c46175c2848fa49b5b0f5430e862d0ebe1c0c85e86190e560d4449143d58c3a18b43ae8d3514020f542e78d370a1227fa463c06310a2157c1ce838902ea05e427a85a50c52331423888c71ad6124c38387090c8e1d9c7a7899d139a274c2e791409ad726b44d989b5135e341e2e785091a6d231e031817910a20e743148175198a11c41c4816109ea231c62d870189263fcc38083510e26259c32b896498b7186447f8a7d1486255c5f2c46117970d4416e8f8295b318a428f84c508a21662551caa308ea29ca551c619154a259455183511fe12aa64d991231369231e30c831f2406231a539d1dd1fe5216e18f88de90a305d40b881790a7e14f46bb8dad243120be306853f1b191dee1a1834505fe216a031c06302f213d44288a770a0a148404f83e9089a114442e8da50a020e241ac84710c0e182c30783471b3a166441780eb0ef6138456c8aa9092e1c0469a8e3314211dee5e58a73092e1dec3804a73a24629ca5e5d123143d2aa65298aab1526341c5544ad989c244b4543485d88860fa420f4851a0824422417c4f500c605e40d281a9105e3e04280860f06ce0d0a425cfd51e9d20be0318179035201b40d2836710960d141f69186905b1124290482b8806108a3dbc06d1f02107422980a080c713d441684e10f6e018c1ce88511056006c01d803d15b120ae1ce921900423d22031c4f5105a1384031882a8f6f13d441684e1073a2f2c3db882ba30226dc28c885d105607ac096882e90572f940d58c5b083a04f468c846110552f2e27a882d09c20e7403187b79ad61edc428c1f106ce066c087801b24351ede1ce87b710a2363490c81751f6e00ec56cc15d021d2146180810f1aee21441b58eeb02ba00f47db921a90a30d741af833b1d9a3c5c01d815c8f6f155c01082ff106a043c315857d0b36082c3db836b10a23bac0ae47b7821e0d7c19e8ecd22d647e2031c82d00c60e743db86050ab51ede27a84e110ba36f490c885b0036023404c916720ea12342368bcb08462b3c0ce83670689018e416855709ea13841ce885d0f6e07641b481f306ce37cc56c825b0b4a3a24304861b0aea0d0c1a08161033a09940314e899b7a486400d848d198936f6010848d10692b6601f8d9d134346f41a047b789ea155c28c84e1073a06944d081ab02e205d47db806d1f02107474d8ad91796331430485750af615f422987b71b4f007410582790141331641a81951aee00fc02080970bca16625e5c62b106a1ede3c5921880c713d4270885d0c3214645e580630846115429787230e4a1c543b0862d24260d4485c4063905a14641c483d90f6e018c6d38a1b0c5a44743af4bcb8d5633144b382dd120521760f881a51f6e056242dd14d2431214e01e803b02b521160638dbc905b13d42708845105a008c87b810f025620be28c9181136e2f9460f8135105120b628c84f509c221148c2918710a643dc42e91bd1d3626dc1a38b6d033e06747db8bcb105a44a44174133857e04cc0568e8890a7023483448519f6e04bc04d8da4908b45bc422484b884a107c0ce846d013e3692422d18500da41a490c9187237a0d1c0b0834106ce0d6427a920d106a186c87b80210256043c74d91c509c22b64914841f08aa211442d922310a521163168767224621144289135109548a628c83d90f6e018c891885b10a63c742838faea38b45bc42ed0f709ea13848c2806d1d3648348c3906910ba4862834c09922ce11b420f485d80420bfc09590690682)) (q (ReplayFast.packedGroup 6 0x2a2c1fd801f18120d140b880a105c60aa40ce836a98130d7476b4ae582e20d1256ccd5f1d5e0daa545c06b05d60aa253bc4750a55288e6068ae5079e302250fc4d91dc2134a506c5352085280e7db81a493ff05e42804067852e019a4e3c2150426233a4ddc375078926c629a85b092bb37cc130495b87ba298a4aac5cf12a33f347a74309872e0c2231cc72f228514ae295875888f318945084309872228fa14fc47508ee29d2146c5cd0519018e14f830900c62872184c063053e288c31c84791b52018c18482f91faa0a7c3c0447980c60c2417c82f11faa0a7c4a8861d0c262854501847508f125467ea83090c723f4c282861d1e9e183c0bc85010eba1d9c69a87290c6e14a41ac81d9068a36940d3809715b118e6031830905f2183c7ea829f14ee18e43098a15141a1e0408281f1034a25440b08d448c730a7c03183090c1e29dc7ea82f90c3a2854178861314062834239847992fa254472f91be861318e403184791faa0a7c1848da90f010c2631c806308f2271c7ea829f06112546493835112f918e679c847889eb142c894447988f2367414f806309ea2854501892712fa0d442e786388f03479c4be44f588f2367427a4479853e018c23c8fd50f020c265458613142a25f44938a0d06a20c223c0c47909eb018c14f84f51fa911e6031829f1faa05e453b834308e20d646bc847912aa0d444a8895b229e1e024aace190a16283223cc9b108f226ea27aca0309ea285214fc95d143e257414f89ff12490a7e4ae829f05f225524aec95d1b4e34f44ae8a2a9b4f0a7c17c895d130134f6811892a95b32b6488049b39f4e3d3a4aec9b312ba3f544ff8d3c936725747ea829f05f23eb468389108e9b1d348bc495d82f20a7c307850107b225747e985051faa14d42e78dd292bb257414f860f14ee3f544d98d3d9a0e248a4d9cd07201626ca4aec29f05f2183c53b89b722523f52183c1051c6d0a7e14f8a1f060e34f46d48da7053e1aac4ae4d3d9b4e0a7c4ae8925042a350469e4da7853e28824b0c6290c22180e2a190d2861311dc3b7918b0e360d648a484f0860f0a7c50f8da71faa257414f861d0a6a18546dc83070c0611d4184460393662582183c305060e0c347a684750c0536e630e89b3129d369e7ea8179068e09941a183591b4d271e6ce8f1692bb0a7c50f8315053e25567d6891290b305e41a148278736129214fd01d053e3f5442c850912ba408c4138da91b722552413d023104d2576284902312ba11dc4e38f4ea0471854901501d862a21644c04db99e9e11d44e3c75f0eba1c5469a914b09e1216614f8d071fa90a7e80e89c7053e36a46ce8fd510b2407414f8d9d1b723f5280ec315053e36744bc49c7853e367450c8fd50c3a0c5414f89c71b3a408a807c2b5016a1aba4e3cd9d135a36744e38f4f0ebe1cbc8248994853f3f5418a829f1e2e403c80e50239366248a80ec9b72252271a14fcfd5062a0a7c4bc900f943236e6491861d1367085469e429f9faa0c540bc8343068e26cc14f892b04ca0d640bc8da6853f099414f49b382f209941ac89b31b4f3d3c3af875d0e7e34d478f8db907b2408a14fc351042a05e430a829f0d9617fc39885509b3b05e46c683471b3a369a805c6211411397e72f86389fab3f540318a249b4f05e41a38209004a0d0c1af8fd3090614542808da71b420ff27fcc5351fe3173c2d94fd5925a3eb45154fcb890a150c8ea4fad8b9e0a323c0c7811c653e9e8e0875e851b1854146872b0eb246843a5871f0bde0a2c662428d851a1d2c397873f200e0a446624fa5a2fe33124a1c161128534f63168d3d200d3e7623b850708be0f744174f89a03a1d227a6c9c106a2258278bc47d14ed3c363988fa29d131cc439249bd8042274a4d9c9bd136611e67ce84791f3137167d685b29b7b17e42784dad88be42e231cc5090c2e1cac31c877f1f5918e6284872b0eb21dfc389871f0c7219242d98d7386b23e9a146c5350bde0a3414a8f89198935166a28e40853f085414f484d8a12142c4264d6b811e02742368403083d331629a85b294ef05e47a5850114ee20b262dcd73208d2b661f691bc95530e4485e4aa3a04e17d2542d03d228529e63aa85351ff11c6678e87190b6129ce1ee840e940b393c1d249ff8c2a46ea4fcc6152341274e08781a493a30b5483049cb81261482031cd7900c5266e04e846885bf0b7c293491d87b237123a6c44907fd1c5e2e7874c8c03118429344f58a1211d417c84f50e2e1e043248db902c20d6487544f58e0a13d424a452b8e2613c227ac0eb062d104e1c6845b07b736cc85e42df8e521d4a031c2df13060f6c27a860100c60b7c20985050a5643d43c28729244e149a295d22113350f6e03189cb05bf018c27a86010826141448e8a2123ba1864196918f0eb21c7c395877f0e9627f43f8892d0fea117c2e7852b0c7218cc2f881b30bee0b7c78683db0b61258e395877f0c65247627a86010826141403189d113a60d4449589631239274e0bc861909ea274c36590210e0a07640d280eb092a17e46c349d38c32445450249d1a2b6180427a86190826141488a8a1e92cb1cac3bf8638928f11241fe494381d6069249fc621201e3642209c179082613fa463ccf51f9636ea428c7650e6e15b2408c4550a0a149a3dbc5390ab91806031860109ea25ec3db89ab133a) (ReplayFast.packedGroup 6 0x11a949c0af23754a461c78c5aa51f049c946c02104754a2e0f8815e877f0efc26a52898a82170a943d15f07f90ba617482aca50b0b646625281a5021662941c4b91ae14a061699060a4ff036c013527d88fa128493dc50121ae13ea93cc5a907ba1004678527784e60d1a93ac0bf03ed49ce1d0849ea30311448c04aa3849e09445518554a2130fc4884527188a211247874bb5839e2ed2937c1b7035e06ec5f95099806600d401c8ae6842f02b415881fd00560a2c12682e12132085a704d24f049a3822936c509210d364e31085071b2549ae8ef9048a00b11dc802525f88a2497a6cbc5d10c46365a8c2c2d1230949a615f8226a4cf0b4c119510b8876442a932c2d1050d325622083c698e731cc120824b192931ce639824518cd36f62848d350e2636f431952638c2e1caa762c5e51d8a179a4e7c90511ae08544674211841e08444e7524f8056493a930c02b0091497e16b85e495db04e40a08aeca0e7091c839525d81a6047292dc0db021549667f7827ea4af073419e8e94a4ab15e411a52538d6a0b82928cfef1b3d382670482e0a49f093402349e98c4227a2403c43f100d49360e78180a497074c0964b9b80ba016c5cd4e5197022dec7288b7ea493008c1d24e6f804a008c1818e4e915b06c4737811a915722b428488aaa48f08041668232a48b023c6f95243888e0df41e452419e360ec491fc011002e1df291ec43d0862149a910c539244148ee17382a6a4733a6c12d52378ba61434319523581ae04aa919c2d5047148c67ea802701f20c5a917c473224f449c24a522d8c1e182426b50078b9e18e4803522b88ba0e3c813c5ed204e153a75ed0e11d7a0c9a914c62d1ee61d7a807c42f0382403a912c7370f051bae375862ca443166c2ad4fdf9fbe383c7d15219869e1caa428c5370b9e18744aa862d048a214290bc0b5085e1aba662c73b198945168a285b09c6f04146d48e3694f3185453c50ef856643ba6d8cdb10925484e13d826f00c5031e0e180c71c0d39660198e58a347370411b4e77818600ec0ea8e76a22710cc1b983ae84130a0c13f82090b813ac60df8eb09f9316f48894e418a76170a542c46115093066056804a97ef1f74569c7f30fc218842858dc30fa91e4e2a08f348c3705e48d1409787b21702046c0970f261fcc04c80950a42186c046884a8fd7172c69b408d8faa0264046803f007a00ec316846d1e2a1d9460c8ca716ce191c0de8dcd0be905960b28e408f27025c3ee850b0fc111be1e68cf6812f1fcc04b86290f7e1f8401e803b06421fac3c584df1f9214140ae81d908de36ea04bc0970fe503560798498812f1efc3f086290132025c046803d00760c843f587db0f161f546dd875f0eba1d9c3818d350e521e4c0c581f102ae179c78a846d01d6174489e8bf716d614bc24a80d51c7d1e4e3ed803d0076006c088879302ae03cc0ec84990a5e0e24569520d8a0a212a901c7650c5947e62e58dc6a3cf11cc8084cc5998a477613282a6a38b1c0c6c851c39e6a09dc8e9471d8c461c728e0c071084945f630c917c8287035c0a15083806e420a6ffc0351bfd1b7e01a86dea37f159c7f68e11044d46ee1e8802d009141ce34d864f008e001c1114f09826e41cc1e78d7d0eb600540028f089fd3016c7f451a18a4e3e6c31b518f8c2a1caa8c5c2eb05c602828c3c2fd062d46160638e2ea3030b2c7ed517f855a0aac1718286a25701ac8955179813602742f2509fa13e2dba778cf8d1de2107a8bbc4d91996135a8b9c4e102b145b6303860901d145ae1d08558824746f401380f702ea121c0915167816e01da8a7c53d073e15628a6c5890c21452e23a8496a29313ec2808f07039e02828a1c47d090206228a0c1a701b2043a72fd1ed1cbe2a7a89dc02702ea486a89bc485070d048e09180e8a26326bc85e89c0a25f116c700500ba01606aa896c5050c6d33e61cf847f094933763149130996333e466e4c6da2e609fa5dcc189034d2ed60ea8342975b2eb46588bb9052631c25d6cbad05160a5c5da4bad975a0a3c6364cfd8a7a0e742ac4cf999f218c467e4c0d82ee3032892c2c50505447e74684fea23b0b1416585c2a22f0b1413f499b811e266a88ac31d13052f3e5e7813f026a2bb2882c1cb01be049a546c1cd0311256e546895b152d2fde60e852517ed0cd61a58334a2030b3c14350f78b5a09aa869c109094a183c18b50a1811e485a745c619222d20b64168500999711341e14cc982763a2a5a2cb4519920f346655075928e1402834c0a12083145c0b984fca05b3f543084a37946e142c519502386ea3f52809d0130ab540762ad860d0a7a14fc18c900b81fa009a7eac2fb05fa009a7a6cf4d02ae04940c44fa7898612dc3084f4d8246055a798c44308d13c5e16a82349dc332fc675833118693b5e01b90a09d5f116c2974e5f8a162a3271bc5190a4207a60b981e9034936be23b85111b5d3866699802701fe12826e9c12503ad36e6038842290ab040c18d484f8c323cc2426c84d10aa1444427465f8072197a6d3c1730a01036e06d80dd0c2111e630e847883df07bc8b64da58c2e3832417c509105d367622e8f829abf01ac0d34c0d891613f200fc53b04ee170c545801f02f244141a28d6d181a1fca00fc01f1a8b09dc69ec071055530362e58179220a141469b401f84ee14ec2e385c30896)))) (q (q (q (ReplayFast.packedGroup 6 0x11445bc8b8f210f050494f4fbb85aa179a2f1c02b0af21154227851d0bc62e142d483d125d6192c71486d71f762dfc5ec8b8917be10ac1b883e09f7317ac78bcb9104aa2e022f1c2d5089e178a740c2571f71398612992cc9c874b8c5bc813900763a042b1856717262e447df8b891cc203045c082b31c863be2730c44b05ae02840e68b771cc22f645bf4e8183f60894721d0b50d351b0e06092e08cff390c5c5867f047a092c71d8b808cff00e49718b79036204e421680b3264e2df485a8e810ce219b436986c30d160aec194832503ce07945bf830b0a4a080433f805b01160ad41618b811726094c9868f168cff065c33f8d350d8a3ca41ad82c3210d3a069718b79036200e408f811b095a00347228b8f0116073c15a82c317022e4c0608e80a16b4b8c5bc80b3027206c46be868d023e046c0f284ad019a39140c58b8f216a2e247df8b90a64f07ec12082bf04421a6c7128d7d264b3854006811a9c874b8c5bc813903624c945be81fb04820afc1108e430d362ddc6be811f095212b45c781cf1d814c965c882571aa54c8e2548520a64318c45c945e98ac617a283ec25717211bfe37f811e802706f401a800f1c2a387c71280130451003e006800f20f941c602e81ff20e24c7e11e8247263b015455c531b855e0b1c5be81ff20bb08a4337905ca6332e4c0488431087a2e2c98bcd61171d2326152828b049a232298ac46d17154bfe0fe82b90486088a930c0c9171610ac216842f08622e245c38b8f17260df42668a7e898b030455c80c516f203245c580a301224c545be9261098a08ea930c0a301822ae40628b79262a2df40489261170e4c5c11d5261818a2de40608ab9026e06c402e803301922e2c05183cf1e1212b49308b8f0c96193437682bb057a4bfc5c15317804a024c1e144c5885610b42178b89170e2e3c2629242a62b06c415c8e4ca62704c409b812716e94c46158828b1c114bce25484ad25e505260df81bb036a2dd45bb8b79029202d455c530f9a624c362bc8b90a61707542de93098a02148a983ce4d16f94c162d48286a607004c1114fb98afe3ee41e153018076030405042bb80ba0aec70a4e6b85660ae45c08e6b16fd4bee2b185e6a5eb11142904fbf807210ac02f80b31f7e3afc5c68b8f1dd62e0492a91571c2a1bb4712868725f6118497c5157835a06c40d78b7516ee053425e80df02513efe05981d906e600e4215805f00763bac5c0925525ea1bc470a81b3036a06c40d78b83171e2dd45bb842b0bd62e4c6b68fbf0b520f9427581ab22ad4bf622885e4a5eb10ac1b98e130762158c97e8b8f25ea17ac04880930bce2e4a97fcec917254bf621582d906e6384c1d8856303b217ac5c98ec906d54bee215805f16f6015c11e82570bd62df45c990e1212e2e0c2b18ec89d7f017c5c88eeb170249549738b79016610b401c81b50a4a198c3768dd50d0e3afc97c80931be5495615782b105660adc5bf8b7d1726080412b92549d7f4b9c5bc8525036a017c5c88eeb170202cc216868725f2015c11e82570bd62dec5be8b9303f643848388ebf17054be609881e6a5eb444c2568df3251f4b2c5ba40b5a5ce00e45c080b5049a00ac025864b0db24a3c5be82b325ba2e4c228844b171e2e247f29113037e06ec2548b751f6e2dda947d2e7170202d4126802b0096192c36c92f50ac64b345c9845108962e3c5c49113095a2dd45c6814b251d4bde1458b7ea5eb396c5c4844b25dd4bce0978b749cef10e473b8b8ea5e3004c11052ef8bd62e4a976c5eb17154bae057804aa5d30d8c5c152e7879e4b9655c92e39aca2e32970c25300a9426e02e909aa58f06b40da81b1171e4b1c5ba529582824a5296fc05d00be2dfc5c4843f1f814a5611387791be2000c94a423f847e2dea96ec0b50582091c96dc3cf2215201e20b88069cef10b473b8b8aa5b337345ba52d78aee2e4296acec9170606e48638b76a5a707d409352d197060d9c5bc52cf849a2dea966c5eb17014b260e892c9025a12f45c652c9a5922ae4965c14d17194b260e883cf171a2e2c963c4bd1d814b161208b7aa58718c45c152c189822e321b7c56706de10ec1db52bf899a4af63188b8e8adf15d42b74e2180d606aa5adc1051f25132e2658b5b079e33ca265c3cb079a2d9225ac4bf096a1842262c4c5099637025f8c263047121a658a813b17e1208e0558e20903b134430848139026207443880f110d1207607680ef121d204e411881301e620725eecfcf17b92f7e95e8bdf08162e2a95ec40d080e2e22067c0cf1bfd01a60528068a577092402652b983f6390a95bc43d0ee92cf6633824f167924964bd8925042a28727a2c4751e8a13ba95ac0e5030143c630c903696bb0f3c1e58b5ca09b0e9c1bb84229d3b11ec8ea4b419d3a108a58fc45f0a5d2b0e30a904c95831824306858e957f2b0458f8abf05162b0a58fc28f05262c7a59fc60921e12cc659885ad167d2b065608b1d052e2d02959c02500460c0a958c5390b1e16642cd9246a1ab0e8486a52af8c42477a926c0230912140492684faa3bf477c8234f8b884e108c1c483d91f154ab60f881051f554aae954827313414aa6013817f24354a9e13b90c5254b0aac951c0bb00e94a861aa872aa53f14940da81e6a53b0b5c2e1529b863e25ea94cc4f91acd4a5e10988669bb7376c2a752958c96) (ReplayFast.packedGroup 6 0x1124731930116fa0b2c2b38b92843f030c6b041c78ed22e045c58b8d1f6a15dc97741c38afe2e4208ccdd520a5014e0d6811916fa1b345c580af038e087c55c92e316f2070c5c781d303aa073c5ba8b8316ee391415f805b00a637fc22b88ac80a7087c55c808f00a5070e10f8ab9011e014c3668b8b043e2ae49718b790a4a10bc057811916fa00dc0d681c316ea07440e58b8316ee0afc02d8de083871b345c5842f043e2ae49718b79015e070c5c3811916fa027411281cd17060afc1ad8563078e3e342548b8900be3812112c11916fa087c55c8b7b03f62ddc3668b8b25c62de4292842f03862e1c0d6809d1bea090433886731baa1b541128563078e3e342548b8909da144a10fc1c70d9a2e2c05781c3170e04645be809d07a22e345c28b910a3a3b1c75b85630aee12a42608b8f17262dd4748932d0582004c7f48b83039a2dda0e3c6cd1716071c2158b89085e2e3c0e18b8725062e320e3c6cd171602bc0e38b79043e2e0c0e88b75027207545c78525039a3914456421f8d9a2e2c057821f056a2ae41adc11916fa1b345c580af06b606b415f93330ef10d6e3668b8b015e070c5c3811916fa027402f805b01022e245bb837d039607345ba8b83002612a41e042b5838e2de43668b8b015e0ad402d8003001a2ddc0e581cd16ea2e0c09b90ed1e010ad65c881c716f21b345c580af03862e1c08c8b7d013a0ad45c985770a3a2e141ad82bf05722e0c5bf81d51af62f645c791bb17be1494232435b8d9a2e2c057821f02322df40d68e64856b1b345c580af043e04645be81ad0582380c1218b7a838f1b345c580af02322df40d692e3038a071c55c8b7522722e0a057c0af01660ad210fc563043e2ae49718b7903862e1c3668b8b02322df404e808f07860f1c7c6837506fe12a45c484211be6017c7e78131024a2dd48418b83039a07545bb8503171e13b451e421f8ac6070c5c3811916fa06b404e821f07863e341ba8b89170a017c01682491cb1087e08c8b7d057e087c5c18d7b1ca60d6a0e1c11916fa070c5ba81d117060afc3668b8b038a2de4059867f15720f3c2168ed10ace390c5c94ed1849218ea721c09d01364bea33fc1c316ea2e340a6924483930f2c76841c38d9a2e2c216811916fa06b40e18b79016607242568b8f03aa073c5c18b771c8a0afc02d8dff026204dc9228ab8839307245c186cd1716070c5bc842d01663c2455c811916fa2dec1208e4283931b345c581c316f210b40598f09157219fc5bd41c38d9a2e2c216811916fa4b8c0e181c9038e2ae45bb8b8f170602bc25687709d2310e45c3843d086a2e4c5c4837d2199394e333804c9af7071c0e88b79026e2dd208ecfef050d046608c811d16f24b8c0e2932b1571047608c811d03b235ec55c825302722dd40e8836a9af7050408cc11d02323c5a366c09d011e11b208cc1190d6702c405682b5a5ca2de208cced90cd20ad4359864d1af62ae43668119170d1b3697182d9215a0daa08cc11d0d9a162c5c98119256d1b3604e809b047600941e142b585b2047499a8e91056a2e1c5bd82630afe34c45bf82b11ca50ad67488ed90cd242b45c18ab91db21b340d682b516f542b60d681d1039a07545ba8e45215a2e3a76cc64b1af62ae4748d07d023935ee08e8b9104aa2e045bd80ad249d23d612a8b9086b7071c0e881cd16f235ec5ba42b5815a0ad4704835b05120a2c5bf832d196d09a61e38b86823b04749988ab8823b04740e28b7902824ce408e81c516f202ac0e58b7703a22e0c99a808f0136011c32586511c521ad4119924703f22dfc5bd8e9104d23b645c0481b82762ae2262c13916f10476047805516ea2ae42628b75023a2e32262c13b16f2071c5c181c9171e13149979320898b2de40e38b8303862ddc99a820304022dfc1a4833103da206a08ecab9266a02ac09b88f517264cbc1008b7b16fe00ac023864b0ca219a435a811d17063a44970411d835a07342628e45023923d655c92f511ea4ce60158b7a91eb04dc99a80ab035a4ce4023800d11e94ce69968033266a06b40558e271b962ddc16181cd17054cde0288ab8a66b08f404780551d054cce11e9331811e015295bcb7503a2074c95b4e839d062ae2997c09b261a08d2970cb9125c22e02996c14116f20714995c13b16e94ca60a08b78a5eb10ec21e8437170e2e3c9418b88823308f408c92f4a63b192c3348f00a5eb2e0c97a8b7903924af297ac1d9172209541b54119839a2ddc02d907d15724bd408c8b7aa5eb0adc78b52e1811e15e476d88fd055535ee6bd8b76a56f4af45c1529f9d8e2e1208cc1c703aa2de495b8b8e803b08045bf805d16f608b45ba929f05a612b45c781d5095207e42b18043098a2e4c21d801d25c22e2408c8b8b1f8e03245bc8b81049a1dd2970c20104060b4c0ea90a109f2433a00ecb7b16ea12b45c781f9003a0284221844917162e2498e811986e600e40158e5b0c821b6c08c863c898b4c341008b7f16f612a4012801d216a2e1c2568b8f08a235b40ea84c522064bd4065529f84022dfc5bd84a9004a007415e8b93210e35b45c784ad170e162c85ac44f0791421e15e8b9305622e0498684c49f7707440974e83849e2dea5dbc0c51d05178e0579086816b08f416a845504ae09542bc8ab917022edc5bd802b0bc62e1c1e792eb0c9e1a347dd809d016a)) (q (ReplayFast.packedGroup 6 0x68c5c3844d171e06ec3318dd51cd9068e0d18b8b025a2df400a83b116fe07fc214803701be2ddc02d8081019a2ac40ef8b9308a2112c5c78b890376144c0458e150efa19e470985650ad2417c889832f066612ac6a141df83fe10a406f8b77010241ac2b3869f21361b8c0dd863f171e0dcc2248b88834700541d88b7f0852024c1a48b83025a2df406f8b770102110474c8443170e2e4c5c785670376426a00ac349170604b45be80df01c602bc2b98b8b088610fc28192c5002a2ae405680ab17020d8c5bc401596ee02bc5c5843f1712110c5c784ed08822e4c9718b79034602c45c080151dd6164a00ad2e316f22df40578b8b08822e1c2b388bd03be215c00a8b7a876310a40968b7d01be2ddc04083b1037606bc5c78b7908a2113422192e317262e1c5c58ab90ace4b9c76843b188520d245c1812d16fa00dc06f8b7700b6020404586631c2a199433c8dd51c261bcc2c08b930762111c21f8b871716159c31f801720d608fc1b28b808c7f024c3a38ab9259637ca1d8c0df16ee016c0408429025a2df401b808b0cf219943798581172638547098349170603340108b890c7e0a1c196905f171e11345c3856706e64b241d8463f97122e4c214805b010200dc33286f31c2a384c2d48f550c7e13b45c7844d08862e1c5c5856706e60ec422e83e08c7f10a401183e507c60dc420283a51709160621480cd0042113c228844b170e2e3c5c484ed20be0dcc31f4349825a2df401b80df16ee016c0708081019a00841ac81b9069215cc2c086790da610a42278451089619945c38b8f17121bcc276905f06e60cc433e83e48da70d2407180e10da61b562b78b908da7179c1a444b5a16a12d440e45d9899a42d22c0c3490ae6037c5bb81b9025a2df401b805b01c60384040802301161b545c785d9085a10ac5c38b89099a160492145d980460384071834901be2ddc0dc805b010204b45be80370ae6022c00d80530852028436a8b8f0d360d640108b8b1cf2030c5c08ab9048e1b4c5c384331712179c2b1869516fe16f42ec46d588722e1c369c5811dcd15ce00d8053014602bc050844517150d2600d805317260d2405180af0ae6028233ec5a90bb22dfa1a4cb93069204b45be803701be2ddc02d8081037219f43318dd51df22dea33ec0e101be10f421d8437171e2e1c5c48d8b24850d265c985630cfa18a41a48b930c622e3c353d2710d4b014c290434981be2ddc1ac812d16fa038404080210bb20d245bf467d9726037c5bb81b906b204b45be803700b6038c0708081019a008c01086110a8217645bf81ff066219f413685ad171219fc045867902da13ac6b792bc8cff038406f8023087a10c421d8b8f17162e1c6c58d4a8cfb016c04080cd0d4e1a8c33c865d02da10ec21b84eb170e36245c445d986860a1a1a4c1b906b200dc02d82650662414c1a489e11c4a176470a46778da63a7a2b9cb8b08864af2096c0e301c2008411d812d170e148e2c2858d0c2104b607180e1004208ec0418b930466037c5bb80810ae641f455c8677025a06ec5c784431716148c9664677815a3c5a31fc3e5065a4c12096c08320fa2ae45c9843b007208f402d812d0b7515ce07180e1004208ec0418b930466006c02980a10ae62ae473080c3171515ce00d80530142028c07180e1004208ec0418b93087600e4119823d01be2ddc02d8081025a15cc2ddd3391b9515ce00d8053014206ec0d78b8f16f23f1c7ed92cc825b014c098812d0c5218442b98b908b73014c758812126462e3a2c1c8f50469021600d80c31cf5020604082af004202145c982b71702148e47a8232810b02041578021010a08ea289c3cf1d7e2ae2042d30d0101020e2c1914c81030abc5be82c1172602042f28b7d05722dfc15f8b8301060cf4011801b237a02041608b930042014c2dd8085171e144c2439133099e03a2289d30b0916148a042cb7d05722dfc1608b930b7a2e242d482bf1706020c19e8b77065a0acc5c0808100363f745bc85b91716022404280cd00461494276905f0cfa1bcc36a83e50a260dcc2548a7f170d020e5be82b31702014c1578081057e2e0c00d80a105722dfc01082eb1b3d02065be82bf17060abc029836105822e4c2258b89089e2e1c1b98451171e0ae45bf82b317020afc5c1808301020334196833d16ee417c33b8b7b03f618fc0158ab91dd62e422dcc2c11726014c2228e6a896b112c2dc8fe6840b19fc1018205096a2e3233fc025078919ce16084ad0ace4172024c0af23762e147278049079e2e1c5c88b8d1b4615fc25a83c488cb091c60c401596fa07ec5c3906b0d361a7c6ea8d7d0dc600542328b8f095a4a3a232cb7d170e07ec835869b1afa389421d82c1026200dc9718b79043e2e2c0578b8d029a455c9928b74802b10ec1608567006e4b8c5bc83b7002200542328b8f043e2e2c057866322ae2e32232c131215e4a3a22bc2cb1c5d0d6e12c82530b250af6057836316f206d46f185e2856b08942248b891cb61b8c32983cf015e2dec015835a84d72dfc0fc82bd21ed089605780530ac6089455c83cf056a2df4163825511fa412c11a82ef16f62dfc228844903f20a240158b9317120af42d6826b0d4a19341adc24f00950ad61128ab90ac602bc0298567172611441658ec91706028415f803d16ea06f4726422580a64b8c5bc8fbf1712) (ReplayFast.packedGroup 6 0x1acc1d88b93002a2dd40db805b010a2e1c04080cd00a6387c25484ad171e114429041bb81be1acc1d88b9301d22df400a8b75036e016c0428b87006a020400d802100a60cc432e877103760ccc33a86ef095212b45bf832d171e160414380a10b5216f45c4837307ca13ac8504331810a2e1c00a8b750036014c214842d01422e2c061816d9f8e2ae43a88b7881bf1acc1d88b93002a2dd40db8085170e033402982d705a22e0c5bf833101be06ec0b6843909d638b45c743b187922e0435983b087930f2404f8085170e03a45be8567002a2dd40db80cd00a60b141648b7f170607fc98d83310ce612a43b68b8f0d2e19d485b816c879302145c380e916fa159c1a483b1810a2e1c21d801516ea06dc040805b006a198c6ea80e916fa159c114c22903f62dea1a4c085170e00545ba80cd0036014c05180af01422e2c221843f171e35fc5c440e9804203a41a486b317020b1c2c1434981d20d241d882cd05a62dfc0dd8b82876303a49464349810a2e1c010843b17260b5411d40e980420d24169823307622e040b0834905a603a400a8b75036e016c0428b87006a02049868b9320fa10ec55c86ed16f6192c09d924e8763008447a8e3481d3021400a80210d6615cc5c083b101d10d260108b9106921acc5c083b184aa38d21a4c01516ea2e0c5c88579172602145c3843b036e020402d80cd1c3e12a42568b8f03762dfc199832d0d4e4462199c01516ea016c0db8081006a3c2a0ddc01516ea016c0db8081006a1b42074d16d1582163c30580e881c703940738522810b02142268b8f002a2dd421481bf08822e2c05780cd0102111c5c4805f1bfe04c40498df31035021600a8b750102008c02983c1078612a42b181bb1716038c55c92e3010a030c5bc80551be606c411e822f02621bfc5be40e381c62e0401183c1090e12a41e1801516ea03345c684b9171e06fc0908d7d02761acc2b1801516ea02048398b7d0a46162c0728b9316ee10f47f440e383762e2c00d805301c603243b18457263106ee01183c10376077e5c784b9171906ee05780230786158c1e08487095200545ba8081019a06fc2178e1f00b6003c5bb8b7d01ca148a0dcc24708ca068e003822081c700545ba80cd0046038c16382c9058a2df45c18b7f07820f0c254856320a204b6337905281c700545ba8081019a008c00d805301424c0405180c515722de409b81b11bfe016c5bb80e501ce1ddc5c840df8cee19ea00ac081019a008c06f80e101c62ddc02d8015037204b45c982cb05ae0b4416a8b8117062dfc5be86b3066200dc0dd81a3170e17645c784b51712417c21a8dee834700540968b9305962e0416a8b7d048a0b445bf8e6d002a04b45c982d516fa00dc06f8b7705ae2e0c1688b7f066207fc1658b810d6606e404f805b0102033401186971c4a1a8c33a8e1504da05b421985a9034506ee0968b9301c6038436a412d802a04b45c082c5058e2dfc5be81bb0d2e077c2b1905283bf06ec34b8015025a2e041638b7d058a2dfc0ef876d170d077e00a809f1d1d06ee06f8b77002a04b45c082c917060b145bf8331058e2df40ff81b9013e020406680230d4619d4136816d0b5216b40d1c4eb08062e22096c0e301c200840968b7d03462e1c0dd8523046d06ee0d18b87025a2df400a809f004608bc1e141a3819a037c5bb8015025a2df41698b83059a2dfc19881b90d66016c04081a3157200cc21d808b0cf205b427582d90bd618c45c5836b1aa22e3a0d1c015025a2df416992e3135104b600a8091263e06e400a809f01be2ddc02d8081004604b45c7843d03462e1c76586b321362dfc16790cb1705068e3598567212e2dea096c023025a10c421d8b8b03462e1a096c0370d6606e400a80df16ee016c07180e10102008c3318dd5025a2e0c0dc80df16ee016c00a809f00463aec5c38567219504b604f82cf16fe07fc835812d170d06e600a809f0122037c5bb80e301c2008c00d81bb035e06e45c78b79170635b49718fdd05a62e4c55c8b8116fa04b45c392dd262904b62668b910ae20f2200ac01b00a60054050812d16f23f1c0ef8b93176e4b32096c1df172619fc09641a3899a352a096c0df16ee06bc00a83b1170e008c765812d16fa00dc06f8b7700b6020400d8053002a0284051808b0cf20ec45c383331712068c1a48b8301c60384066802321362dfc1b0832d02da13ac20185bf0c2213445c8857b07910ec60ef8b930346006c02980150142028c1a48b83025a2df401b80df16ee016c04080cd0ace10ec2818b79035e022c1d88f1b0efa19e45c78017076e1444754816c8a07028c9718fc709574b9c8858ab88667077c5c984370036014c00a80a101460d245c1812d16fa00dc06f8b7700b6038404080cd09562e1c1998d8b06c22e3c19681bb1bde417a199c1df172610dc1ec801b00a6005405080a306922e0c0968b7d01be2ddc0718081019a0ccc9848b8e8957077c5c9812d16fa159c0d1801b00a6005405080a306922e0c0968b7d01be2ddc04080cd08660ccc5c783b1035e2de49718fc725ce18ec55c43b1a5924902199c03700b606ec045867906c20cb482f41a380a600540968b7d047e2e0498081a283bf03840718015172215bc2f34015802a08f40968b7d012601540d1c249157100560968b7d002a0ec45bf8429006e037c5bb805b0102))) (q (q (ReplayFast.packedGroup 6 0x194c0dc408b810a2e1c0418b7d25ce006c0288b93001e2e3c8c08b8101164b8c55c90ef0ac600545ba8081006a04b403e80c706623acc88992d51711022e0288b9301062df40078b8f003608f40458b7925c6460455c82471701022e03e805117260cc40078b8f018e04b40428b87002a2dd404080cd03623c2404586dc80a3003c5c7807d018e04b406f8b77010a2e1c00a8b750102033400d805301ce2e047438b8b01d208f408c8b7903623c2455c9301018211240288b890262017c36e411980fa003c5c780e7170204b400a8b7501062df40638081010a2e1c2b3801325d103a603e800f171e006c06f8b7701ce2e047438b8b010a2e1c0418b7d0ace031c096801516ea020407481b116f24b8c25540e7810a2e1c0418b7d0ace003c5c7807d018e04b400a8b750102006c11f80e903622de49718f1315724b745c5407d825a020c5be8085170e00545ba808101ce01f40dd8b930ace004c5c182c9059e2e045bf823f0bd61a545c5869f0dc63fb41b78b891a9a2e1203ec12d01062df40428b87002a2dd4066807d0d662e0416582c502422e4c5bf86710ace04620ddc12d002a2dd404080cd05ae0b445c18b7f037a39ca073c12d001e2e3c06f8b77002a2dd404080cd09f22e2402f80e703762e4c16b8b83037a387a0ddc0e701be2ddc0078b8f09f22e24275812d01062df40428b87002a2dd40408567002639a45c185ad059e2dfa073c12d001e2e3c00a8b75019a01f43598b8105960b140908b9316fe19ac37780e6825b020c5be800f171e02145c38053095204b435980c71702027c16582c50a362e4c5bf856720a6422c073412d810a2e1c00a8b750952020c5be800f171e020400d812d03622de497184b515722e4c0dd8f1317164b9c124910a8377027c881412d802a2dd4254800f171e0204066812d03762e4c19884b5098a37fa0ddc12d01062df40428b87002a2dd401a80810ace06ec70a8e25045106ee0078b8f01be2ddc00d805300be2e2422484f921420282096c00f171e037c5bb8053013e04b402f8349171104b60968b810122020c5be801516ea00d404080cd1c2a37fc712813103762e4c1688b7f1cda08f41239336837702145c380810ace08fc113412d81062df40428b87002a2dd401a808105960b145c98b7f0ace01746e79052811704c402b8ab88107003c5c78083059a2dfc16a8b9300ba02041638b810d6600545ba803505a62e0c0de86650de6039c04f80cd00a6022c5bc8ead0805039e06f8b77010a2e1c27584f90ee62e22045c083059a2dfc02e8081058e2e04359801516ea00d41698b83037a199437982d51726027c0078b8f01be2ddc0428b87011612a422b8d67171213ac3b9408b81060b1c5c086b3002a2dd41698b83037a0b345bf805d05aa2e4c048800f171e037c5bb8081019a1b740988d5b259a05dc6a88b8a8107037c5bb80e701ca0084041808b025a003c5c780c7010a2e1c01083c915720f3c0dd8563076a1b8c3298233010a2e1c1e7801516ea08f409d804c837700847dc8234811704b40078b8f01be2ddc0428b87002a2dd40408021095206ec08b808b17260f2455c813716f2115c5c486411f72158c11a408b802a2dd40dd8117001e2e3c0638085170e00d404080cd066211440458d7d0b7106ee09680df16ee039c072802103762ae41e480839726020c11d43c98042398411941bb810a2e1c00a8b75095204b40078b8f018e020401083c9037606c40de92d0896b1144881445788924a621e4c00f171e037c5bb805300be2e24224834989f2146a0ddc0350cca196c37180090476158c3a3412d801e2e3c06380df16ee00545ba8081003600840298b8b1e26110c5bc80a10362030c55c8137025a12a428d84f91712017c99c865a825b003c5c780df16ee02145c3801516ea020406686dd0cbe017c1e68b89170a13e46a640c78036014c05180af0142110c5c5400f8042003c5be812d05a608cc06386b31e2d031e06f8b77025a00840078b7d05a608ec07380e5010638c45bf805d1726158c119801516ea06fc0428b87095a00d404080cd00361b743328fb90dc62e2c3b58b890272031c5bc412d801e2df4010812d0d662e0416383490ac6160a096cb83010a2e1c066801516ea3ac4336800f16fa06fc25680350102387c15d8b7f059a0cc4990400f83762e040428b8707922e4c2b3812d002a2dd40df84ad010203341a4800f1c3d04b60428b87002a2dd406682c516fe04b475843c983762e0400a8b75037e02145c384ad0102033416585730662387a199d2e916f10cc606f8b770046008402e805f16fe0cc45c441bb802a2dd40df8085170e12b404080cd0d6606ec55c92e316f20f245c98333080704e436e43338042017402f8b7f17120ccc2de926487931acc00a8b75037e02145c384ad01020ec62b3823f01d10cce06f8b77010a2e1c00a8b75019a0cb419e8b831d621b3c78841bb8d6606ea198c44b0b7a0a1c0bf8402837700545ba808102db06fc72640e99e3648fc1db40df81be0ec45c980e916fa00545ba81b70102014c165857302da4c047268ab882db0ec45c9801516ea06dc02d8085170e00d4040842908961144222866517122e3c5c586e306e612b428983ae81bf2e0406f80e916fa02145c3801516ea006c02981bb17060cc4214842d1cee05b405043319702) (ReplayFast.packedGroup 6 0x8f40258b7b0ca20a2c929414981862ae45c283cd00fe0b345bf807d05b223245bd40b58186094455c407f807e014c03f8b8b1c0e2e240a480b5170d052603f8b8b007e014c73d40b580fe2e2c98b807f171601f40078053018e2e345c980b5036a06fc5bc8b750296049a05ac2b706e610cc02f86b301862ae4019800f00a6385470980b525e60eda05ac2b70d66017c0618ab90066199437980af8b9a119c20283e080ff2e4403e807f0af24bba03fc07f170e01f416c8053259a02bc11a8149209502be03e82d9259a02d45c9407f80fa4bbc029844f045101f65c08b9100fe02bc5be82c70afe01f2057c0c3157209245bd821b17162e0403f804102da030c55c8053015e192c6f892ff20da2dfc5c9844f1ccd02be0618ab9015e003c0298e4b026204ec0e38b8c84372e046aa807f80fe11b403f8b8702da014c5c5821b1712087c5bf8e671cc62df401e8b7501862ae472d86e30ca60f3c05782250c820afc5c18363159e4aea112c1b1037a0cca10fc21b17122e1c5c5807f00a6087c7318b7c843f05b40618ab91cb61b846ea82490d29086e5c5807f00a6398c5be8b8702da086c5c9821f1f922dfa10fc42d01862ae41e780af05723b4210dc0c315720b0412480c3157202bc96d407f80fe079e0618e8280ff05b45c380c3157201fc5c580af079e079c2258b891cb61b8c329804d06d24ca20f3cb8701862ae403f8b8b03ce2e242248b8f16f600ac10f83690c9e2de434685e283cf2e1c0618ab900fe2e2c5c883d9056a114a03fc16d03ce10a404f80991722030c55c8053018e39e421f8b9305de2e3c5c49339051201fc5be821b16f501fe03f864b1c52089210dd06d2182086a03fc37300fe0edc36d86a3044b38d4923826a80ff030c55c84ad16ea01fc8648b7884370a240fd821b0a9a169a0f3c09f01322e440618ab900a608f412a8b7b16fa00ac0f38b9320da1a7c6f886e30c9643245bc821f171639e421f8b8f17121dac7f6807f16e9087e1e792ea83cf030c55c802b001e014c063845117162e3c9798e7082db05b410f8b8682db158c0b68b8b2222355c7c6842482db030c55c82bd16f600ac11e81e716fa158c057822508521134223844f171e2e245c982c105922e141ba83c5171a13040b68b74859311541e88bdf06e24bac2e6864b0dae0f82112c0c315720af45bd802b03ce2df411e856300a614745c283d125d6192c6f890e117060b24114421f83ce2df415e82e5043e2e2c0618ab917222dec015823d079e08949758b8f0c96193c6f8868d21c2178c19941c7838e2dd2162d31316f10af60f38b7d0ac62e4415e8edb05de2e4c04f82c50ace2e1c28e8b850b423e34749833117161094888433181862ae41e88a56857b079c5be82e3043e2e2c14485631722030c55c85a10a9a0af45c383cf16f6090c0fd802b25d6086c3498650857b158c0f38b7d043e2e2c0298f8d0452113415e844f17250af65c78b890856017c0618ab900660b0415e92c284530104050421f80a6031c5c985670ec62e1a0f3c5631722095416388fd05560bba061c0c31721071e260812881874b8c5bc822916ea00d40d880c3171602bc0e3825904ae2e045be8b7b0272495477c869b1baa35f4346811b03ce003422c8662838f030c5c580af25c62de41148b75036200d471d8b8124aa087c5c98331170e15dc7c681c71712015c5c78fe50a4a1a1c97c4331a5c62de41148b75027208a45ba92e316f2030c5c58331095a2e3c254821f17263efc5c4844b0d490cc69718b7904522dd40618b8b015e38ec5c09255085a381471d8b8124aa08a45ba80c3171610b49718b79036202bc36f821f17263efc5c4844b00ba00445bf83b705a216f42f4421f9c762e0497680c38662031c5c9822916ea4b8c5bc80c30272087c5c7843d16f606c401a803b00a61acc92a8d5304ae2df477c93271c4a2e0c96f8e1483cf1acc0f34349a5822e1a198ceeb170108fe718836a8453003c0298b8d029a049a0ddcb8716fa0acc01c80af0852003c02985eb1726112c2288b89171e017c1b985130376003c02981b5037e2de45ba92e300fe2ae488986e30ca601340988126840b06d45bc414985b22e4c2258b8908a22e3c289837300be00e40578429001e014c1008b7b16fe0ac40a481bb9c2a384c97983ae8293027c029814880fb01f45c841b99f6a2e32096c8f521e5048677f8b8e82334c445bf40e98a76157a073cb7f1fc22dda063c0891722111422a893d1f8e030c06380df97022de455c8b7d0ea22dd415982510d66003c77f8b8f1d2206d494a856304b61692063c0910af2179a045d2d9157102262228085819211b203fc00f00a612a403f812881072e14040c41708d101fe0a58b8c80fb0954102823480a306245bb4015957201fc043808900a2014c00a82cb1cf1014601f9306802b2de455c8b81002a2df455c813700fe02245c88b7b0af2382469892f6802b01fc04380891c99003e0428b8701be2ddc007843908662e3c8638b88801f037c5bb801516ea0204066801b00a6003c5c7812d00fa01445c9833108a202840418b8b1f8e3a1c0618b7917022ae409b90b2810701f40078b8f00a22e4c19880c7025a00545ba8081019a020c5bc81b10805020e0288b93001e2e3c0418b7d010a2e1c040801b25c646049738ab91702022c37086e31baa)) (q (ReplayFast.packedGroup 6 0x12a47638b86801b00445ba80090146030c55c8013170203145bc8137001a2df47558b7a801b00445ba80c3157200240098b81018a2de409b8b8301462dec01580490eea011c006931c8093030c55c8b7b00560024096801116ea03145bc813701922e2c0de80a3006608f471a92471722080c5bf857d05761934024401381862ae496780c315724ce40088b75170606f40618ab90066002405180131c15005e0618ab9005a005a009c01316f5005e00480a301862ae4007805300a2011c7e382c480272e0c0618ab900222dd409d80c3157200340088b75037a0024051811b0cce493a008c00901862ae400880c516f2050400880c700262df4096862900f9004e029800f024e002400880c5018e030c00b80130db2002400880c516f203245c580c70952028c0618ab9001e0f3c2168feb22260ed45c98b890ac62f645bf82b90cbe06d4090407d80a6003c09380130db2002400880c91716031c254809101862ae4096856316f600ac03e906109922e1c9308fc480fb00240618ab9002204b42b180c91716031406384a9047a39c400bc15f09822e1a009c009002203145bc80c91716031c05180c31572003c029864b00262df40968629171a130425b8b871b820f3c71a9313047a0132009c64b01862ae41248009002203145bc80c91716031c05180c315722e342608b87079e05040264011818e0d245c0801316fa0acc0618ab9048e031c254807d0c961b646f8801100fe068c1118017076501fe0618009001e014c96980ca802301f43258b8100262df415980c70952030c55c83cf17162e340d184bd00222e3a03ec0c315722e040098b7d048e0024051800f00a6049c098804d079e3f1c06f8b908027003c0298127018e00240488013170e13242688dc1038608ea009c1311702002405180c31572004c325924f16f5004e36c80c702622e042548013171e01f415b82b117264c3c5bf407d81862ae45c08009014600442b18d31009704645bd401188721b6400480a301862ae401983b5076e0f3c0088fc7040a1bb2009c0c70952002404880c3001e131c2678eff1b823f1c973823b085a158c1da400980fa00245c38013171602040048b8701862ae40258b7d00fe020c5ba81bd1706014c0208fc116fe02bc32581179be23bd2041c083018f003c029812e815f020c0098b8b00122e1c0618ab900fa012c5be824700a24a7a041c009170e4b040048b8700fe2dd40df81de80ff01fc5bf8013171600245c3804100fa014c04180a105a24bba041c07d00122e1c0098b8b0103113c977407f80262e2c03f8009170e01f40258b7d0566030c55c82470d6600cc02e909b1c2a158c3268051170a0dd477392ee80a300b41e892ea8027031c0048b87088201040618ab900fa012c5be824700a6020c0408fc116fe004c6ee86f0802700245c3844100a2158c1e1836d00262e245c980530082020c0408fc116fe16b403f83e1080a3ae2045c1b116f101460098b89172600245c3844100a6010404180811f822dfc2d6804b16fa07fc03f807d0566030c55c8247001e1a5434b86a30dde09b4196846b080a0f8c275816700a1020e0098b8900be020c03e804b16fa0acc35980131712017c0618ab9006601fc33286f3172600245c384410ac60f0c1b680ae810701fc03e804b16fa0acc0618ab9048e1acc3bc40819706110402981bd03822dd45c784cd0a41004e0048b871f1a158c5c98081170600245c38d7100fe01f4359804b16fa0acc2548013257e2dd2040c009170e0df4220807f008201f40258b7d0d66014c7e08b7f1a963e342b19071171a13049418b75037e2e3a03fcb8d085201fc5c7842f262901fe97a8b9300122e1c25c92d71fad002600780530012021c0414009811601fc5c580c3157201f4359804b16fa0acc12381a3018e2e4c31d83cd170a002408b91bf171210fc04041178262003c02984a9022e0522004c04b16fa01fc5c581a301862ae403e82470566089c6f8864b0d3e1b8c04586b3171a003c029804700124b1c1db8b79095204a45ba81bf171e110c8814129829604a2045c00f00a6020e0458083095204ba0d1c56702d9020e0d1843308722e240418b8e834701fc5c5807d00962df415986b3076205b2041c07f1716110c0618ab903460f3404141a380fe2e2c03e804b16fa0acc0618ab9048e1acc885816d818e2e4a045c07d00962df4061808a80ff0eac03e804b16fa0acc0618ab9048e1acc02992dd03760f3c2168b930c76158c03f8b7f05a2028401e8b7502da1e1c0198e151cb238940d1416d837a071c5c1407f80962df40618ab900fa091c159842d0d660f3c31d856325ba2e4c1d581bb00fe2e0c16b816d038e3b8c5ba41c7837e3b245c7416d80962df40ff805d085a030c55c807d0566091c35980331bad01fe0258b7d03fe017421680c3157201f415982470d6600cc03f8dd6829304a45ba407f885a030c55c83cf00fa012c5be82b3048e1acc0078053037a2dd4110869f1be2192c232804d001204c409484a91df5012e03f82d5172601f49768b9100fe0b345bf82d5172601f40258b870afe3e345c485ad0291012e03f82cd05aa012c0b68b89100e0ddc20b8e41074905b603f82cd16fe0b545c985ad00fa052635982d9016a3942025c07f059a2dfc157807d01862ae45c2802d079a052435980c31572) (ReplayFast.packedGroup 6 0x18022b7cd710782113479d8d4b05e20eac50884770ae2397c312856f095e29ac3868d9b154e185489045719ae2352c1e0844d142211dc04f8a7f0756141c312856f095e1c3c39285711b36180451f4571808215c47ea917c8ae30bc41d580410ae246f4143457188ee141c257870d0e2a1d5c69785ab0b5e330a2b7c477241e40122b2c56f09be0f046b8844d1e7629fc2b88a511e7615948948a4e8ae315bc26f83c11ae2113479d83c514fe15c454f8f0f1e7644a454e457189be010428d856f1ae20f042268f3b14fe352c2b28571154a11842e78d208ae3183c1d5861d094a0e2423086ea8adf010426f83c10a3635c42268f3b078a29fc6a583ab0a26397c30e84c70c1e15742b4d1db0dd5159630685c08abb118422e8a648aa318748ef451b81f6009a289cf3b09be183c6cd8f0f0a0612941c485130a162822289ca991cbe2a249578a9c8a07127420f44f98c4a46e2219c3ed24990f7e21983de839310b40e444f3848243820e3c1a1038d13c602c8b9a899b120c8a442c1858246fa265c3531e6d13261ba837f0949131e522850b1499113e2e085c7089e43f2262c47b1b52422205cc0b9217d12d60db925c895707b41b544698cda38949788f0088cb0ddc20d83a488b30cf40478091151a31b406c8e20818b132c0628cec8387181430681c288af0e5c914443d8cae361a21dc50b23410cce2e883328873185c7a144378a62153a21ac4752006250c278442b8a723d6220bc6351b2a17c2201c3550d9503160628cfe87c7118469543e18b9e174455743c98c5213621dac24120b219bc87043b3836a06cc42543b1a2920fdc83443af8a6644f491290a686df173c31c90468693171c2e082d10bcd0cce7c485ec8663174405742cd893a088a164c38914c60e848238a94858b14e48ea42bda5660e0215dc27d04150ae624e8d8f021d0ad6169823a8563120c7a8428b842a1cbc35b91f50aa109b64308a9709be2a1a09bc1370362388a135c4bd249509a62838e0c848f15e4919423986aa0d3c49b42298082408a113c6171f0906060c08187039e13ea112cb5908122d5a10dcb9518150816102821b11f1088e8ba83a6806300a401780311645088601080251e920e9a10fc99913220e5c4c9421b91de08141c688f0840b23b447741ff81ba45c2027c1f5009d079e7a0855e830703640c141df9746102c62441c7817201d20e1c381078907063f585988377171c155844b20c906e659e824904822cb20d1c1791fc6069a0b6c02504fe0a1416885e082cf3d042ae414b84ee0aaa0a4cfd5063104b624283bd09b104a6011810a8243259c22f8948823711247ec411982322f3409f8aea823304d409d8ad681cf039c5f9813b162d039e0a0813915dd037e15b8dfc818f2db45b8863116a1031626583d116bd030e2a0853b0b3902d61ee8faf09e502be2999026814703246b0408b95da21a2043c4a50712477a041c47b24e5020626f8f6080ff0bf407e831880fb17342f6405387120f648e0405181ee3eaa026c473072e124a025ca0302ad01260ea8520808f09dc2e3401da0720e6c00bc0270a9209f400ac3f10b8d004e0138d33104d004630b8a76801f177c2f3844b0b8d00361f58f0e8013106c03b4007801e2df40088b75000e00240068b7b210e2dfc1769246801b030c006800700122e0406582b702d9003e0068007001e0afc15c8b8316fe004c5bb81ab1fc1004e0088b750012079c0618ab9001a2de409b80a32672389a006c007001203145c082b116fe0adc5c982b3261e2df2003c01116ea002405180c31572001c0438049001a00547e3400d800e030c00e8009019600345c48b7900262e1c0088b751572012c5be80170c9619a46f88d711f1a12a42b193030eb500360088b75018610dc21a800c802f2de40258b7d00222dd40618ab9026e007400480cb1702001c0098b870146011c00b8005170a355c8688563095241cc6be875a80972dec0088b7501862ae409b801d170200240518119000e004c5c381c31a61012600e80b517010076003808700222dd400480a301862ae40648b8b002b4c1c0098b87085e10c45c78b930b1606e2009c01116ea0024061842d087610e45c58fc7001b2e4c00a8b8e800f00340038b7d002608f40088b750012028c04880c3157208cc11c8b7b049a2e045c880c9018a15fc5c58b79170e0074784401380222dd40618ab9027600445ba804d01160024026801116ea06dc5bb800d000e2df402480131702028c0618ab9001e012c0f98fe0809b00340038b7d0092002405180c3157200cc2dd40498012003c02e805b16fe2ddc1008fe11f660d9c710400781862ae40088b7502764b14006801116ea002405180c3157200cc55880491702001c325864f0ca2014434686b516f20b840d888230dda0d5402d9008800f4b1400480a301862ae4023804d0006001a028cdf10cd200445ba800901862ae400781f31dea37d4073404d801200445ba81b116f23f1c0df8b8f0146030c55c91bb009a2e149738b871d6e2e32003c04917024b140088b750012028c04980c3157200cc3768e151b963b5c3258e25000e12a40268223075a158c134404980222dd400480a301862ae40628b7903623932009c01116ea00240628b79036203245c580a30126030c55c80330dda372c3258005005a013436e8b85079e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5427f46b388be33ca353c9710d4b0c8441842db80e247040d483d905b51a5e32392850bdd1a3684091c11f0e03248cb40178736005a33cc27723a6011a33bc01b2555007600d801c8c37186c4ff45658aca0cf47ae458788a23a322b2c3f1002a17142a08ec889eb3d44884860b07e2005492b84fe8613290c1848a54802f006c1d28f5d02fe005a11cc611044b006c2c3418587b21cf2088c39b093d026619e8184811b42a43164041844a2b1201fc3cd193100f6578814117e9006e01f801b013200f404286970fa900f61b4803e807704ec09c8b1880372fdc2b287db0472006c33c861d0c5a1d7c309803b0f3235e490c87f680771f8400d84610472187431687670e52149c282868d0629006e2b2803f007a00ec00d804102220da40ab4041811a1f8411c803d007607c40ab80eb09ea17e402044f5a24e08e601f82d909ea1ea417387bb047245ec3e883510ffa1f842308f82847300fc27a87a905ce0b6433c831b062a40646bc87a301d61834401823924c6185c3a58f430bde11cc33b88048d4711cc21c404180821f5234fc36106d51a5e3c58f1520ed140e30785028d2b0dac349cd7906c10106020803d1b86404428290ba8cff17f47cf403f89ea1e9401d803f04b513d63f986930cfe13d425484e10c42214c07591e70fb513d63ee867f0d261f843ed831f0f7e1f5411e8041007a18747a7875f0eca1d9c38186e90e5213d43eb921d0a0a1424852868d0fbe0c5c2418f5101d613743f684990c5249ac1c487e70b4a1562349cad30cfe1f742b2c4df0aca42c2332c1090cca3ce2346c041007a428a21ac509086919fe3f983230f1519de020803f0b9617448ca880c84a3094433b467d879a312a33cc03d007607c433c467b821212921fdc4eb07f5129e08484a68acb041c2b246798206055a33bc245167119ce842860b1ea119c60f98d5e8cdf183c10d866b84fa0d1a333c615228d16368f2891506aa221a237c58d16d211bc68045958c1a1824307859513a22b02332c60f09410b462e085c705a2496231ac34f111916c616784088b1b33bc5ae8b608b0b118422f8a2c890f481c69d43c387422c4a0c8c5b10bd9063e41a9132800f001c0c8818f17a5001e003818d174108d64db86351381038e6f9808f1d41021e1ba823500761b0c07180871a6226ec66583c31f1a027c04e823b0042080c11084c5219e02041e0c14f06d5021e0718375046a00ec33383c1012601541168d330a4634cc28d808709410f061ba86670b1a0f0423d84df090e03ec6e0802681c71b0c1ba82350076015c6a78df31d36024c6c183c30782161411685f1090e3adc07144879ec2199a071c37507860f0401384870b0a162c6c180e30cca170c89982ad196d038e07184fc8ccf42441d3466586ea0f0c41590910749198e54d90bd14f5197e67d8d050796346a0efc1df18a5197669984a48cb72a9c556903f1541195e16a82328437122c2448026837f2e5410d8b97081a305208ac115036249bc0df8c248ca7093c8644651808e112c79a464185b2431231fcd3104b518ee13b82a8846b095c740857f004a01540488234837b06f487190de8c73073419d92b4851f31ac5d5828f18dd18d628889b88c63151c2a4851a8b63101c2d846019b3220447a845839b763c8c8f840378b0635a201ac035006e300a2f8c03b24fd17a65f18c1b195232141da8ce68bc70d5449745d98136023c1774095a56a090c04a84331fa916ee13b8e4089ef13dc86b84a08b23182430685908b7314cc82145af87e23c3a2d5d01524e5104e28484128b43169479945978c2a316a2c9c45f0be9163e22583fa8b07332c84745818bba3c3a2bdc1fd03f6324a2b9cd8f0221029605290008adf02ac2cb4193a4c61c8c30b838d08b6089c2978193206915a628291aa8acb023456845139a6208ec16a8e408a07182426c44f5871a116c1eb8eaf0932010c56a44af897a3c0c7ca448f89aa135c1be84471b051026304860f02390eae0708fba85932284164888480d3345468c8bc716da102403442c991420d3c4c5424381ca061a043c60d0756137c6b883c114fe113479d808705f6081c17f85c904860b246a08a0b095e284a164cd710782113479d83ab059215c427a8a1885931874309862d0ebe276c4bb826d86961caa121c9f509be35c46a58a7f078a0f04049844d010e0bec10382ff0c1a18241018a831e76172451082430a26123c09882c9074a09b44fe845b1a7e49e4283838f152909b61368a71155a141c8e642c989be35c46a58a7f078a0f04049844d010e0bec10382ff0c1a18241018a830b9228841d582430a26183c2028503094a0e2423083d30dca1ba439787270a4e141c1648a968a2745f430685c91e7628d45528a51154227241a584610aca144c6878d210b5a32ea2b2d29114d1090e79d8d9b0b36015450d824314b6292c7ce8a3e8487090c53189ab145e118430c834b04d1090e22d82430a0e256c2b289008487116c69f8c8316ce329c12189068acb328463f824316c5021e26f8d7114fe18342e0856509be010428d81310ade15cc2bd8d4b1ae2183c1d58d07148e18740438a8f1b36298422e85688af715cc5488e39149115ce1d58621095f11dc28884ae8ae311dc3108507095f12bc388900c8adf123c1d5856f04da296c55584770a0e1894257870f0e4a) (ReplayFast.packedGroup 6 0x448c87a900f0bd9209e163823a8e6b20ac2af4691854e0ab469892388a7f3d6429f90d4806f14e401b428b86a20a2a04cc1cd0131194e01586528b630ce42d8465988fe209a0ddc1bb0b85139627592788763120c1d8435784823af2148c29110aa0a446bc8f6f20320d5c3db85e30e6a488443a435785d20a464858023113a0a443148485077a0cbe2748a1e852335e420488a712160094142889d1ede2464272892b13261cd4148859b065d0a4611e8cbf05223082197c927069a277a148c18b060a0c6c645829103fa08643488357065e30d477e819f18ba2f2409c81b1005e19624c9c91f069a2762495c92b069a278244ecf25114d21c676a831a8e6b153439a82da8bc721c41a785e290e322741a68870923348d48c3812a914f3dbc2048d7910f11ede3db8355069a229a43cc87906aa0d34445487992320d3c43547b7926a0d3c43c44099af2102239ad26b0bf21cd21e0c59b0f6d0ba618a831b1af20b9c15391190b620f0412d406f80de0ba2204c2e70811256e314860d12b61b72204c2a722320c5412d8e9b1be60a94048840893231834304860f070e45442cc47f38fce0ff404e8f930fe52586222846a89371844727849b074522862a288a092b70ef42cc476b89061daa4a1ccbf1cfa32b2498c2e704c523e611688f890eb21d44518355126121d61a6834f10e924f68bc92fd240120ce1908832906f20dc190897a926707c402541d1a1d207440ae48f984e6082a36cc17d0db213fc3078bb48db305f4280417b80461c3c36c826f02f60282452cbf104c1187e30f88f89057182c415875090ef229443b834f126522961aa834d1149218e1a9835110c518e631c81cd1f260c5a49cc939069a0d2c484493992320d444b7492f83aa137242cc6db10b1245630782fd143d242e36e8314920f07540e884d491fb026c140835f1e5523e63108a0e91eb05d43798367034920ee190883a91e3027c11946418a0a19020cbc161032d23be29c916a91db0e7c17d8600890f36a408284869193137c23d8111117b146c04048ad8dba2286300831690ff2344190881890db19bc436835110fd22161cf86de821b036c08641ef83de06aa434ce1709f1215e038913e90a70d54113453f8a7a14fc300482b81fe1292411c075055120762b0839d0dad206e8a783a10786156429f851a9023137c04140378a7a00da406c3dd2369201e1a980f3087120167f782a690070d647ad47fd80c20aa23fbc47b09b91fce86c84490fcd1fb624190408fd708242e247e788fa49ea3f0c84d064208d23efc08f13951f760f981a48fb711f430847bba38a1dfa353c6d10942127c1cd851a8a4314840e785008c830f6479d418781b2061a300c101004d0a56176836a843f190448d89ef043e3eb44f9421f8fb61a9c32082db043e0a54446866f1edd0a560f881051b5241ec0d581a51f6e131c0ba815722ce004c42582ff04fa46da10fc7db0c82187410f888d0cde361a10fc7db0d4e190448d89ef0c3a184c0f8862d0ebe1d9438187150c8e1cac10f83510f760a544c989970bea3dcc21a8455071236644ca421f8c261d7c3b3872f0e061c5439587290aaa0d441c4821f1326265c300843513291f6e6bc82da8f7f12143b547bb8f760d444c889b313251eee49d89b3127119064f7861d0fb6187416d864105b61efc30987550c8e1eec4f2910d13d91efe4f7861d0f7e1f6e4f9869724051efe3df82da8c8318b432085dd13e11efe3df8d79111a0d4c4b847bf8c3a1efc4f886410c59177613b8fbd0f26176c2ee8ed30dc20fbc38746418eca191c2e886410bdd1f5e2e7910c8fab117c81b47d18dc21c3a3dfc2770f262a2c2ed85dd0dc22b9405047bb8b9617442e789f10f2627ca3d4c34d231d1b3e1fc85c0898f131c2848511148d18d603881a685b727d47b782db13aa18d41a58f2512e10b6e4fa8f6f05b618d234bc5cf0d2d0b6e16d89f48d1b21541738263225637ca16dc2db13aa27bc4f38f4f0ebe1cbc1a68f7307121ea448d807120721a344f946019b321804367860b088a421216dc9f51ede0b6c31ac63513a90b6e4fa8f6f13ea27bc7a7875f0e2a1c0c4f389d513d61ea47b9834d08ea400c1c4891b01d60b6a3d4c9e7136627923d2c5db0bba02823d1cfef05091e6630a8ffa89470e2407584a28f170dac3c3c2ed05ca02823bec8310646236a206c1710e19101e11285c8808306fc09d8041212a101c2068ac88ef32dbc09d8c208eef0f9c04247759cde0e923b9c25f1d9e09723b8c1cd243d19be1a983551215006e00d866e8cbb006c32e476d803643fa10dc01b043518c600d8630831f006c0c7451b8036146a227c01b089d0ec600d83b082cf006c0b34149803605220f3c01b03cd046e00d811a8443006c11041ff803607fa301c01b0c051dae00d89608ed3006c81647638036381a009c01b00251d5e00d92a88ea3006c7a04747803644ca393c01b23091c3e00d89a08e1b006c8c546ff803648c2379c01b2275048e00d812283df006c0f744cd80361332378c01b20391bae00d90548dc7006c80546e18036302236fc01b1c311b7600d8fd48db7006c8de46d98036486a0cac01b03291b5e00d8f488dab006c8c846d380363f02050c01b0141009e00d80268da3006c699468da08e0e2434646b3947e0c243598a528d9f0fc47fe8d988d6b)) (q (ReplayFast.packedGroup 6 0x53e7eb8386805f21c46bc802f063224dc17485cc807b053c3d1403b807600f218cc3190b5a00bc18a8d790636098c12f82fb01d60b9411d8291118a2a5c5438a03147500fe01f8a6086330c64438443993d2479a18cc5ad063603ac6bc802f0bca0c643db843886330c54304860f05ce0c622f2c193155a0b6c4628a97150e28ec1c88473069e3fca2d6c5ad10e1178e0a8836a8b5b16b40178d790b9b1edc18d80eb08733dbc54b8a8708e610e20e1c1c3137615622d6c4e1060a0c5418d8d7905f616b42d381428b5b0c54304860f0cd20c622c8c8c5150e214c4b6436399f62dbc84f83d1192a346a1abc3a308ce0dd484e42d58b5a34a2140c5e30d9506de40b92a1104100be017887080e702440394151941e1b343a7846c80e7026c0fb402f80e600bc0a883151af20c6c17d814f0d3e015414881b706d60ad412e41b7863635e40a7869f00aa08f40a98131060a094c1739125128505460178073032635e418d80eb029e1a7c02a82911216187c2bd8075227e3df47a783890ebe0b546c3402f80e60c5417d802f02a20a44131825f05ca08ea0a1c143050105461828d7906360c5417d802f06ae050e09881511dfa050c61a8c2116de322c0db824f06c6335410b8dcd197e491c656436386c638d467592b919590d5e18a82fb05030a040e8c36b09c20742140ce3509c22dbc62e8c8b195a07443298ceb0c9637c4279402f863603ac6bc80730c26064c01783570522242c30f8f4f0ebe1d9438186470af616440e382ad1efa0e241408d868b230b64173872b10ee17342f7457b873a3df21abc073005e064c18d80eb1af200c40e38357055a3df41c483bb8c3a361c31690930bc50d5e1b4802e80630c5417d8030805f01cc017819286570c9473e86bd15c2397457d402f863603ac18a86090c1e35e430984e121d2074404d836b023a18747be802f0c5a0e2491d875f0e560b5638182818932178a0c9c59d0522169a039c31b1daa064c8098315063601cc6bc814f0d3e01540a982db0262064c4d0823d0c12183c18282e504a604744a140c78b222cfc1dd85e480e735e416d831b01d60c5417d819300e607b40fa8151018e098c12f82e51cc61bfc11d83bb05aa2b02063cc8b16de093c14088fe80e735e416d8131062a064c1828357047a098c19582e505da0b9c36080730c9e1384874815d03a2027436681d30bca42741148a4d018d0d5e18a82fb060a138487481d1013633ac1198c8b06ae32b216ac08921390a065098904843b1104042419386363b540c9831505f60c6c18288750a9a166c10e84e10502053c12d823b1a620b541f08cd7191a330410b8b708503138418a860f1af20dac31c8a0b09fa0f842ef8e5f1a4d087611e831505f60b9412c825505ce0a04182813106561afc34784e107c2177c6468b710af600ac10e487583260c6c0758d7905b621d427089a1029e096c88c82e9128237ec5d649a1863603ac18a836b03a216c41538e2b175a250243acd7905b616740c9890b063603ac18a82e505da095417389a103da02841dd8991071221d454085e30b2d268612a825905ca08f4182813106561b0432783150c1a1824307859d0262138487481d102ba027436681cb03a6179427e85991caa397c0638cb12526346243aca1310ea089a4a0c957142625aa0c9c193126f35e418d8d810f47015434fc091011e030434f419386363b542d3831505f618243078d7909c2268484683190f461bfc1ce807b175a250443d895712ce252449b834f03250c666bc8319055a0a9c03a80910239268627085a70cd30da4017c31505f635e4874802f011e0c6403a917e822f0c5417d8467006326841ce86fe805f1764874402d805a00c41bb8a55022e07ec120832b0d7e1af43478669043a00bc5254117964e2cbc2d68b1c8063295c5308031022e07ec120821d1dba0caa08bcb2516520f2c591402d805a0ddc5328a49065600a401586bd174e045c5d2402d94b62924014802b005929865308b3894d331841e78c6494cb093c1248c6918be16b46314a6196660f2c59a4a5b849200fe01f83d1079e325a01fc03f1939295e5628acb07962b1a52acb31166d1a6659c8b010d322d0a528c13b149e288a34cc699169d293e1e883cd1821292619586c10c9e43240528a48949b02945e183d1177500b60168ba894972aec6fa8abc94932e841e78b9e814f029c5654a4788c20b7a522c3cf1a45290e24e81498736052251ecd49093e0e6c4854a359a920c6c4ff849e945b0e842334a199c6a0c5482b831a914318342a188a094270e448d89048941f027c70e4a0b83aa012404f836085bf0b7c2fa4a09a4be4a02501c473140510e680c8439150d280e1a7843893ff23b418a49f39b0a454a4efc6170eaa1ccc1c8854f0bfa3fca415c3a11055012e72b804a8afb4764139857d0415276686a8f5901f61d424ebc9d913be26cc4eb49f192ea26cc4b949eb88be443458f90fb0bea48f415b81b51bd10c6618c80f903ce0f561ce890a86330c640a4860d07a926e607580f9137212624f3c4df1dd9276e047807493ab0c5430682fd05f6157c4e8c39d004d272e72b8eeb055926e61c481e6936f11f483a90d8935314e474e49a1a11a15824ccd0d3073e242a4c9d0d51eb203fc3a8492ba1021bac6dc491fa4421a42453c91f2006248a44ec5cf12aa) (ReplayFast.packedGroup 6 0x31da0a8cabf168a32d410b828e826705245b48ce719a22f8c60d813319510526230845d11ed04de2d68542807b087c479402f863600f401781031b02015c033cdf30122023c1768694807b019c01e84e080cf105c09b83d50342105c017813702920e9c1bb837506f215dc03381d102a242720d0c02f0aee2464033877882a31b347608d2509f621320a4c109029104de20b802f0d3e1994380857700ce3ccc1ab89f50efa0a443b9882704c5019e20b806707aa019c0178577082e246451e890b1caa0de41bd8377026e022c18a86091af2169c2bb815105ce0b440c9883e82a30c543048d7905b6169c2bb830506d6096c7c38151196e0b442f284c70326129c230885e826f0c54304831b01d635e416d890b147a06842d38369227e0b440b68193175a25044b64067805e15dc20b84670d3e19946c783a3063604ac1ba80eb050a08f42cd82af00ce211c42084391085019e0c585e5022e2d9460b802b026e31540e383691782019c26342af847a105c017866507460dd42bb8d8f02560c6c380846703160c1404581c706d244fc12d823b1a620abc5d6891b0bca131c2538dfd0b162b32142c417005e19941d183750aee119c14288310bca045c5b2824f10310a1601784170d3e0c54304831b01d619941d1837506f2363c38086eb0aee04ac6bc855708ce022c0e38369055a0b441428bad0b9a0d8c2f2824b098d1a7e33283a8898f2d1c66783cf1999129e5b282171971105e7be8417005e129c3a185ad05b6087c34f908100c636642634743805e105c3a1909f080d1d0e2338d7108821094359c06d08d9105e01784170aef040c9454417805e242c3598417083e42046b883ef018a018c16d4543843e1a7a20bc6b30b3a169c4858543123235e416d80c51ae215dc2bf85c104b6064c17382ed00ee105a359c59d005e242c2a18467062a35e430786b3084a0e1c0368d548d671b34233802307da10641f3818922c91a7e23386b28b5b33ec68d83d116dd086651f845f14a5060e17c8d8d11fa060a063cc1b07a2303a034c8e7071e2372024cb4d07962d3a017c02f203201246f9808f00ae0bb405f836b01221a4a024c069018e00bc2d68931009240c418a8d7906363ccc13182fb04521b7416d9117093a0b94176839b043242722e4c377115908664cd82188b63098445282b5028516b603480c7005e01240619031062a35e418d860f0c120bec47686eb0b3a0b441738f0f0af2096a2c5c3cf1779045e230845d109101a601780c70b163ccc024831b093a0c5403481168b170c6c01785a713fe03a2292d247048e3902256c45f13d911ae1f980a0882f10844fe8041107d07ee5118a4f03f5029652880a486c71df44fa40c7805e0c5417d831b018e35e4456828520322464024849d06ea23b41cd82db08ce01ec84e8193125a2eb41b4808b0b59012618a860f009200ba0fdd0ab15cd031e01790190812031c08bc31505f635e4456803d0b4a404c08b82db13760e6c08ec4672139031e063802e80d3183c24f85a700d1031e18a82fb0c12183c6bc901922fe031c15385b1023a050e039836a818f0c5417d88ad0c1a406420482e31c6a4a8c0638f590b4d045e7c78363098d0126024849e80d308a42ca4049805e00f680c84e6805f00bc03483151af20c6c30786090c1a0bec6c0810d0be21a7c0a98143007a0b446b8837707de0fd4074846b05b6167432f403d80d2050c715803d06360c54306802f0c1204340a98d791b021a7c17d85f1047a16a42b181fb1ae20ddc1f783f507f203a423582db082e0dac1ac8d9f0092170c32f8bad0b96095c08b85250e8632f220bc25904a62cfa0fdc143062a183401786091af2183c1684143807a0c6c03483150c1a00bc304810d02a604c46bc8d810d3e0bec2f890db05fa183c17382a7227e0dac7f090dd06b23d7420b858b0bc2283c505841f0692172c1ba8563028614946924143847a095c0fd84ad0a4a334c60f8143186514966e38e5e895b30f46008c9f194632ac6148525095a13b454441fb83f63292263c4c70a3234922c5c3ef1215105e23684450bc2242a034c06910e1074610f884680d300f418a86dd05f600bc034826304b607440fa81ed082e144c2ce4069807a0c5436e82fb05fa18346bc802f05ce0b9488b868f0c9e1d3c12f823b05b6138403480c51ae2162c2e4474f805e00f418a860d05fa0bec6bc82e7222e1a3c32786dd05b616742708069018a35c42bb85c88d1f03a43758e928c9f1bac2e344178f4a08bc78783f50141101e10f89f4843311ac2228763080d01a623380890bc100f6034805700d20c6c6bc803c83f7333c60b8c2d02870acc7614117993e326c1e58ca480d321c41828315063635e417d8143062a0bec17e802f0b4e169407486eb1eaa16042ed806903ea07b40504069805e0c54304860f0b4e18346bc82fb06360bf407486eb05a20a242d28f550bb615e42e5868f0062045c2a68131060a074416c92a30e1a13840ae81d324f607ec263806883f70ba42f281fb0482105c10c90c109e5105e327845d08f2105a35ec00f0b851a3e6b885771ea919a61fa85c08c9f371c47d464b844a170a31cc46f05b517965958c81079e31ea2e6c8cf119a48bc46545ad907e205440f831986aa3dba052c2491cfa0c94360864f014a2ec41e88bb285d32cec64f83cf1949))) (q (q (ReplayFast.packedGroup 6 0xc540178f2510aa35e4485831b01fa00c2022c5cf1f4900c6304860f05b613a4197821d04520ef42ce85ac805300c4022802900d2021418d40959f1a11046ab8ffc810b3e34017831505f608a476a86ff07723ff420f4069862a00bc0e38031808a00c403485a5005200bc6bc831b062a183c30482fd23460684197881d02a21b74219808506d60754507851e810b0b6c2d281b901463ea42f080850b9e23a2042cd0b148a2dca034c045006200a4485831b030e15ec172859d038100c6022802900d200bc31483150c1e0bf42ca832f0062169a034c045005248840178d7905b618a4182831b062a183c30682fd05f60684197890b02a202542198d5d010a0b9417391ef222e01a40808ac10c9e4bf2034c23d04aa01a432780a4810b096c1b5822f028501a6172825525fa0caa022c029005e01140348f8d203200bc6bc831504521b741dc841f13e602142f14069877a01a2022c029008a02b42d2802f203235e418a853f20620b6c30482fb122a009c521843308de1b340938d5d0fed02b618a853f0b4e1652022c029008a02b2080c42108de0fbc1f6818305b502b651e8a43005e11ec80c8d79062a14fc30682fb0dba0b6c2ce83870b621ddc2374045a03200a451e8a4316220404017847b244235e403488a105b60e1c1f783e708120114056808504aa11ba056c22f0c5202b44f985e2815b02b475187f7028707541b040ada3ae0daa022c62908f6406412d832b05ca24f201ec263049e0924632402d895a2792014c0ad007a0b940228029062a07041148f7d0b3900a602280ad007a0b940e08143008a02b401e82e705da01e417282d9005e167412a8d7906360c542a68d4901d6182417e82fb24b20cbc34781510a0a3df41c480290776086416f8a52805300bc18a860905fa0cbc18d815125fa35e486b82fb0dfe04c40d080eb047a119c182802d09b20494349846707760f846968699149200a45e2402d826203ac0a383bb005a16420a8c15109b9029609880c5028e02920a1c045015a00f4172814303830c5412f82fb0475050e017847b20320bb4172859d1af20c6c18a8a3513fe182430680e90dba44dc1ea83f3095e028428b87f6808b00bc02283bd121501a64508e9d05f622b2022c03d1af202b417382ed00f2119c022806924420ea431c4069805e35e431482e705da0b9411e8467060a166c12a831b062a0ea416d860f0c1a0bf406292590b320cbc098890b028e264426e80a5039e1e92022c03d005e228474e82fd05f622b43149019122a35e405682e505ce11ec92c856305da01e411e82d908ce0c1418d849d078244dc16d846f04aa0cac01f85cb0896264405083f9035a0d941b48243009213c4934869b0d820c941938d371e9e1d9432385f3085e432c02280b3161d00f605681c100d2169418a81430c1a156c01e41c1863600bc18a81c1038f0ef436e41c1815a00bc0348629038e0c5430782c71daa4a8c17d8d790a72036c16c84670b32172c7be86eb040a0bac8bf87a5024a137428281c113ca17bc3a587530e061ca44dc90fb148107062cc85cb042e07041598d2d04c50ace127824914d1098e59482411671085e69b8a471205081616583cd222e3b4a0e3c069015a169c0a1803c832713a421c4143862a06e417d8e3480d301a418d40f9829220645b4814118ad01a607c85a5020201a418a88ed02cd01a607c85a5015a406450c8467005e0c5430482f905f60b6c30081b9042e0dd40a4806919ed03e618d802f062a0bec07c85a7018e180207cc31505f600bc07c83bd0c0103e6080802f0c52406423d8a1f093a3df2056c0ad01f2050c18d8187805e0c54131825b0c1e182417d859d056a0dac4858f7d06ea06820a1c0f9015a0c6c233802f1af218a418a826304b6183c2cd822f0afe0ea416d81a1018a0dac2748147030e137207cc31b015a03e40c9403d88ce0ea410281430079064e2d28d79062a183c30491a31692404c23383a905b608140a1c14919ed03e60568143062a0bec37f831505f618343078d7901f200bc31483bd018e169c0d0836b2502064c16b82ad13b60d820d0cd631bbe13620c9c62924a21a3c92f81a102a3051c2694143805e18a405684e9087214e408640ad863602b480c831505f20bec12d8143045e054415681c700ea3a9c1b54143856a050c11d4151815a0c5417c825b196e01ec13186dd0c120404017847b2032119c182859b077a15e416d8a1f093a054432581931259061e0ea8692815b02b418d40c7877a1652056c31505f60be430481012032119c01786010b16169411b81b9042e3e341ba87e702ce061c16d81490b5a33446548b69185e130415980ad1992031a10bc5a5020211ec50f849d02ce085a2c5c60908f60ef450f8595093a4232195c6290c061662052c03f014a0caa2a1cddf230e049a263c58b1781129e20e86cd1771105e20b84e90b5910e62d38136882f11ec33d43d58e9a008c20042d59a2e0b5465f42c7858e41821e6c09f01260bba150c35500ca0a821b1c3751b050d5e62b83cf189d01261ab8049079a0f4466f435799b62d2c1e78cd8818f031c57842af8a820aba09bc467075204da157ccdd0f7e009a148cf8d1dce3d52147d06306910a165ef8bdd17b5085e2d1846708de101a0e8c5411d3906863148a0909b9054655f815107a20f3c6638cb3042e) (ReplayFast.packedGroup 6 0xb41e6815b08110f36014861d079a102649c8f6e879b00a401680e907120f44316875f0eba1c0c69a8f6f079a0c341a888a687a33d3c4b9831912f5056e074839f003e1b6c0ad83d087c725cc905897a87bf1b7c013849d11e90f461cf86df004e12740ba8d3a879b05e40d0885900360d648968f4a82bf0e241e0415b8a76057c15d922102b502163f6912b010a0ec43868271054d0dce49a834b1b0d0cce486834d13090cbe4d789a5132e0e3489843198eca191c3af86f7065d090e42d8974843724441aa888280df0d4c1a5888a807b0d4c1a8886a805b00a4016824308ce050c9238319063e25cc10d806f00790c66016802905332344432828f86a63dba140d29b11c9090e0168243063e218c7b7424380522424014831910f9086e22e9227132d00b6016913f247648841738182838f0d6419a406980d222020dbc355036d045e4c08353038d00b60168029022e3d3c447875f00d23daa08bc23d00523d3c3b28647022e224c7b787d7038f47ec4c041178ebe3dac3ae8d350eca191c1aa83530f5a1eac08b41b786a6244a08bc89d130101a61aa8353121900b608b8f330b3600b403480e91b1e1c0429d8f330b360214375834880d303a41c480290c3a3d3c3af87650dee1c0c3238d8700d234dc0db866f115501a62e585d11eaa198c03483d9217a1cf453341b78bda02342ae846107a1045e799859b022e056c074839f1e9e1d7469a853b1ede21e436d82bb004e1d5c40191a882b714ec698851304561af208bc02d01d20e7c29d8f330b360a3c04f86bd022e18746c3887904fa22f208bcf330b3603a429d828f013e1af469880931be6096c16c80291e9e1d94323875f0c2617d408b83210257489c4bd4117822e06da016c53b01d23ccc2cd80290c5600b419987010ae6363c2708f4f0ebe1d8438182810256056c12c8ef304361a3c19c833f09560252095cf330b3603a4315802d06663d3c3af84e11b1e00a42b987010a76077c1c4807b02560dcc0e382431be5071e2338613179e06dc2f281c705323dba140cd8f0e020e2430983030c2211c42498280866714ec1cf847d0fb60ccc1e6809b24b21af21e6d2b5012900b679980e907120f343808d8f1e9e1d7c3b287030c8e1bac7aa85cb0bda00b42ae846117320f4685e8a5c879b166c315853b073e0f34199c6db06650f3630f88791b0d0dce3b286e90ebe1c0c409849906e50eee1f89085008e0d24228809d0d69090e0c38242863718a43a3415f85fe0c6a0adc15f02b607140974373929e252c49d83e312a50cce30887db0da20a3c13e809f0d790cbe39e910d064f0f64192c5cb1ea909e613c87d086373ccc29282ba837709d40dd431790ce23ec03288ce861329b455083dd15590bf61f580a080330dcc00c83de85f7491c94442df8c161702165ca110c4e28a2163c95f00ca298a11bc2370a4a476215aca7d072e29aa159cf0d0d9504de09b8308850f185473a426b84ea050a131c5cb0bdd09261ac8dc6848b0adc6ec4243844a1b3c01342298b3a1dca10ec451069108665878217988a0f4433e42058a0a172c33941df9f1a3a942e041c7898e2b320e0d10504d643620dcd197084906860bc848907f214020c9cce319d20f3c5aa416d8a8e05b405241878122024c2f34155a2ce05540d54143a54a0a9a09bc13702862a020c1d0dd0c7d050e1c6839114d904de1c7839114bd04ce6968218821b06fc09c81de82071674452410199ca2d441e78ce081fb183c476849e81f30f541c340c78c2a467a060d1051d460d0a056c623066502961f785c6812b20b427e408587ee3c1a034c8b706aa254a033c171005d015e3f6846b099900c61b481a6805f0d7c8754029805200bc01880571cae07c408181aa80632154014866100cd00be0188029005e0c5418d8d490c12183417d85f100d2054c0a2808509b101a6086839f0abd00c60148069006201ba03fccd1048a32a2037ce571c760ab2018c029005e0c541738d790636182430682fb1b0217c41b5803104ba46b415682a7141e0ad40378e9b0da60ef40a9890680d300a46bc831b1b021e8c18a802906361b7417d86090c1e36046bc802f006201a412e836b056a0b4c8338361077a24ba034c0311af208f418a802906360bec18280c10d86445c6f9813102a6250a018c31500520c6c36e8d811af200bc12b82590b3a256c1b583bd05ae0d840478ee5120d00a6014802f0062266403f8f7d1a92215418a890b06ea182419740319af200a442a82db00d2242c04a80310b4e029401481eb0a8607cc16d8069005e009401180ad205624ac393846d0bc2027c14340ad890a00942d384a908ce064c20b81090b92132418b8609018e468c3fb8b49026605247648d23195234441608d00814b00a41b585e312160094011926712562d2407c4031921600bc01180291e4a00c418a4095805200bc485831505ce1a3401184851e4a18240524069863600a4034890b0a7a00bc4cc810309d20c543048915010b08a42af4069862a01a4014802f05f202140f881030aee055c1b581ab024a12f40d283610dba3d340488f0507da01da042c2fb05f20bf4304860f005200bc04280ad09d20cbc16d81370452105c220809508da454c1de80bd0dc502b604282fd0c12183c017890b065e0ef42ce40a584b60cbc2bf859c810b3c9401440698052)) (q (ReplayFast.packedGroup 6 0x3d3c3af872f0a9e17f429885550eba34d438a8703003a08a418783cd22621ea404b8f73129908a638a8703003a0a2c24b83cd0f52243a0e6c01d039a092411442c9a35e090a124c17501ee0692114c1cd04520dac1ac815b044a47e421c4229803a07340ad82d9045206940ba82250872172c4a84229839a056c00e80f7044a10e42e582d912a107360ad80890a9a05b41d3415b81120e240ad855107a5056e00e81cd02b60daa0e6c01d01120d6411481cd049206ac0d2841b099a48347824249803a018c12441cd839a07540d3841b09fd09266e48a0f003a1534124846d2099092620d819f223d08a604483891e9e08a430e875f23be1cbc4c0830f0aa908a67a7861d0ebe477c14589808113007427280890646187431687650c8e08a404c842f06d600f416c82ed02e217bc2e582fc81330d641af8dc7040a45642e5827f0a8210d42e180991b4108a600e84e50112187431687650c8e08a41b582d9049206940b085f508aa366416c816d0c3a1534316875f0eca191c2fa8455043e0b2423086aa84ff20ec4bf424985b21874075862d0ebe1d9432385ef0bea172c2e884551b320a2c087897f0042150488b85c284530224191801d09ca15341ac824904fe03ac3b8836105a60b5c2e18541045109fe30e8dc70c5a08148ac85cb0ebe170c145854112fd0926167827f1c6226f2044c01d09ca102404481ab034a01b40ba8171044a10d421c84f115b10226204801d09ca03dc11284390b960924034836b07de022420f44f187d6111420f44e5803a018c204415b85b2056a220cf4f07a6173c220428b8e060a2c45344d3834a450c25244cd9f6e45ca263c0b31c7912be173836a895b38c481544418ebe1cbc82383890eca191c39f89b1123a17b221cc5e10b8609f401344358f4a0bf2217c5490a8e1bca17ec5c30b82484c17e442587e2421488481790db2161a20bc60b07e23d447ae819d16810f961f89085002a1e943b68727069213fc82d9032879b262c4c3843513110b2638a87030a9a0b6c1d383cd083e0f647a382c885c32a2c370400b8c2a153413689d6800343ec58f85931e4e1f5c88685090a1e02c415b82e10d5e1ac4000800b0dde19541f28f2087671d9c39487650c8e1d7c37b8f2713d50cce8c7842506661ea44d9898680d30ecc379403d86860c044e9401d882e00a403486151ede00f400e806e82ff1fec4bc401d84ee02947de87d10e1e0fac1ac91f90b89005e23e8f511eba005c0bf8d61017a0072210d18d1301105e014861d0c2a3d3c01e8d870eca1a5c20ac98106a6225a01ec0290c3a3d3c6c3875f007a21f4950890887a720f44c042059b8e081442543cd93822aa44d743b384fa1c3a1b8c923125236bc490401788fa005c6cc43558b963c3a164c995207a26b204bd26d012e40ba15dc3f1008e19e430584408437086c1a9821b06a221ca0c8c2771e5e19447de86e080df01bc0c8429985fe0aea034c0291ede01a418f887d069e0d544b78909254e0f32034c069053109164b9831f11b906464b7834f10f901a60348029005a3dbc0c889a706a622c20c8c069005200b47b7858d05ce0a2411e8f4f0eca1d743238d3503221f3c44387cd113a0d3c1e98980832310841a992a7082d01a67b7823d1e9e1d943ae86471a6a01a41a5835306a2224c0c882450f3a1e6c44d889d254e22ca122c35306a206441a5823d05923d3c3b387290eba34d43b286470ebe1bdc30e87d71e4e48dc58f8593221a1e7c12242c985ce3d3c3b387290eba34d43b286470ebe1bdc30e823d218a3c9c91b8b1f0b2644343ca8245876609120c8cf4f0ece1ca43ae8d350eca191c30e823d0f1e1e44437923713d62c7c2c9910d03c60ecc90440699e9e1d7469a87650c8e1d7c7b78029047a184c0c880690f8a1f1c2178289113a4a9c4c041919e9e1d9c394875d1a6a1d94323875f0dee18747b78029047a184c256828905ce06442d490c5227e0b2421c8061163e43ec2c9845f246e1754790841501621424170837107ca1bbc35844ad9e9e1d9c39487650dd21d7c37b872f005206dc04a886c890b1e942e14471a3c625f2191d11b10fe0c8c41442bb8a920aea22cc54508b111ae6d491c8814b151c052411188fe0442234c6151bb5117620284e488b30bfc47c44418aca13d221dc625087510f615f84688133116404c41b7836e224a21cc75f0eca2564217c88124322612212c90d1366243a206d0c52256103437086510c1a08940ba8f5688430d4c1a588a2881b09dc33c83452386112c20641918e5e260482385350e7e173c0c84417917e1f5c46143d3a18a263204ac5b923c2116c1c78a0d0a12142c2078e6907a5006e00d809487a30b742c940978b96025a1b9d27d1eee3e3c1bb87f282b73dbc03189550c3a26041a8837282ab054c0aa402d87a200a4016815b082e0f8c21283cc87a300a4016815b082e0f8c074838905020f4418f88dd0c3a0c643164417805a056c20b8421084a488491d82e71a62247c12d81f106d6119c718861d0bbe06946c381530616323463885eb1901109618f88e511d2482c46e442180520f3420bc15b005a00a4074853b003e0e241e8841724420b9c89f86911f0207c41b58a0f0691105e18f88d911be0d2c21e43e3a4760b9c48f81f1047e36aa1e6c3e31301056e016815b00c600a4204415b8052) (ReplayFast.packedGroup 6 0x38c451485411e1e08bc314834f04ee0cfc373434f9eba05844f18433109e1da44c142bb8c2a1ccc398875508060d3c49682bb13c515ce74985c7144a150451482c9859244f22b6cf5d1ea2073c28283f110ba366481c8455017a02842c08d971451064623e8483140e284428584f905fa1e141c487291e7a3662052c2770a76029436d8190866f0b9c48f42679456099c2e789f5069a288423085ed0b9e1d2c3a486c70e7e34d47f88dc523fa17fc282850914220cdc8d58a1a8ad318641a987548acb28ac496806313c60d347fb455d842a154601489828777488429d8015210a0fc41dd82711dde36e22a6c5cb0b9e174451585af14510a6e1a886190c5e1aec18982f106820dac132829a8883116c22042059b5211f48e48389144204140f8907b13ea2fa4956841b07423cec51284611c6e11441b7809f040a28aa2a1c45f1c0114fe30c862f0d0a0f942b491fe812f1d7c3ae87151a6a025a04cc0892382026219dc33b060514f62288e7e8a5b17e46d843098612196a028ccfd00a21b5a003c0071846001c5ce8bd08a4b1c048e5451b8a1236cc80144f59f0e00b2272c26523e1138e415916a89a70d446c344cd8a761af2257c81b09ce16aa256c5371e7d12461618f18829f14ec0a7859b22d5053e408814e88d73da47aa445793b200b2227cf590059053e29d83a123961b4432e814f0a35111e55a8ffe888338343208df8887314ec84244378a4e3e6c89e4427888e113a212d0e523e5105e4ab80f310f510261a8821c87cb0d4c8f543d38a6a173c915405386de014c8a243cd858637921d8c21313f10dc61858370875f0e4481e84610dca2a8c1eb41b98372119a1d3c17504490dc67d185d11fbe1c74396872f057e34d43a5913d0bda17bc287921686c313a409b83a90266119c67943338052043a094c1290cb10cbe09e90b8861b118421d429d88ce0ea4270829c85fb1eec27c42d788c20b3204cd03901321acc6cc42cf8a160eba166c5d11ffd0b26707869c853b04dc0998cf285171184803427f8b3a347a131c47f029d08d67f78142845f3d4484280151eba1f7c0e7876c84533d441f8816c843b085400d420587d61faa00dc615003507a604480628393173c4c041a19caa107a0a7c39b0bc20fbc0a7417f80e245047d5416f859a06aa0b6c21d0b8102561f7802681133d7c3058424807b092421c401780520002005c49309320c442484001800200f4005800106460b9c7c3801c8003002c00e81f1000204146d48dab1c423edc0ab805505ce0dac71882a680030254005801d03e20a2400b82e706d60d64044861d002e08f400e818b1e9e371c3af87650ece174c37b86470e5205b422b8001135d05b67a7875f0a9a267c81e821e81130254098808902da26cc500416d803a062c4d9861d0fb2056e1d9862c811327dc044830d1edd0256005801d03e21534956801304860b241c8821e811318747a78d8720221d7c185867e802701c40d382e7095a12ba005c013001600f641b801d031615347a7875f0eca1d9c39786f70dd2191c394803d12e6025410f403d864220cc3c6878913d5002e00e8013090e002a00dc6cb23ee031a005c03d003a004c00b81f10036002c1b582d905ca0bb41d88f4f1ede1d7c3b287030112191c2fa9227065d002e009800b007a00740f8835d06be056c0d081790492009c36d827d219d056e0098f4f1ede1d7c04489f08037004c005803d003a005c0f8861d0c5a006c1b582d905da0924112807700d2069c0b88fcd0f0e172c334401b8026002c01e801d06b20d7c0ad81790035056e30e862d0eba34d43af86371ede08d4044c30d051500f600e801300c6002e7ba800b0665005e12189b30489004e00988370112187400e862d0ece1ca400b81d903d607cc7bc816d02fd005e009861d0c5a1d943238089007a00742a6815b002e05bc1ac836b00d20b6413185e082df20dc425850902fd056e01e801d0026187431687650c8e20dc044854d02b60dac16c85f508c2087a0adc32306b20d946e48dc70b9637cc0ad877101fe192c65b825a82b7283c6e483610da60b4c2e180c312b902262208013807a007408281f117d219640d2806d0112004c124806902e2089421c833d06ba10d40074013811200f400e8da90c3a04140f881a51f6e18b43ae870b0eca191c3af86a90e5e2fa40ab8e5700c2153410f865902b61dc40f4816f06d6004c11282d904b2094c0e4846504c617020e4cda908d6181c8378a8304ca24e414e837082b701b40d2854d09a6450c1c48465086e170416887a50c55022601e801d020a07c430e865900c602241c484d31ee235aa044c62d0ebe1cbc8ef85552036260201ec01d007a07cc0f5808902b605b620b83e482b7007401e81f1011207ac0f9836903b205b40ad84a9039209fc0e6c5410869056e28c815a82db007401e81f1011207ac0f983690a9a05b41d3832303b2026428f80a102b612a40e4827f045e454c91c842683933d3c3b286470e6e1d7c397861d0a663e8c34e8cf522b217442b6856b09e638440e4415b9e9e1d9c39484e30fc234dc66985eb0a5a20da04cc09f07d613c43f54089803a00f40f88440807b00740ad808907120b240e68f4f0ebe1cbc2a7869d0a62081413f822901320dac01e82ed02e210d2102cf4f0eca191c102908506b2172c814836a8453)))) (q (q (q (ReplayFast.packedGroup 6 0xb940f882bb0146141409882e70052001410c838906ca00fc0248da9097a12ec259815701d603dc05385cb08a23b4c92c8d370065029e2548219031600a411e832b0b3a3d542ab8063032218447378303074607e4211819f0342029c6208c39037a2fb2053c3cf18a231641608c3a809324cc08284e0807f313458a83cf18a900d60f882bb0146000c002835716323174129814d02a60d9461f8c3717ea2f5c1da8c42800b001406940339d1600cc01f85290e461c0c24c89b5006a255a01fc9cd12ce00d6185829a806740841138a7c80070b9401e800304b2094c002803308a23ea476287870c52181c6d385188067000c12c80a30066094c098818b191632b401a825906ca33aa01acd1b03661532019c02905ce0aec051800304b2094c01984290262062c0a6815302aa00fc40e8365006a17a4059822f08c231d463387e3057e379201fc2e505ce00f415d8259000a0d6c019802903e2028c01f8d3902ee03940ba87eb0a3236a425d86110a623a2c49c86cb0ec23d3c1f08564807f07c4212803f02a6069201fc1f102b2197c07b8105044235dc1bd803f0ab60ea201fc5e100c606441b28ee105aa2782019c2ed03e2028c12c82e700521e1c0e78031034a01dc07b8153103a15b468d400584b20b9417680a3007a0b9c0b3400386ca0aec0518131031608f40b58429089a11440538033015601240d981e51c461a2c3438003000a00ac3368e250dda0b0c01f8f0103f63072024c0a7006605ac228844d013a07c415d80a3007a04c40c58193020201240ab810509c212a410b81b1180e0f3c60240a782d611442268429013a07c417282bb014600f417380a7023e0124080411f82d6027422682e505ce07c401e80a308521144053811f0262062c0d98dd10d16389401fc44d013a0aec051803f097a427412a85e509e60ba208fc0a3007e12f45b240a78262062c0ab815d2132041427084a9023e2dac5b18b4f0412017c161819f014e379208fd099016606b40d8811f1ba106b65748af315c6017c1e6416b83e20b9417682bb014600f4098818b05ce08f471b80a1035a073c0e980d302ba426427084a903aa05ac10b820901663744343811f15d21244571411f8d1619b408f4209969e2bac5808e4702d22d0c1968208842f08f471180ab000a00ac0f2868b0d0e19b43ad81fb180e124460a41fb879e2fe20b5c19303f6388c055800503ca1a2c0b5866d079e3c04609416b983a05ac61841fb96d62bcc25a8b0483ab07c417282ed0142074c0ae8e3709c212cc25d84a9014600f417381cf034a03dc06981ad0262062c11e8fa922f23b4c2b1860305a23fbc19686f306da075412a821703f60edc575816916010ede711802b1909085e10b8e23076e00ac63c43b79ba21a2c326865318f9085e57f816915cd07560ea8217098e07ec21e8ae6842f13d459441fb885a37446fb83b683ab388c0558005005607943458e3f1c262ff45fc8e5b17f5068657a8b0b161a391c56d4167889a07c40508e37039e00c40d2807701ee20740d040d3807a07c417382ed089a1e1c0e781d302ba00c475b8ef6809312f401fcecd126500f60f8813105ce0bb411e84490f0e07540e781d30062002420c80d30086057401e82550576010c9418217007e07ec2b78048807b07c4224878703a6034c021815d039e00c420c82e705da002403b82e509b600f40b3928308dd00f665b81910b7e16f401e416788921e1c0e781d5068a0b9c0f882ed006200240d280f702ce0b6a26dc04304bd034e0f884490f0e073c0ea81a50062106417382ed001200a40e981ad0262062c11e80d309b609640a985610ada33946528c17185a4ae4640456d991608be4928461045e27ba26dc18b03e211243c381ad03aa073c0e980310832034c098823d09b613d421e8ae315be2b6c2a6c4f31bce374221ec54d15ea2bf457c8dd1087a1a2a2a6c16b1ba22c3495c8b0889eb2ce45a78aeb25722c0226dc1f108921e1c0e9818b035a07540e780310832034c0988b290316131e5908b1b15ba2bdc2638b0681a704c4129825501a512d60b58dd081a72da40698dd11631034e345866d16a62bc458180d31e0105ae34486750d1619b406984b502d612a4219c4eb0a3110960a281a4882f44f45374407882e245a1c3c1f3014108464e783870422271c48b4387920a08444b5434f884a4394444434d9c823d5426d92b08307488491d913f05ce0f8c0c1401383e2004a15dc40713ea187415d89f5069a22341a98d86869b0aec4fa82290506471c48d42fd8d4a27d215dc02912e10a1e0ea86d2850b174452c428385ce13d2117c971042a246a114c9f5063e236a102c1ed1ba506fe1428135037d0646031828282df0e6c1c383bd239102661b3806881131b841a14015845208bc44c808913c60054496834d144a15742a68a2101320e240c887a9050e3d443bf85f71ec900562a68a210452289400a8a07150a27d200ac099071215341148a25045e22641f88db908aa02bc5148541002a09d4787844500e20e6c10286df22a600a40b74099845208bc44c83f1013108a607483a1140e0e241f884390b963a4c29d8029130608a444c835301e6089a114c029140e288404482fd032228447ae82290c5205dc3088fef060508be5128a2107e2062c2a6819105763d747a8856d0a0a0e242b9869d04ca) (ReplayFast.packedGroup 6 0x67433881b908ce066c6d4847b038203fc0df81cf0c1a18143a882db08de06840de41cf893a073c16d849d033a19c40dc84671b5211ec0e0810901fe06fc23784bf057a009c6e081bda32603820cdc19d0ce212746d481c1021203fc11281b908ce073c16d81bd038a06fc23784c1097e12e415e90450336009a0e7c10901fe472c2ac802706063f2c0df41c588f618a474e8805060506e603881b9210107066c08df3016e069a0dfc7350b3902be84e80ae835735946f980b7035502be4f7821f050a04cc0578a28833b06f415682a7033a08fa0decda90361040e13881d1020506ee1b282a6836715240dd41b185ce03820cdc54904ea066a0d6c0270db649da0cfc133033e0c242978e890a9d06861c08dc10a46152a0cfcaab14d6294c1e98aa68337170c2c785c6833300ec496419586a6460a010c0212491061e0c3896083270b7415041918dfa1cf20c4c47d1ee21194280417f8c0614f20bbcbff0ace30420bac927002e24b20b9ca170872289a0b5c4610575059e2308e00807b14ec2e184cd030e00f2010c0210d4e3a12002c0051421056602083370f01055e28489648093091c02440e581ca0cea0a6c2ff0299055630f82ca801b176c006414d8a8a15f20a0c0290452234a09fc2650b0504ee7d79004827318648e84135858e22ea094c5cf006502ae055892c822708f4020410da48e0a9a076c0351305038e30c880c81c300a4020c041029902fe5148901075a23ca055c55d144901ce464812880a30a9c13980268073173c01c4041826200a40284007819e001c5108321005225ea003c007008200a401d4041819e00a4028823d1306001c0208a290c46289430a87f50fe201cc49682e70ba20dc41598ded12c602ac1878a110a12054c29f8a1a815718547ff845f1f0e27f2039c0291306001c5128041145214cc2ae8351018d01060148007144a18540678051130601cc02080bf125a02ac0a981e106a63f0c08640bf8c2a0d443958723021a04f420440ab85ce0dac1ac80ab13c60d7c31d806b01c102ae1a5862f0d92477419a40419306014430a8a2b0a6a173c02081e102a6159417380ab13c60d2c8ee8a7881570dac51585cf06be0d74055807100d6044c050845f240a00cc50d8a110a2a3f4a055c2a9034e09cc05540419456260c02080e3017d010651585cf0a6a18542b28040817f173c53c82650c2a18bc3428983017e0142039c007144a260c06780510c2a076403989e3069609b487c862f0e461cec342810d1456099c7fc892d04ca02fe17380bf02a603b43fe8198821b36b47bc89fd01df005450d407383b2001c51289830c2a033c03981f303d603bc496806306a2150421a8dad022503be4c180e1145602fc071c30b05160bf205fc9830c2a1d5439d80be81c31e943c940bf80a20b9c29a85cf1ff20994815811324560bf2039c1d9000e28944c180cf00a218540a980ed06a61d54317873b0d0a0664030804105ce18ec5158ff904ca0a92020c153130603b4204892c8077005c3c040078052033c039811308ce0aec230803b0082001c05f8be101de3a840a0808f1be62d9205fc13f027a2d943308c54800f441402884e709d20ae40c180bf01c234ec8828153000e07140fb40e1a20a024404782ed0fba049c0a980e1000e49d44d488a4817f01ec3ee807680833b7c02080bf1d3616b423784c109cd02fe05f8cf31782102c68640bf89ce130423780e3162101068d2865f09ce13a425b84c303820f5201dc2bb08ce033c089803b1d36010476f80bf037e4694588865e817f3b7c74d8467019e36046f98093250e0432020cdf3017e010415c813917de04d45e94139827204f45e64041982e04e462a403b88ce033c089805112620464075803b05722bb4077403b8576119c0678edf08de46940208dfb0075044e4b9832113f903be62a8be11bbe360460b813b16c901ce067805102aa20740678cfd02a607840ab8073078645ac1d08481095e035c3028ef109ba14146df87250ec23d3c4c1861907c901ce0678153022603bc2748bd500e60da433088a482af23bc08980ef09d22f9a0aac155103a260c0ab861d1b8625c20abc5050a1230344bc4155819e138c1908a07103a033c19081550a0a14246068a1a82ab033c19081570a4e11840aa415781e21c8c39087031a6a41fc24a83890bf23b7c2ac86330a720f82067c029107e005c41c81571edd02ce312850b08e6185c8d386a31c021dbc4b18e1b036602cc38884310586033c2584157864600a4414835306a22054141881e82ab0bf44ce405186464454028415391320c84014887c81df03bc0768974829b0c8c41f411f84de0d741a24101807e07a207bc475012d03663108d93233211541ec8d9a81a722ec1d688ae81570cf488040a78a421462051c0d7028a0cca029c19b01b2065486b4049a3b2195a01cc53500e23e2c22a80528003000423840198072017c00c403f93aa00fc024885700e234f47c3899306d23eac31a80d902fe1d442af839d1396009c13982070b4a028c0c484a722ba108a051c1730ed61384874403f809201c437891d919fa00fc4c9917f0de60d9c0bf4051864623aa024c0491f5618d406c8d3d01d209d44e8404986d23e1a01fc1f100a100f688e8822806b22640798a068067142c8c484f8800b0c7c4bb4003806a096401e82550006)) (q (ReplayFast.packedGroup 6 0x2514515801513fa0e346fc407f88c23692025c0151455001611e8005113236a40f88be9020a012a002c9f506a60014512801b84260ec451580150c8a27f2002ca2106a627d430c847d000a12941c483a1088227f2002c23d203228841a989f50c32006c1ac800506ca1184186810d020220444fe84671b3a01fc4e58250800b27d4510861908fa24b40028f8f24e60e2490a89fc800b4064510835313ea186426f800513b244bc4fe401b81f61d4400d849d0abd006e0c59019144227d430c8f771f1e03ac07d838900360e841cf89fd08b640dc4968677015e0dca00dc353047a2894109801a812f025c11e80d90202049c08c80f508ae034407ac2bb0226025c11e80d90202049c08c85510c3211845e5892d027a047444c8da901e90476230861906a6047209ec811027904764fe920514563ffc16685cb145218a41a64119847a000451289f50aa2084c1d78a071b5222641a9801b094635d200dc0010aa2006c51240d9822608f40938119063e25c42b88d9301b20f2c49f89748233044c11e8097024e141c4fa8119023a354c5b6824f1911047628384611a3104662548518812f044c11e8097063e08a40938119023a040423b8461025200cc41783271455047626f80f5863e281c11e82290c32052a04bc23d022625c44bd8097020213842a880d98002364c06c811c812f03d44bd84df02a6044c11e855112ea11d42d28461012e1c5c4c040978a72025c7a74153847a169a07ac0f50233044c15d823d0002288411e8001144a15448be8461075e281c26f810104d2488c1a98161060e226207ac1130232137c74580d113ea288407a8a07029711845e5892d027a104c4fe413d940e00fc076851a81eb046426f855101a308f4140831f12e225d40898509026218743168f530ebe1d9c38187150e5242f4801877b0a4e0e4c0c680d1035e118c07a4119822608f408c831f12e2040427082811036364c08ec45b0489046608e823d020227d40898477047a28842708519103604644fe924708b600cc41785cb07ba390451541278502288208ec23d020214440894119995e0904647411394360c7c014897882230c7c4714109a33a0ff2081c37d070a1662080c00511c103e6003883e80bf173c462405d88be03a41c48df9064e3ffa02dc9ab1112019448b405987d613c42e0403d807a016431687f480b318743fa403d8fea005c3f480290f8203e402d875f00ba1bdc363805f00b2430c01e803f0206007c4058f210ffd00f63af8101007a48843fa831f0f4d00f601e85de82031b1c86187d2807b09dc052803c81f3042402d875f00ba03e408041098ebe017429d87ee820300a43e040f98ebe1bdc36387610fea184c02f8059218603e4790810902020d4c3654109807e040c79a87fe82031e842dd879681f3202c2dd89dc80bb1cfc02f805d0b69016e3af873f00be01742da87ef00b61fd400b875f0e2a1b1c340805f00b203e43da853b005200b422787ad0f62430c2658f1d0f5e1e4408087b281f3042401480f882130d447b687f481f31fd400b87cf0a761d94323875f0e2a1fd402d805f005a113c3e487c31e3a1f2c21c85cb01f217b2081c03f0ff23c9c4ee40ff860a001a060c65104ee0b8204ac029000d021604a841e800f042407f83210262010400380851452166c51287f50fe2040c0608a2108c204440a9811306a20c2c1a58199200e278c5158459029609dc06180710b8e1b541b041138c3242e47068fff1f06078c0ee813d0a1a0adc20486ae821303fc19081310082001c0428a290b36289408186190212288427384610222054c02b819906a20cbc10e41118c320652084c13109d1040e07f813105f9021607f8321026201040428337125a0d4415d861905ae2882042c1310ac6021207fc0c111a204c400385510076166c4b8897f118e03e6230897a818304c408940af84d6009a041c375074901ae26a836309ad015e0ce8057035201c46d48083033a015c0d281eb005202bc31481d9035201ac0388da908f6128425281ab0712405c9248465031213241bd81270fee3cc43ba8047034204cc184819f023214d443040af833a015c0d480711b52020c6d480858b3a001a041c18301c1015e0418057015e042423d849f018203fc04280f8810703046d4819d08f6070402b849f015e03fc11281df143e182404182db0b3a427407081b108ce040c815408380ae030404181830b4103e60e881b306050306057847b00ae127c6d4819d0382042406081111cde0e7c1ba862905b6167408e40c188f603fc6d4802701823fbc91d80e0818318a423d819d01fe015c013849f01f2377c06040f98c5211ec0ce80ff00ae009c24f80f903d6030631a80c081f3067407c89b7209e01c438682ac81f318a423d80ff00ae009c24f819b1ab2123c07c419b88f6067407f8057004e19c424f8d6f1ac203e66dc80c19d6a47641f185a4815f015c07f819d0ce206b423d849f071236a40e080ff02220e7c1ba8a1f0c1218a406080890b3a135422180ae80af066c24e80ff033a03e402b8635108a06e207cc22504ee1944170834480af066c07f819d035a06f40998467033612746d4819d08f603fc02b80f90bbe06fc1f08d2281f318a430183bd01f1015e338811f00ad06f60848da90343005c0ac419b9b52042407f819b0c0606c40e2419b893a) (ReplayFast.packedGroup 6 0x98c08b41ab83de078c10781aa85c31da492d401788f2005c140864308ee08a216ec1610579073e81b81e0836f073c0de81b721e207ea16dc19b206d0b5e0ad811685ab199c13442bb87960aea169c39505750b461d682ba859713ac24642c789d6147a161c4eb07fd0b062758400803b13f400e42bf89fe007215ec50100390ae61f8801c856b0fdc00e417d82fa0072159c3f900390ac61f9801c85530fb400e42a18a2a007214fc517003905e60bc801c853b122400e429b89160072131c4830039025e1698096846f151c1314109887e0422024c049046d04b6314812c81670e7c059423f800a08fa0b7c47f02dd04ee1ee85110275079e7c081e6851f4884134428b910a127a02dc61900b62aca142cff11f623e42141c31305030bcc0ed427b842e085410c427988f6137c8b0410d800a06aa039c02500e50006000810c81ef000407b42718002289200bc001002d0666000819880ff000403f418d80020632077c00101dd049e0008126829700040a5405b8002016a136c001146d0056000801481db0004076405f8002017a055c001015504d6000813484d7000420340bf800202fa069c00101a500d6000803484d3000451442678002105a12cc001062d0956000829c84a700041a7425180020d82127c001056904ce0008132826f000409b424b80020f82090c0010241091e000829e848b00048f6424380021fc2120c0010f7108fe0008328845f000453a422980022842113c001146508860008a92843f00044df421b800227f210cc0011291085e00089aa842300045314209800229aa0fdc00110cd07e600088b483ef000446041f38002260a0f7c001136907a60008a0683cb000448141e38002255a0f0c00112cd077e0008a2083bb000451741db8002278a0ecc00114610756000892c83a7000445441cf800223ea0e2c00112bd07060008900837f000448b41bd8002233a0dcc001111106de00088d68367000447541b1800222ea0d7c001113106ae00088fe8353000445c41a3805200fc956800683430004515416782ce0aea0cfc0010b9e25b20afc15f044d06760008a250326089a070c00101c105d61dc83e7226d05ce1ce916e82cb303400e415b88fa0072048c5410122026c13d848482b30ac400e413f9ee20072064cf871a7a09cc09f9081019206e209fc39b07bd045e27d801c8227436400e410da52e222207cc38d057503de515920513f903c6048827881c3025441f40c580e2007409f8179023e19c431a80a106ce0fa430d40438da2044a01dc0c5057500b6078851a802f25ec444898f02ca26fa003c03b01f1000600b8001000e187401482bb1b0e00b41449221050648ec7a782650eca1d743238d35082a00142c1871701c21184404402d805a018c49c402d822e473c0db4017800200b40008017000e0aec07b922101d248ec13a83bb05ce144c7a78389003a096c3af876500861c0c37490bd021a0f5a07bc00100520aec7b780f722b625ea07bcf4f0eca191c2d48461243a231c2f685090b9600742d78172802f000429d844e800f00a430e82bb000e18b43b28647084247a42308280800f00a400382430052000422b8040800f00a430e862d0ece1d7469a80010a760aec14080f7226a007408084831ece09141c6831880033d3c3af819d00023dac1a881748003000400b819d051e2252000c0290316005c003800102b2004c3f28a1d13f618740ad419d802e00a44be411185de0daa024c04905f501367198f970099007650d801d002e1874088802912f2285414184d3124504460028111005223520cdc38f057504fe0f5916880ff172c2e8807e814b1a5c3aa408d93be0aea00eca1b1ede00a410d819d033622441a989c9003a270c0468981014a271442888d5027e48ea052d221033d023630e85bb014a172c4d1808d0575067e00288d4833b0d2c8b1419b913e0d4c4c440398072018a0ccc3510052235a0cac3cf0575064e1c882ba831b173c51d4189800208420bbc4670c3204ac55b4153820a07ba0a5d22124761394514414985fe19aa077c0ef145505060a48140827b05dc60e4127947208544c7411d8456096a08cc25906d5044e2528cf907bd04362308a0081eb0e7c8b740b388fe3a5a01ec03d0165038601e889c81b300f431e40d1807a1aba04bc23b1a62080c867407fa51228a2025c5d9095500565318a5f1f3229aa002c029002a00144b84015802a001618f8004802b08f4014812708c2038404b8131002a15443de86130c3a18b438b875f0eca1d744c086471a6a4874285810109063d9c122808d07a20ecc90c85cb121216ec4b74015847a00a40008983000b288418e883f060a025c0028a0713ea01fc4968619002a11841d78a2501a20dac0ec81f10a5e226401a872306a61adc381804b04964552068c4610c320b6402583530696291c44c89e30a0a00fc88381f10345012e6ce8945009627f200ac359047a0c7441f8305012e001450389f5002a11841d7830d144a04047248f9507b2141429391a10e461c842fc87030e7e34d424981db071203a4515407f847a2884114861917c9006e1078192802b058418e87f10c32005444c817913c60d2c00d8a2508c22f2c496803f13fa36748128dad0a1e14346f5884e802b0c7441f8005140e0c1411e861906a6118403f85050a16040424184fb07b2))) (q (q (ReplayFast.packedGroup 6 0x3e0a02bc3a1005636a4781812501ae1d441cf8027040208b411584cd0142177c24d84cf09a2044c1608a2d08a500ae6ef80d7220a3a84085808f00ad003e23d808b0742035c1cf80270c121d440488ea11b5208d404583a1026628b424e80fd073e035c3a880911d4236a40378145004e080c1038ddf00f6016c04b809f0126283c088825f0b361334125800f002a00ac5e28293190d025e04583a1145a127407e839f01ae1d440488ea11b5201ec09981450712377c04b80cb0f0e00140db409781160e841cf80d70ea202447508145004e080c10380a1012e026679980c30f4a447412d85a0812f022c1d0849d01fa0e7c06b875101223a845ad860908f6209415e82c708f60e840998da90712054428e8005244206da048c6091bbe11ec04781cb024a0b8402bc0572075022e4f380e0810b075410781b280ef00140d940039272000c129406d9b52001a034c09f20c205fa00ac269002a0682031c1cf0411008e0e980f303b100460088022808305ac0ef4015849612b2008c0031326007c038400380ee0054020800906a201a412282710006058400881e902e210cc00f821500c6323c2ce81cd001a0244036815309ce3222038c09500e101de0ef8271008200241a880690c2a086c2a1822880e3121c06740698052001c6d4802280cf11ec88740598bae188c25688011fe9012e0b581e0808b142407c83da808700a42d3846703123212020c01f03a900ee00281bc80730f641aa40238006077c00481e9002a007c0b086490e3604e40ea401582f20102004c02903e5000e00f80630086052402080030126002400a81a520760034134823b0c46008c1a18365007203841248123044a05d41ce859d071209c412e8c730cce06640de4039803e018c006862b01460894013823906f20162011c00d04d2183c17886090c1a0be436d819d00b205b41c4839d073609c4111853302a2091c234401583e20382004c093003e018c1f583f5013240ea001c01f00c6010c0a48041031600e40d381a501d6000c1ec84190012023c03680bb016e0b1c1fd80230a8e0df41bb803b002a0d0c1a385bd008a09140978f4501ce033c2438db71d16091c0f181ef06a2351a022c32d09520abc7d38269012e0254099813d02d204545808c2b1b9a309a00ac01f00c6010c01c81a70006106400480b7008201b41fd837d0706023c16380bb07b20694075860906d6005485181511d4100561ac824507563d1407380cf090e0054500822f08be10ea004c149001201dc04483010109000e00f8063008600e40d281a700820114163808f00ce0d7c5da8077085e01a4180834902de043c025800306d5011600f8063008600e40d281a70292010402280bd017602dc038808b0da207fc06e82cb06f20dfc270803a8117007c0318043203e0ce404580a384920382045c239044a0d242e085750b122d2413081b280e3007c03180430072069c0d2804501760daa022c01f00c6010c01c8041014201dc04486e100ce183418086db03ae0d240b7846d021e028c20f8205028e0e7472a82451a0634640ca8b6c8083007c031804300820ad415f82bd08a20b7a021d213068e0d14306929c8083007c0318031029200e40d381a50de61b6c013834702ca0a6c06b8249050e1f7c15e80cf016e16fc06d84bb011500e60f5838680630a7415982bc805704847ff401f805603140158179008200e40158179023e19c4018801f0dc211240898254807300ac0bc83430c1e010a015c0390056007c13880450342173c07b820907ba04ec4d88ac304421d0402b87310e0a093c5008fd1229603ac1888db503e5011601c82771eae0d1430680c08073007c1388161007200140f282e7008a082403881a1074e18ec06080b906d501c629a80b50b9e0f74122871900e1011601c800503ca0b9c00f82711a8a032481581a1140209940c980448073007c138840d034200e407b407180ae2802021c11f0ce20af400e811b0892069c37082a3068900c61318025003900ae03880311f0d007e00f817905e600ac2248041857a0a7414d81ac805705e433880890c1e183418082ff057a1bac2af4025853e0a84050401f807e04cc01f801f03420104012843300ae007c01f85050342086c0159205140100ae07c8ee91e5a29ca012c01f034200fc0158057008603d491084670266091410d83dd1a1e0b0c1608131013e009411981028263112c16140f58056007c2ef824b04d200fc18482e701e9010e01580570c56181c02b814d0516010c24e91c8805700fc00f802b0c0a157c099846703420e246c78701060e18a412585df0dd6344c020c3dd043500ae01f8525007e04cc233830b04d2488400f81a11af2062c020813103e2092417e83890dd644ac02a821b07ba0bec63f8d0f18a22d8c0da802b049a388a17ec13308ce48840d0821b03d20f7407c8cf105fa23c4161430b807e007c2b1824b0bbe0c2c184c46702660c22185c01f0ac6092c0d08537007e48ec89f826500c204cc2d9874504361bf483c43098ac616946914307860e08240948210860f091c1ee8a730dea1c4c12284ee85fb0f7422e8cf10586112c08142fb94e61bf43a985f481eb0a9c139873501ea0f7a179c179057e059400e838303590afe0bc82be85df11cc24b419d813a024c21340c38186170a0afc15f03390ba61ec841085cb) (ReplayFast.packedGroup 6 0x23201ac0f305dd00be0c082bc804b082409982da803b04cc7ff4001800205f4047809d0112183c1af834504ee0684132802f03e60bfc306817b0136007c15e801d004a0f6428284790dd6157c1388f1f1ec61cec1a9878300be18ca000c00105c609bc1534001806a1b6c01a860d00861c343288000808700d43078d79003e43140288043014201d41588053054901460b98054808743140d081f300a209c4153860f003e099419f82bd003a0f643ef8f631e3e003c1a9874503ee07e40218190800335e401a81f300a20c04304860f003e0b9c175870d056209c430c81170a0a4bf4012806902aa092c2cf896319220d4c0004055806a0c04304860f1af21b6c15482bd022e0cfc97e82a71f7a0b9c386802500d21134134824b0b3e342c168810080a70cfc15e4051804205cc36d4021834204cc0f98619003e00844a240359af207cc02981a1003e173c028805504e200d4024c01f035d00d629a85cf0c32007c1a985690d961cac53c873b0e0a1dfc1328285068211e41ac800f006a01240f440558c32015402b835300823ffa02bc1f7036205ac019405584c60b12028c1a1003e09a429b862300a209a40d085cf0c3201f42f782d9054e099400a835302d607da029c27703763cba028c74b0e921cfc69a8284809318547fa85f90326125a021c1a9072e07e2015c011005500de0d0876f0d0609a400a80590526065a018c2b9083d00ae0218009060a094c30c800f006204e43ac86cb0e1234d435c8049005606840288077062617ec029803703bd014e4b1850903bd0146182821504e203a41c4914b03564884134913d0a122802015c043005600c2024c0310086002402481a10057173c0154049860a094c30c87591a6a04e4384800f0b520144042821504e20124311828e80a3186436586b90626025417a82f7048607a4077823f043646cc35f839907160362024c619042a09c402492210266013e1668268806300140218009060a094c00781e3037a00c42e8815f04d100c60f0830504a61864018404982b20ae4282846a80870024182800f01d900de09c871b001e172c2e88269006e09c410a9211018e04dc2fe8f0f07b240bc15c40378a823d542cd915f23b20c6a015c0090c320c14129872b0efe1d6438f8043005600dc13440438bfe0bc42fd8284806f002430c830504a61b2c35c8005062608541388009060a094c30c922103ca00c60b58ffe8057002430c830504a61b2c35c87590e3e1cac3bf874b095a25a4311853705e20a12010c353035d003e0208029006e00ac010804913ce10744f383890102003c13888c900620aac0218273034201bc2cb403193ce0e2400780308093003c003403788ce0082015c00f00d90086007802b0052001c26f89e700420e246d48073010209c401b88c9008606842cb806f0db609cc1a0836500a1010e13a86310556106c2e340378056003c014800713ce0e2413880030b2e0684464847b0c2a199c13486291ffe3fbc03f403184e2000c0558d74805703844f38029071236a4015800f04e2000c03792a706de0682015c389006e003c015804f00a609e2015cda90712003c13885970342492475a84df0c2a11ec282802b1aea1e6433385fd04d214ac31481d100a613641818125254e169c163827b047a3e0c7ff8429206a02a414b80df056e09040b180d08057003c75a84df1b520a7c1508081005600c40248f03099e377c9538a05008603943c54053801e020a027c2d504e1012600784df005604b42ce403781c2137c68d402b80ce003e00784df01c1003e7b0800f004f2764070400f812a033c4f3839f01f6137c0148049001e11ec027860922ee00dc86e8027040e0aac910802a806f003c04a80cf09be013c9168503089a11ec4f3839f0c1245dc01b80fb02ba07b40fa8053073e028474680270462251c1038098809f003c04a80cf09be04cc23389e7073e00dc07d804908f6013c0ae81ed03ea0b1402a80570142009c07884f71d1a251c2d0911d0239015e22884491eaa092c68e405593ce0e7c07d84df08f6466c2478ea50522045c262824b1a2630c42768d20809f003c04a80cf09be00dc099846713ce0e7c1c480fb005201246c090dd009e024c6bb80550306094c02d805709aa0efc04382910416099400a405788f6141422882a1089a11241e48f550ede1cac0d086fd0efe29cc133404fa1ba137c09989e7073e0e24014847b00d6009c002804f1c760ab40db404f89be00dc02792211996156c08c8257120e1b4c10540499b520382007c00f0022003c06b847b0116279c1cf8057004e1b6c14c827d058a012411584cc80af035c3a8800f0116279c1cf812509be015c06b847b01221b6c0c782c5099e13141fe81090896092c0998d1c81230684007808b13ce0e7c08384df00ae035c23d809105fe20d40d682c5099e094c03d826902260b0404b80a3013e038c0dc40a3842e186402c409f87ba01945df4097837e038c10c409193ce0e7c45e408b81ae441475190eb0215015e06b87511eb100ae1c48a2d0266016c002821b03be06f43ea81fa801f035c045839f004e003c01591d913521692015c00f01160e8418a802b1b5201bc06b839f00ae050c0f980af2442099430c801480af377c02b8dc90529015e04583a1001e0c540158da900f601bc0a2805704b60b64516813300b6)) (q (ReplayFast.packedGroup 6 0x260008071000b00040ad8003000e00a400781f3000a01bc1a591c900122774113858503ba09b41c480330a4e0634391800d0dee0612006c15b001e0b5c93880a68013068c0004005800e0014138922100ed001601481f30c32002410d8133033640d40028061227e06ca004c00700020024005c00d0025002601481f30c32000c3ac871f0c5e1b2436582810002056c0d085350aa6084c0d982e7054e099453c85b7031a0f6416e8f288007001c014800303e6002c2ee80090342000430c842b014a09c2005c029000607cc0088001001e001c00587930b9600541a98056802b002c00180070a82011c3c985cb000200a40f98619001e11e4000800f12c63fd4122835905661b6c797400b8052008400140098052000c00a81f28007008c00c8011001200a4129801b0ede1bf40d08001001e11e4000800f0016173c02b89630a0a091400182d700ca0ba2011c0090265006e004813300320024014801104a6001c011800b0036166c76f8389003f007c000800f1c0204d481a40238012004400e401f80c607da00cc009002200a400c4009803e1864004401f83be00a4008825302ce00440148253004a09c4000800f043e071410a8d7500460e24075801e804b009c000402384e20874004401f8002003c09f824502d6383200ec02922fa094c00f801d0015007e014917d04e2078401281f6803b00a48be82530002003c00f801d1c0206c200fc001001e38040e2401d805245f4138819b0fa9006e0148011002e006630c812b00f6119c02d40178436005c129803b0002003c00c821f12f621a402e81c880331cac3bf862f0d5a000400781df035e006c02e81c123fa068200bc25304e2463c3a5821b007606240ef83d108be09642d38baf21ce3212005c001001e08447008208800f038400585df0496005c003801e802b0d4c02440078016005c00a824b0bbe00040088007005205dc0c182530039005e00089d9002a002c12580110342001c134802904e245f400b81f305ce33142b48048802f094c146804b1ffd005600580290002177c1258023080a00ac138917d0b3a005408281f317d60c3c64840158496000400782690c46068429b806f002a1dbc39587590cce2b0c4fc871b0e720b4c1ec81fd002e15ac00c815b019a00ba015c9d90001008e000800b0496177c0038029004605dc0c189390039008e005824b0bbe007e23381330b3a348a009c00f02b60ae4053801e8017038400380010026053c007800b078a167413882690002003c011802b048a10cc68482bb059100ae2d480ee804709c41348001001e008c3ef84331ac200c41c48330804709a4000800f003e09146cb401f85720b5a009c13308ce0004007800b078a004c00382690052007c17382ed090e01e4015401f8002003c0998467000e002c1e2801304d200a400f81f1004616740c1807b0057094c02d82cc804704cc23382690002003c68082d101a6087c1a985d1088d007e099826906d60d64056401384d2000400784e708ce04cc67f82d10451002e000800f0a8e002c11b8013016617041a48001001e111422881330b3a0b5c1228d1e80270004007819d078d002e00083770016003c1f782b308660914074813304fd002e1f78466800f001c000800f0b4a070c005800504d21694000800f0ba202fc0a08d0b030e3402005c00110360382003c02904d209c4000800f000a04040ef80bf059d000e0f0850b03890006004801303b600041a98049000500060ef80050002000c0d982e72189000600380010005001e30c872b0efe1d5439d87590a1206842e781571b7a35cc6e240038016000c30c830504a600ac7bd80068017002c086801303b60a2400f800b060a00ac080401f88e6000c40381ae8017007c10a827100160a2401583510006186409c872b0e121dfc011802d034200f401a91fd03ed00d601e8289001600ac00f821504e204e438483510c32008c01680f3006a0e241e08036807b0a24005802b003e0854138800302721c241a88619004600b40d880f3244200da016c00301d20e2406a8d910361008e30c8a01045e37b4147401f83d2000c144800b0056007c0d881f706a203fc01e401f86a21864079813908061c2435c915480170d4400580130006008c30c86cb0d720a0a005c01313ba18641a883050016049a009c1df00ee004c138834b011a07a2009c6190696002e910826902d60b32003c003060a078c1358fa10389000e001801f00ee004c4ee81d9000e00fc910913f03ba010c13485d10066089c022843704c6141408b816503cd001e001801f002607644ee807705ce09c400381dd008600b406781f106d60d640268227072e0104282800b0a120f64172400b872e186439e8df90df21cc4382800a8083149c29691a0805b09c4001801f0026076400381dd072e010c4ee802d20fe1c1c38186fb0e46103c87d83d90a0a0b941364007800601dc1828006802701dc0018619060a0d2c87c873b0082013c003c013000d013e30c800300ee0d2c87c873b008209c43ac86c505ce08f4144825100a204dc1d4813308ce3e0c0f8820d0b2e311c05886a1038e0daa020c03f02960684074801d1efe0c92001c0770082000c30c8011060a24e4910804e808716144ee4003860a000c021805184e218643aa87330aaa064c0f4404384e208540f183050006) (q (ReplayFast.packedGroup 2 0x6840f9828100220e241d0859704e10046000800b0c3218bc35d81a102b6003c09f849f01d6139c18980fb005e10ac1ec8271158608540cf400d8012000c01480051272001c233813300f6016c10d8017003e0e241e0801c801300040ad800f23920e240018029000a24e40038009074209c42cb800b0341) (ReplayFast.packedGroup 1 0x1001e08a4001800703be05ac09481a1006600e440740038006001c0148001000a24e4004800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30259 : (runProg 6 (evenMask 217) (s30259,get4 s30259 0) p30259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h69 h82 h91 h94 h96 h100 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5466 u27 27) u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u69 69),(R Z7223 u44 44),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z309 7),Z4941,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1072 u69 69),(R Z5777 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2119 121),(R (R Z7557 u44 44) u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3452⟩,⟨⟨Z476,(R Z5163 u124 124),Z476,Z476⟩,⟨(R u121 Z1280 121),Z6774,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7825 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3707⟩,⟨⟨(R Z646 u69 69),(R (R Z5323 u27 27) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1701 65),Z6890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4772 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R (R (R (R Z5492 u27 27) u91 91) u112 112) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1973 u118 118),(R (R Z7288 u44 44) u52 52),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4972 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1102 u54 54),(R Z5826 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7618,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R Z519 u27 27),(R (R Z5213 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1410 28),(R Z6797 u82 82),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7847,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3758⟩,⟨⟨Z689,Z5364,Z689,Z689⟩,⟨Z1755,Z6941,Z1755,Z1755⟩,(R (R Z2715 u100 100) u120 120),Z4107⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4839 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z972 28),(R (R Z5665 u100 100) u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2010 71),Z7454,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326⟩,⟨⟨(R u71 Z366 71),(R (R Z5040 u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z6719,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R Z7684 u44 44),Z2224,Z2224⟩,Z3585⟩,⟨⟨(R u28 Z563 28),(R (R Z5256 u100 100) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6818,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2544 121),Z3805⟩,⟨⟨(R u7 Z725 7),(R Z5390 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),(R Z7027 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4255 u27 27) u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4899 u124 124),Z247,Z247⟩,⟨(R Z1021 u92 92),(R Z5718 u112 112),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u56 Z2047 56),(R Z7494 u82 82),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R (R Z5093 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u32 32),Z6752,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z7778 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3649⟩,⟨⟨Z599,(R Z5285 u112 112),Z599,Z599⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6867 u52 52),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3860⟩,⟨⟨Z771,(R (R Z5427 u27 27) u91 91),Z771,Z771⟩,⟨Z1894,(R Z7163 u44 44),Z1894,Z1894⟩,(R (R Z2873 u120 120) u127 127),(R (R (R Z4342 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4653 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z5473 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z7265,Z1928,Z1928⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z316 7),(R Z4950 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5789 u112 112),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R (R Z7561 u44 44) u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3470⟩,⟨⟨Z485,(R (R Z5193 u27 27) u91 91),Z485,Z485⟩,⟨(R u28 Z1291 28),Z6780,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2404 63),(R Z7830 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3713⟩,⟨⟨(R Z651 u69 69),Z5332,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1712,Z6895,Z1712,Z1712⟩,Z2657,(R (R Z3989 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4784 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R (R (R Z5501 u27 27) u91 91) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,(R Z7328 u44 44),Z1977,Z1977⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z337 7),(R Z4977 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5845 u112 112) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,(R Z7625 u52 52),Z2189,Z2189⟩,Z3528⟩,⟨⟨Z541,(R (R Z5217 u27 27) u91 91),Z541,Z541⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R Z6801 u82 82),(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7851 u44 44) u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5369,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z6951 u82 82),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2719,(R Z4182 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4852 u112 112),Z163,Z163⟩,⟨(R u28 Z978 28),(R Z5676 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),(R Z7466 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3337⟩,⟨⟨(R u71 Z370 71),(R Z5061 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z6725,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,Z7707,Z2230,Z2230⟩,Z3596⟩,⟨⟨Z577,(R Z5266 u124 124),Z577,Z577⟩,⟨(R Z1499 u125 125),(R Z6837 u52 52),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2551 121),Z3826⟩,⟨⟨(R u71 Z740 71),(R Z5395 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,(R (R Z7032 u44 44) u52 52),Z1817,Z1817⟩,(R Z2771 u125 125),Z4275⟩⟩,⟨⟨⟨Z270,Z4921,Z270,Z270⟩,⟨Z1044,(R Z5730 u124 124),Z1044,Z1044⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7500 u82 82),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3422⟩,⟨⟨Z436,(R (R Z5098 u27 27) u91 91),Z436,Z436⟩,⟨Z1220,Z6758,Z1220,Z1220⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z7790,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3656⟩,⟨⟨Z620,Z5299,Z620,Z620⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6876 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2633,Z3866⟩,⟨⟨Z785,(R (R (R Z5445 u27 27) u91 91) u100 100),Z785,Z785⟩,⟨Z1899,Z7171,Z1899,Z1899⟩,(R Z2877 u127 127),(R (R Z4347 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4714 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R (R (R Z5479 u27 27) u91 91) u124 124),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),Z7273,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z4958 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1081,(R Z5798 u112 112),Z1081,Z1081⟩,⟨Z2145,(R (R Z7566 u52 52) u82 82),Z2145,Z2145⟩,Z3493⟩,⟨⟨(R Z491 u66 66),Z5200,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1305,Z6786,Z1305,Z1305⟩,⟨(R u63 Z2413 63),(R Z7835 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3722⟩,⟨⟨Z657,(R Z5352 u100 100),Z657,Z657⟩,⟨Z1726,(R Z6899 u52 52),Z1726,Z1726⟩,Z2661,Z4055⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,(R Z5549 u124 124),Z956,Z956⟩,⟨(R u7 Z1987 7),Z7391,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z342 7),Z5006,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z6029,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2212 u44 44),(R Z7639 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3546⟩,⟨⟨Z546,Z5229,Z546,Z546⟩,⟨Z1461,Z6806,Z1461,Z1461⟩,Z2507,Z3778⟩,⟨⟨(R u7 Z710 7),Z5376,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z6974,Z1788,Z1788⟩,(R (R Z2740 u54 54) u61 61),Z4215⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4872,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u28 Z987 28),(R (R Z5685 u100 100) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),Z7474,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R (R Z5073 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z6733,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,(R Z7725 u52 52),Z2235,Z2235⟩,Z3610⟩,⟨⟨Z585,Z5271,Z585,Z585⟩,⟨(R u62 Z1518 62),(R Z6852 u44 44),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2582 u52 52) u54 54),Z3830⟩,⟨⟨(R u71 Z748 71),(R Z5410 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z7063,Z1831,Z1831⟩,(R u63 (R u56 Z2830 56) 63),(R Z4306 u124 124)⟩⟩,⟨⟨⟨Z293,Z4927,Z293,Z293⟩,⟨Z1053,(R Z5748 u124 124),Z1053,Z1053⟩,⟨Z2083,(R (R Z7518 u44 44) u82 82),Z2083,Z2083⟩,Z3428⟩,⟨⟨Z456,(R Z5132 u100 100),Z456,Z456⟩,⟨Z1235,(R Z6762 u52 52),Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),Z7803,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z628,(R (R (R Z5315 u27 27) u91 91) u100 100),Z628,Z628⟩,⟨(R u1 Z1666 1),(R Z6880 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2642,Z3875⟩,⟨⟨(R u96 Z796 96),(R (R (R Z5449 u27 27) u91 91) u100 100),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1905,(R Z7198 u44 44),Z1905,Z1905⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R (R Z4361 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4753 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z886,(R (R Z5484 u27 27) u91 91),Z886,Z886⟩,⟨Z1954,Z7284,Z1954,Z1954⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4964 u27 27) u91 91) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1093,(R Z5817 u112 112),Z1093,Z1093⟩,⟨(R (R Z2162 u44 44) u46 46),Z7607,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3501⟩,⟨⟨Z506,(R (R Z5208 u27 27) u91 91),Z506,Z506⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z6791 u52 52),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7843 u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3738⟩,⟨⟨(R Z678 u46 46),(R Z5357 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1730,Z6912,Z1730,Z1730⟩,Z2665,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4807 u27 27) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z968 u91 91),(R Z5575 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u7 Z1995 7),Z7416,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z5019 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z6713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z7678 u44 44),Z2220,Z2220⟩,Z3566⟩,⟨⟨(R u28 Z552 28),(R Z5247 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1484,Z6813,Z1484,Z1484⟩,(R u121 Z2535 121),Z3786⟩,⟨⟨(R u7 Z719 7),(R Z5383 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1802,(R Z6988 u44 44),Z1802,Z1802⟩,Z2757,(R Z4245 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,(R (R Z5700 u100 100) u124 124),Z1015,Z1015⟩,⟨(R u56 Z2038 56),Z7482,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3376⟩,⟨⟨(R u65 Z418 65),(R (R Z5088 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z6744 u44 44),Z1182,Z1182⟩,⟨Z2239,Z7769,Z2239,Z2239⟩,Z3642⟩,⟨⟨(R Z595 u92 92),Z5277,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1553,Z6858,Z1553,Z1553⟩,(R (R Z2607 u118 118) u122 122),Z3840⟩,⟨⟨Z758,(R (R Z5421 u27 27) u91 91),Z758,Z758⟩,⟨Z1871,Z7145,Z1871,Z1871⟩,(R u63 Z2839 63),(R (R Z4329 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4933,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1060,(R Z5766 u124 124),Z1060,Z1060⟩,⟨(R u57 Z2102 57),(R Z7547 u82 82),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3446⟩,⟨⟨Z469,Z5142,Z469,Z469⟩,⟨(R u121 Z1268 121),Z6766,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,(R Z7812 u44 44),Z2336,Z2336⟩,Z3674⟩,⟨⟨Z635,(R (R Z5319 u27 27) u91 91),Z635,Z635⟩,⟨(R u65 Z1694 65),Z6886,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,Z3879⟩,⟨⟨Z811,(R (R (R Z5457 u27 27) u91 91) u112 112),Z811,Z811⟩,⟨Z1914,(R Z7208 u82 82),Z1914,Z1914⟩,(R u57 Z2940 57),Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4582 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5467 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u69 69),(R Z7225 u52 52),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z312 7),Z4944,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1073 u69 69),Z5779,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2121 121),(R Z7558 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3456⟩,⟨⟨Z478,(R (R Z5176 u112 112) u124 124),Z478,Z478⟩,⟨(R Z1282 u91 91),(R Z6777 u52 52),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2347 u125 125),(R Z7827 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3708⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5325 u27 27) u91 91) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1703 65),Z6892,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5495 u27 27) u91 91),Z940,Z940⟩,⟨(R (R Z1974 u110 110) u118 118),Z7302,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z334,Z4973,Z334,Z334⟩,⟨Z1105,(R Z5830 u124 124),Z1105,Z1105⟩,⟨(R Z2186 u122 122),(R Z7619 u44 44),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3519⟩,⟨⟨Z523,(R (R Z5214 u27 27) u91 91),Z523,Z523⟩,⟨(R u28 Z1414 28),(R Z6798 u82 82),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2453 u127 127),(R Z7848 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3759⟩,⟨⟨(R Z699 u94 94),Z5365,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z6944 u52 52),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R (R Z2716 u100 100) u124 124),(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4840 u100 100),Z141,Z141⟩,⟨Z973,(R (R Z5670 u100 100) u124 124),Z973,Z973⟩,⟨(R u71 Z2012 71),(R Z7459 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3327⟩,⟨⟨(R u71 Z367 71),Z5043,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z6720,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2225,Z7686,Z2225,Z2225⟩,Z3586⟩,⟨⟨Z573,Z5260,Z573,Z573⟩,⟨(R (R Z1496 u94 94) u125 125),Z6824,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2547 121),Z3806⟩,⟨⟨(R u71 Z733 71),Z5391,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),(R Z7029 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2767 u118 118) u125 125),(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z263,Z4904,Z263,Z263⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5723 u124 124),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z2048,(R Z7495 u82 82),Z2048,Z2048⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R (R Z5094 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1210 96),Z6755,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7781,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3651⟩,⟨⟨Z603,Z5288,Z603,Z603⟩,⟨(R u96 Z1640 96),Z6869,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2613,Z3861⟩,⟨⟨Z776,(R (R (R Z5429 u27 27) u91 91) u124 124),Z776,Z776⟩,⟨Z1895,(R Z7165 u52 52),Z1895,Z1895⟩,(R Z2874 u120 120),(R (R (R Z4343 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4659 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z859 u82 82),(R (R (R Z5474 u27 27) u91 91) u112 112),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1931,Z7266,Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4952 u27 27) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5790,Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R (R (R Z7562 u44 44) u52 52) u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3471⟩,⟨⟨(R Z487 u66 66),(R Z5196 u100 100),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1299 28),Z6781,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2407 63),(R Z7832 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3716⟩,⟨⟨Z652,(R Z5333 u112 112),Z652,Z652⟩,⟨Z1717,Z6896,Z1717,Z1717⟩,Z2658,(R (R Z3990 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4787 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,(R (R (R Z5504 u27 27) u91 91) u124 124),Z944,Z944⟩,⟨(R u7 Z1981 7),Z7348,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,⟨⟨(R u7 Z339 7),(R Z4994 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5848 u112 112) u124 124),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2200,(R Z7627 u44 44),Z2200,Z2200⟩,Z3531⟩,⟨⟨(R Z543 u91 91),(R (R Z5218 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z6802 u44 44) u82 82),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,(R (R Z2478 u46 46) u64 64),Z3763⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5371 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,(R Z6954 u82 82),Z1765,Z1765⟩,Z2731,Z4189⟩⟩,⟨⟨⟨Z164,Z4864,Z164,Z164⟩,⟨(R u28 Z981 28),(R (R Z5678 u100 100) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z7469,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨Z386,Z5063,Z386,Z386⟩,⟨(R u71 Z1165 71),Z6726,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,Z7713,Z2232,Z2232⟩,Z3602⟩,⟨⟨Z579,Z5268,Z579,Z579⟩,⟨(R u62 Z1507 62),Z6848,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2556,Z3827⟩,⟨⟨(R u71 Z742 71),(R Z5399 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z7038,Z1819,Z1819⟩,Z2825,Z4283⟩⟩,⟨⟨⟨Z287,(R (R Z4922 u27 27) u91 91),Z287,Z287⟩,⟨Z1046,(R (R Z5736 u112 112) u124 124),Z1046,Z1046⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7507 u82 82),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3424⟩,⟨⟨Z440,(R (R (R Z5100 u27 27) u91 91) u124 124),Z440,Z440⟩,⟨(R u96 Z1222 96),Z6759,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2295,(R (R Z7792 u44 44) u52 52),Z2295,Z2295⟩,Z3658⟩,⟨⟨Z621,(R Z5301 u124 124),Z621,Z621⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6877,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R Z2634 u52 52),Z3868⟩,⟨⟨(R u96 Z787 96),(R (R (R Z5446 u27 27) u91 91) u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1900,(R Z7172 u52 52),Z1900,Z1900⟩,(R u56 Z2888 56),(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4734,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,(R (R (R Z5481 u27 27) u91 91) u112 112),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),Z7277,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5800 u112 112) u124 124),Z1082,Z1082⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7574 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3495⟩,⟨⟨(R Z492 u66 66),(R Z5201 u112 112),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1313,Z6788,Z1313,Z1313⟩,⟨Z2423,Z7836,Z2423,Z2423⟩,Z3733⟩,⟨⟨Z663,(R Z5353 u100 100),Z663,Z663⟩,⟨Z1727,Z6900,Z1727,Z1727⟩,Z2662,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4802 u27 27) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u91 91),(R Z5557 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u7 Z1990 7),(R Z7392 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z343 7),Z5008,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z6081,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,Z7660,Z2216,Z2216⟩,Z3547⟩,⟨⟨Z548,Z5230,Z548,Z548⟩,⟨Z1464,Z6810,Z1464,Z1464⟩,(R u57 Z2509 57),Z3780⟩,⟨⟨(R u7 Z713 7),Z5378,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,Z6977,Z1789,Z1789⟩,(R (R Z2741 u54 54) u61 61),Z4223⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4874 u124 124),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1002,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1002,Z1002⟩,⟨Z2024,(R Z7477 u52 52),Z2024,Z2024⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R Z5076 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z6740,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,(R Z7727 u44 44),Z2236,Z2236⟩,Z3611⟩,⟨⟨Z587,Z5272,Z587,Z587⟩,⟨(R u62 Z1519 62),(R Z6854 u52 52),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2585 u54 54),Z3831⟩,⟨⟨(R u71 Z749 71),(R Z5413 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7077,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4929,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1054,Z5757,Z1054,Z1054⟩,⟨(R u57 Z2086 57),(R (R Z7520 u52 52) u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430⟩,⟨⟨Z459,(R (R Z5136 u100 100) u124 124),Z459,Z459⟩,⟨(R u57 Z1242 57),Z6763,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7808 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3670⟩,⟨⟨Z629,(R (R Z5316 u27 27) u91 91),Z629,Z629⟩,⟨(R u1 Z1672 1),(R Z6883 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2643,Z3876⟩,⟨⟨(R u96 Z798 96),(R (R (R Z5450 u27 27) u91 91) u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1908,Z7199,Z1908,Z1908⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R (R Z4362 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z5486 u27 27) u91 91) u124 124),Z887,Z887⟩,⟨Z1957,(R Z7285 u52 52),Z1957,Z1957⟩,Z3018⟩,⟨⟨(R u71 Z330 71),Z4968,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1098 u54 54),(R Z5818 u112 112),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2171,(R Z7608 u44 44),Z2171,Z2171⟩,Z3503⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5210 u27 27) u91 91) u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z6793 u82 82),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨(R Z2449 u112 112),(R (R Z7844 u44 44) u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3739⟩,⟨⟨Z679,(R Z5359 u100 100),Z679,Z679⟩,⟨Z1743,Z6920,Z1743,Z1743⟩,Z2696,Z4077⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4808 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u91 91),(R Z5582 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),Z7418,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u71 Z363 71),(R Z5027 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z6714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2221,Z7679,Z2221,Z2221⟩,Z3570⟩,⟨⟨(R u28 Z554 28),(R Z5248 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1485,(R Z6814 u44 44),Z1485,Z1485⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨(R u7 Z720 7),Z5384,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1803,(R Z7014 u52 52),Z1803,Z1803⟩,Z2758,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5703 u100 100) u124 124),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2041,(R Z7483 u44 44),Z2041,Z2041⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5090 u27 27) u91 91) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1186 56),Z6749,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2240,Z7771,Z2240,Z2240⟩,Z3644⟩,⟨⟨(R Z596 u92 92),Z5279,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z6859 u44 44),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3854⟩,⟨⟨Z762,(R (R Z5422 u27 27) u91 91),Z762,Z762⟩,⟨Z1874,Z7146,Z1874,Z1874⟩,Z2863,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4935 u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1064,(R Z5769 u112 112),Z1064,Z1064⟩,⟨(R u121 Z2112 121),(R (R Z7548 u44 44) u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3447⟩,⟨⟨Z470,(R Z5146 u124 124),Z470,Z470⟩,⟨(R u121 Z1270 121),Z6767,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7813 u44 44) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z637,(R (R (R Z5320 u27 27) u91 91) u112 112),Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z6887 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647,Z3880⟩,⟨⟨(R u1 Z814 1),(R (R Z5458 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),(R Z7209 u82 82),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2941 57),(R Z4497 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4614 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5469 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z7258,Z1924,Z1924⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R Z4945 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1074 u69 69),(R Z5781 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2123 121),(R (R Z7559 u52 52) u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3458⟩,⟨⟨Z479,(R Z5181 u124 124),Z479,Z479⟩,⟨Z1288,Z6778,Z1288,Z1288⟩,⟨Z2401,(R (R Z7828 u44 44) u52 52),Z2401,Z2401⟩,Z3710⟩,⟨⟨(R Z649 u69 69),Z5329,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1704 65),Z6893,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R (R (R Z5497 u27 27) u91 91) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7304,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z335 7),Z4974,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5833 u124 124),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7623 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z526,(R (R (R Z5215 u27 27) u91 91) u112 112),Z526,Z526⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z6799 u82 82),(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,⟨Z2463,(R (R Z7849 u44 44) u52 52),Z2463,Z2463⟩,Z3760⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5366 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z6946 u82 82),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,(R Z4845 u100 100),Z159,Z159⟩,⟨(R u28 Z975 28),(R Z5672 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2013 71),Z7461,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3328⟩,⟨⟨(R u71 Z368 71),(R Z5052 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z6723,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,(R Z7701 u44 44),Z2226,Z2226⟩,Z3589⟩,⟨⟨Z574,(R Z5261 u112 112),Z574,Z574⟩,⟨(R (R Z1497 u94 94) u125 125),Z6834,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3808⟩,⟨⟨(R u71 Z736 71),Z5392,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1815 u100 100),Z7030,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2769 u118 118) u125 125),Z4269⟩⟩,⟨⟨⟨Z267,(R (R Z4906 u27 27) u91 91),Z267,Z267⟩,⟨Z1023,(R Z5725 u112 112),Z1023,Z1023⟩,⟨Z2052,(R Z7496 u82 82),Z2052,Z2052⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5095 u27 27) u91 91) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1213 96),Z6756,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7787 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3653⟩,⟨⟨Z609,(R Z5290 u124 124),Z609,Z609⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6874 u44 44),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2629,Z3862⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5443 u27 27) u91 91) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1897,(R Z7167 u44 44),Z1897,Z1897⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4345 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4702 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5475 u27 27) u91 91),Z873,Z873⟩,⟨Z1937,Z7267,Z1937,Z1937⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1078,(R Z5794 u124 124),Z1078,Z1078⟩,⟨Z2131,(R (R Z7563 u44 44) u82 82),Z2131,Z2131⟩,Z3472⟩,⟨⟨(R Z488 u66 66),Z5197,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u28 Z1300 28),Z6784,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2409 63),(R Z7833 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3718⟩,⟨⟨Z653,Z5334,Z653,Z653⟩,⟨Z1723,(R Z6897 u44 44),Z1723,Z1723⟩,Z2659,(R (R Z3991 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4795,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z947,(R Z5521 u100 100),Z947,Z947⟩,⟨(R u7 Z1984 7),(R Z7388 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4995 u100 100) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5858 u124 124),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2207,(R (R Z7628 u44 44) u52 52),Z2207,Z2207⟩,Z3534⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5220 u27 27) u91 91) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1447,(R (R Z6804 u52 52) u82 82),Z1447,Z1447⟩,(R (R Z2479 u44 44) u64 64),Z3775⟩,⟨⟨Z705,Z5374,Z705,Z705⟩,⟨Z1773,(R (R Z6955 u44 44) u82 82),Z1773,Z1773⟩,Z2735,Z4191⟩⟩,⟨⟨⟨Z166,Z4868,Z166,Z166⟩,⟨Z982,(R (R Z5680 u100 100) u112 112),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z7470 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨Z387,Z5064,Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z6727 u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,(R Z7714 u44 44),Z2233,Z2233⟩,Z3606⟩,⟨⟨Z581,Z5269,Z581,Z581⟩,⟨(R u62 Z1509 62),Z6849,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2560,Z3828⟩,⟨⟨(R u71 Z745 71),(R (R Z5401 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z7048,Z1822,Z1822⟩,(R u56 Z2826 56),Z4289⟩⟩,⟨⟨⟨Z288,(R Z4925 u100 100),Z288,Z288⟩,⟨Z1049,(R Z5741 u124 124),Z1049,Z1049⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z7508 u44 44) u82 82),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3425⟩,⟨⟨Z452,(R Z5127 u100 100),Z452,Z452⟩,⟨(R u96 Z1225 96),(R Z6760 u44 44),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2310,(R Z7799 u44 44),Z2310,Z2310⟩,Z3661⟩,⟨⟨Z625,(R Z5308 u124 124),Z625,Z625⟩,⟨Z1659,(R Z6878 u44 44),Z1659,Z1659⟩,(R Z2635 u52 52),Z3873⟩,⟨⟨(R u96 Z790 96),(R (R (R (R Z5447 u27 27) u91 91) u100 100) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1902,Z7195,Z1902,Z1902⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z4354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4736 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R Z5482 u27 27) u91 91),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z7278,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z327 71),(R (R Z4960 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1087,(R Z5805 u124 124),Z1087,Z1087⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7586 u52 52),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3498⟩,⟨⟨Z493,Z5202,Z493,Z493⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z6789 u44 44),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2438,(R Z7837 u44 44),Z2438,Z2438⟩,Z3735⟩,⟨⟨(R Z675 u46 46),(R Z5355 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1728,Z6909,Z1728,Z1728⟩,Z2663,Z4065⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4805 u27 27) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,(R Z5564 u124 124),Z966,Z966⟩,⟨(R u7 Z1992 7),(R (R Z7393 u44 44) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z5010 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z6681 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2217,Z7662,Z2217,Z2217⟩,Z3550⟩,⟨⟨(R u28 Z549 28),Z5231,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1469 u61 61),Z6811,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u57 Z2512 57),Z3782⟩,⟨⟨(R u7 Z714 7),(R Z5380 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,(R Z6978 u44 44),Z1790,Z1790⟩,(R (R Z2743 u54 54) u61 61),Z4231⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4876 u112 112),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1003,(R (R Z5696 u100 100) u124 124),Z1003,Z1003⟩,⟨Z2030,(R Z7479 u44 44),Z2030,Z2030⟩,Z3373⟩,⟨⟨(R u1 Z402 1),Z5080,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z6741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,(R (R Z7728 u44 44) u52 52),Z2237,Z2237⟩,Z3613⟩,⟨⟨Z590,Z5273,Z590,Z590⟩,⟨(R u62 Z1520 62),Z6855,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2586 u52 52) u54 54),Z3833⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7078 u44 44),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u63 (R u56 Z2834 56) 63),(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4931,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1056,(R Z5759 u124 124),Z1056,Z1056⟩,⟨(R u57 Z2089 57),(R (R Z7537 u52 52) u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨Z461,Z5138,Z461,Z461⟩,⟨(R u57 Z1244 57),Z6764,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3671⟩,⟨⟨Z631,(R (R Z5317 u27 27) u91 91),Z631,Z631⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644,Z3877⟩,⟨⟨(R u96 Z801 96),(R (R (R (R Z5452 u27 27) u91 91) u100 100) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1909,(R Z7200 u52 52),Z1909,Z1909⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R (R Z4363 u27 27) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z888,(R (R (R Z5488 u27 27) u91 91) u112 112),Z888,Z888⟩,⟨Z1963,Z7286,Z1963,Z1963⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z331 71),Z4969,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1100 u54 54),(R Z5819 u112 112),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2177,Z7613,Z2177,Z2177⟩,Z3505⟩,⟨⟨Z515,(R (R Z5211 u27 27) u91 91),Z515,Z515⟩,⟨(R u28 Z1408 28),(R Z6794 u82 82),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7845 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3756⟩,⟨⟨Z680,(R (R Z5361 u100 100) u124 124),Z680,Z680⟩,⟨Z1744,Z6927,Z1744,Z1744⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4809 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z970,(R Z5655 u100 100),Z970,Z970⟩,⟨(R u7 Z1997 7),(R Z7419 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u71 Z364 71),Z5031,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z6715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R Z7682 u44 44),Z2222,Z2222⟩,Z3581⟩,⟨⟨(R u28 Z558 28),(R (R Z5251 u100 100) u112 112),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1487,(R Z6816 u52 52),Z1487,Z1487⟩,(R u121 Z2541 121),Z3801⟩,⟨⟨(R u7 Z722 7),Z5386,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z7018 u44 44),Z1805,Z1805⟩,Z2761,(R (R Z4253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4885 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z5710 u112 112),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u56 Z2042 56),(R (R Z7484 u44 44) u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R (R Z5091 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1195 56),(R Z6750 u82 82),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2241,(R Z7772 u44 44),Z2241,Z2241⟩,Z3645⟩,⟨⟨(R Z597 u92 92),Z5281,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1581 96),(R Z6861 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2610 u82 82) u122 122),Z3858⟩,⟨⟨Z765,(R (R (R Z5424 u27 27) u91 91) u112 112),Z765,Z765⟩,⟨Z1879,Z7147,Z1879,Z1879⟩,Z2864,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4937 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R (R Z5772 u112 112) u124 124),Z1067,Z1067⟩,⟨(R u121 Z2115 121),(R (R Z7550 u52 52) u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3449⟩,⟨⟨Z472,Z5151,Z472,Z472⟩,⟨(R u121 Z1271 121),Z6770,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7814 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z641,(R (R Z5321 u27 27) u91 91),Z641,Z641⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2648,Z3881⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5462 u27 27) u91 91) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u69 69),(R Z7210 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z2945 57),(R (R Z4506 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4642 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5471 u27 27) u91 91) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z7260,Z1925,Z1925⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),Z4946,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1075 u69 69),(R Z5784 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2125 121),(R Z7560 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3469⟩,⟨⟨Z482,(R Z5188 u124 124),Z482,Z482⟩,⟨(R u28 Z1289 28),(R Z6779 u82 82),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2402,(R Z7829 u44 44),Z2402,Z2402⟩,Z3712⟩,⟨⟨(R Z650 u69 69),Z5330,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,Z6894,Z1706,Z1706⟩,Z2656,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4780,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z942 u27 27),(R (R Z5499 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7327,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z336 7),Z4975,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5841 u112 112) u124 124),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7624,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R Z540 u91 91),(R (R Z5216 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u32 32),(R Z6800 u82 82),(R (R u28 (R Z1416 u27 27) 28) u32 32),(R (R u28 (R Z1416 u27 27) 28) u32 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7850 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3761⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5367,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6947 u82 82),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R Z4131 u27 27) u91 91)⟩⟩,⟨⟨⟨Z162,(R (R Z4847 u100 100) u124 124),Z162,Z162⟩,⟨Z976,(R (R Z5673 u100 100) u112 112),Z976,Z976⟩,⟨(R u71 Z2016 71),Z7463,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3335⟩,⟨⟨(R u71 Z369 71),(R (R Z5058 u27 27) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z6724,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2228,Z7705,Z2228,Z2228⟩,Z3591⟩,⟨⟨Z576,Z5264,Z576,Z576⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6835 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2550 121),Z3823⟩,⟨⟨(R u71 Z739 71),Z5393,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1816 u100 100),(R Z7031 u44 44),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4271⟩⟩,⟨⟨⟨Z268,(R Z4919 u124 124),Z268,Z268⟩,⟨Z1032,Z5727,Z1032,Z1032⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z7499 u52 52) u82 82),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R (R Z5096 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1219 96),Z6757,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7789 u52 52),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3654⟩,⟨⟨Z615,(R (R Z5296 u112 112) u124 124),Z615,Z615⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6875,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2632,Z3863⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5444 u27 27) u91 91) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1898,(R (R Z7168 u44 44) u52 52),Z1898,Z1898⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4346 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4713 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R (R Z5476 u27 27) u91 91),Z875,Z875⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7270 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4955 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R Z5796 u112 112),Z1079,Z1079⟩,⟨Z2136,(R (R Z7564 u52 52) u82 82),Z2136,Z2136⟩,Z3489⟩,⟨⟨(R Z490 u66 66),Z5198,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u28 Z1302 28),Z6785,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2411 63),Z7834,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3719⟩,⟨⟨Z654,(R Z5338 u124 124),Z654,Z654⟩,⟨Z1724,Z6898,Z1724,Z1724⟩,Z2660,Z4053⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,(R Z5540 u124 124),Z950,Z950⟩,⟨(R u7 Z1986 7),(R Z7390 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z5000 u100 100) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5864 u124 124),Z1129,Z1129⟩,⟨(R Z2210 u44 44),(R Z7630 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3545⟩,⟨⟨(R Z545 u91 91),Z5225,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1455,(R Z6805 u82 82),Z1455,Z1455⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3776⟩,⟨⟨(R u7 Z707 7),(R Z5375 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R (R Z6957 u52 52) u82 82),Z1787,Z1787⟩,Z2738,Z4199⟩⟩,⟨⟨⟨Z184,(R Z4869 u112 112),Z184,Z184⟩,⟨(R u28 Z984 28),(R Z5683 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),(R Z7472 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z5071 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z6731,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R Z7723 u44 44),Z2234,Z2234⟩,Z3609⟩,⟨⟨Z583,(R Z5270 u112 112),Z583,Z583⟩,⟨(R u62 Z1510 62),Z6851,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2581 u52 52) u54 54),Z3829⟩,⟨⟨(R u71 Z746 71),(R Z5406 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z7049 u44 44),Z1825,Z1825⟩,(R u63 (R u56 Z2827 56) 63),Z4291⟩⟩,⟨⟨⟨Z289,Z4926,Z289,Z289⟩,⟨Z1051,(R Z5745 u124 124),Z1051,Z1051⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7517 u82 82),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3427⟩,⟨⟨Z453,(R Z5128 u100 100),Z453,Z453⟩,⟨(R Z1231 u120 120),Z6761,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7801 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z626,(R (R Z5313 u27 27) u91 91),Z626,Z626⟩,⟨(R u1 Z1663 1),(R (R Z6879 u44 44) u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2640,Z3874⟩,⟨⟨Z795,(R (R (R Z5448 u27 27) u91 91) u100 100),Z795,Z795⟩,⟨Z1903,Z7197,Z1903,Z1903⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z4355 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4739 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R Z5483 u27 27) u91 91),Z885,Z885⟩,⟨Z1951,(R Z7283 u44 44),Z1951,Z1951⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z328 71),(R (R Z4962 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5812 u124 124),Z1088,Z1088⟩,⟨(R Z2161 u46 46),Z7605,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3500⟩,⟨⟨Z500,(R Z5206 u124 124),Z500,Z500⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6790,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2440,(R (R Z7838 u44 44) u52 52),Z2440,Z2440⟩,Z3737⟩,⟨⟨(R Z677 u46 46),(R (R Z5356 u100 100) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1729,Z6911,Z1729,Z1729⟩,Z2664,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4806 u27 27) u91 91) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z967 u91 91),(R (R Z5570 u112 112) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u7 Z1993 7),(R (R Z7409 u52 52) u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z361 71),Z5016,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z6685,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z7668,Z2219,Z2219⟩,Z3564⟩,⟨⟨Z551,(R Z5233 u124 124),Z551,Z551⟩,⟨(R Z1472 u61 61),Z6812,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u57 Z2518 57),Z3784⟩,⟨⟨(R u7 Z716 7),Z5382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z6987,Z1791,Z1791⟩,(R (R Z2744 u54 54) u61 61),Z4238⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4878,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1006,(R Z5698 u100 100),Z1006,Z1006⟩,⟨Z2035,(R Z7481 u52 52),Z2035,Z2035⟩,Z3375⟩,⟨⟨(R u65 Z415 65),(R Z5086 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z6743,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z7729 u44 44),Z2238,Z2238⟩,Z3620⟩,⟨⟨(R Z593 u92 92),(R Z5275 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1521 u32 32),Z6857,(R Z1521 u32 32),(R Z1521 u32 32)⟩,Z2589,Z3835⟩,⟨⟨Z754,(R (R Z5420 u27 27) u91 91),Z754,Z754⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7080 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u63 Z2836 63),(R (R Z4326 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4932,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1058,Z5764,Z1058,Z1058⟩,⟨(R u57 Z2095 57),(R Z7539 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨Z467,(R Z5141 u112 112),Z467,Z467⟩,⟨(R u57 Z1245 57),(R Z6765 u82 82),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R Z7810 u52 52),Z2334,Z2334⟩,Z3672⟩,⟨⟨Z632,(R (R Z5318 u27 27) u91 91),Z632,Z632⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645,Z3878⟩,⟨⟨(R Z806 u112 112),(R (R Z5454 u27 27) u91 91),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1911,Z7201,Z1911,Z1911⟩,(R u57 Z2939 57),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4769 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R (R (R Z5490 u27 27) u91 91) u112 112),Z924,Z924⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7287 u44 44),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),Z4971,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1101 u54 54),(R (R Z5821 u112 112) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7614 u44 44),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3506⟩,⟨⟨(R Z518 u27 27),(R (R Z5212 u27 27) u91 91),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u28 Z1409 28),(R Z6795 u82 82),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7846 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3757⟩,⟨⟨Z683,Z5363,Z683,Z683⟩,⟨Z1746,Z6939,Z1746,Z1746⟩,(R (R Z2714 u120 120) u124 124),Z4105⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4811 u27 27) u91 91) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5661 u100 100) u124 124),Z971,Z971⟩,⟨(R u71 Z2007 71),(R Z7421 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3321⟩,⟨⟨(R u71 Z365 71),(R Z5036 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z6717 u82 82),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,(R (R Z7683 u44 44) u52 52),Z2223,Z2223⟩,Z3582⟩,⟨⟨(R u28 Z560 28),(R Z5254 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1490,Z6817,Z1490,Z1490⟩,(R u121 Z2542 121),Z3803⟩,⟨⟨(R u7 Z723 7),(R Z5388 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1808,(R Z7023 u44 44),Z1808,Z1808⟩,Z2764,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4887 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5715 u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u56 Z2044 56),(R Z7489 u82 82),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R (R Z5092 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1198 56),Z6751,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2272,Z7777,Z2272,Z2272⟩,Z3647⟩,⟨⟨(R Z598 u92 92),(R Z5283 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 Z1582 96),(R Z6865 u44 44),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3859⟩,⟨⟨Z769,(R (R Z5425 u27 27) u91 91),Z769,Z769⟩,⟨Z1893,Z7158,Z1893,Z1893⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4338 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4940 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5775,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),(R Z7552 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3451⟩,⟨⟨Z473,(R Z5155 u124 124),Z473,Z473⟩,⟨(R u121 Z1279 121),Z6772,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7823 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3691⟩,⟨⟨Z644,(R (R Z5322 u27 27) u91 91),Z644,Z644⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2649,Z3882⟩,⟨⟨(R u1 Z823 1),(R (R Z5465 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),Z7222,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u57 Z2946 57),Z4539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30259 ok30259)
