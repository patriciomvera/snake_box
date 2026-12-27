import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s41219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 909828290939273254) (lf 57349)) (node (lf 87046201075363972919820304) (lf 1117004865827602443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 1035933475868033088) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051153) (lf 8560081960708442816524) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1400971) (lf 3490135) (lf 1044953873154637912) (lf 1400971)) (node (lf 7046750217) (lf 8264916049926136627228) (lf 7046750217) (lf 7046750217)) (node (lf 15503843527) (lf 1044925281758674980) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 8191147083631627206676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 100064618266635) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 864785692227010604) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 6493992579054663139336) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007735) (lf 7674755344256643710998) (lf 1007735) (lf 1007735))) (node (node (lf 6862900449933387776138) (lf 1008906381418037302) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 1116992771199893558) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 828743704692031500) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018081) (lf 1044936279357980704) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1138823) (lf 3424567) (lf 8560289140584953397286) (lf 1138823)) (node (lf 2885984291) (lf 136348502523990) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 1035940071327170636) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025113761) (lf 7969903243938975268876) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3490145) (lf 8191327257303536304202) (lf 112711552835717)) (node (lf 12550774955) (lf 8043618171436002656284) (lf 12550774955) (lf 12550774955)) (node (lf 14564237449) (lf 7231754255613330292744) (lf 14564237449) (lf 14564237449)) (node (lf 8121032805) (lf 828747003898052630) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161240211) (lf 85770967367708) (lf 14161240211) (lf 14161240211)) (node (lf 4362477615) (lf 981879283478380588) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 7969741112153366380552) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 7969732114849716273178) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10478164982626875817996) (lf 102260353220619) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 34638576050203) (lf 9150503897146556252218) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 7453160222693544607756) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 972878686393663536) (lf 4630814725)) (node (lf 303139) (lf 119856096591962) (lf 303139) (lf 303139)) (node (lf 13356277955) (lf 8456536150) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7969669061156398088212) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 3408241) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786292772) (lf 981870486714236956) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175256455500821782538) (lf 8781316786604770230280) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 129757540335786) (lf 7969732112650693017622) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 86871553228934) (lf 85770362912779) (lf 86871553228934) (lf 86871553228934)) (node (lf 105564995944592) (lf 8264979114614571089974) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 8781442887394336833544) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 8560226083593100328986) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413179532) (lf 102263910547514) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559227) (lf 1008908579568877626) (lf 12953559227) (lf 12953559227)) (node (lf 122060489244874) (lf 6051252709085342334988) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 8191147092427720228900) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3244363) (lf 999903583229689918) (lf 581639)) (node (lf 6912532515) (lf 136347495727115) (lf 6912532515) (lf 6912532515)) (node (lf 1614019) (lf 123153758847072) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798918) (lf 6125057704176870785044) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 85770363502620) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 6125012661583527231496) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503584176538181550126) (lf 7969786155846221561878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 7969930263337716285448) (lf 5839151171) (lf 5839151171)) (node (lf 1153058409375531192) (lf 7969741125347505913888) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10671579287) (lf 1116998269764829248) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 1035933474257289280) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 52232909938767) (lf 7453232280287582666764) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 8781587017975575740452) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3440941) (lf 1044936279760633894) (lf 155659)) (node (lf 106113677893777) (lf 119855827861590) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421881) (lf 112156897624140) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332555800657) (lf 1044936278015803404) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217805837) (lf 3440987) (lf 1071984267011932264) (lf 42334217805837)) (node (lf 7046832137) (lf 6863008536317934354460) (lf 7046832137) (lf 7046832137)) (node (lf 15637995717) (lf 118759604838488) (lf 15637995717) (lf 15637995717)) (node (lf 9076843046387410583718) (lf 999900282278887444) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 136348502523915) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8486367059599694495788) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697860) (lf 7453223270889304653832) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007715) (lf 8191327228716233981974) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539877081226) (lf 1035927978913873974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 1116992771602710582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 7453151215494289850380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7969930276531855818784) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3440955) (lf 855785095679164458) (lf 1335435)) (node (lf 3422904355) (lf 9329164374) (lf 3422904355) (lf 3422904355)) (node (lf 7121298999747529801888) (lf 1035940072937799756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345375905) (lf 8781650055176219508748) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 837755301054070812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077577) (lf 8559919828922833928200) (lf 15638077577) (lf 15638077577)) (node (lf 16040960227) (lf 6493974572352735019030) (lf 16040960227) (lf 16040960227))) (node (node (lf 1946329107) (lf 981870490002604060) (lf 1946329107) (lf 1946329107)) (node (lf 401453) (lf 1008900881242652716) (lf 401453) (lf 401453)) (node (lf 100949364644900102929465414) (lf 6494019600652427411464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147479) (lf 7453250302382673575962) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 1008908580172857402) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104749883086422042) (lf 102261292974138) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52233044189259) (lf 8781325796003048243212) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 7305766433879904206896) (lf 13221568645)) (node (lf 303109) (lf 1035951068658057312) (lf 303109) (lf 303109)) (node (lf 13624729795) (lf 1008926170010091610) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206660) (lf 6125012668180596998164) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1695889) (lf 3539313) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786243596) (lf 1116978477548617756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410282221763) (lf 6124994647185017716744) (lf 120410282221763) (lf 120410282221763)) (node (lf 893005) (lf 828753600967917590) (lf 893005) (lf 893005))) (node (node (lf 2214780949) (lf 837764098019508268) (lf 2214780949) (lf 2214780949)) (node (lf 417811) (lf 837769594705231926) (lf 417811) (lf 417811)) (node (lf 5436448785) (lf 972878683709308936) (lf 5436448785) (lf 5436448785)) (node (lf 206716307046488) (lf 6493992592248802672672) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 4228128799) (lf 105558888153099) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 9150620990736868098106) (lf 12953559197) (lf 12953559197)) (node (lf 6510321755) (lf 7453205258689818394636) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 936849888569327652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1630343) (lf 3391821) (lf 999906881764573252) (lf 1630343)) (node (lf 100617059360931) (lf 9329164388) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613957) (lf 1117019159478976612) (lf 1613957) (lf 1613957)) (node (lf 128108608643239) (lf 7010501419716539875348) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 819749695953223724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 7969687068957837836296) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 891813891356016662) (lf 7449976937) (lf 7449976937))) (node (node (lf 85232590957989897477251082) (lf 94566456066059) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091763) (lf 1035927976699150390) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 8191327221019652587528) (lf 1728659) (lf 1728659)) (node (lf 1007725) (lf 828759099197227040) (lf 1007725) (lf 1007725))) (node (node (lf 14966579351) (lf 105561572507659) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 981890278594658368) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418591) (lf 6494019602851450667020) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326241) (lf 828755801064947750) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 8560145025396877279270) (lf 548883)) (node (lf 864779649745649808) (lf 123151745466379) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389089) (lf 8265123241897275113548) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517664) (lf 8191210129628363997196) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 81000834017453136398098442) (lf 3162463) (lf 8781541996272953114686) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 14027382921) (lf 5460866824533992112136) (lf 14027382921) (lf 14027382921)) (node (lf 7047274597) (lf 7969930269934786052116) (lf 7047274597) (lf 7047274597))) (node (node (lf 10134659219) (lf 819740897712504843) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 1062963875027648652) (lf 8560027915313891016712) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 8781650060673777647638) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 1116992771199516683) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184567) (lf 8265006138411358617658) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038389123694614) (lf 8559955859918876213260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3252619) (lf 8560262115688654241824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3211583) (lf 972878685991010346) (lf 1597603)) (node (lf 15235063971) (lf 119856096378970) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 1035947767908483158) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564843680) (lf 6051207677487115059220) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 864776897073512476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476048404616) (lf 6051198663690790535176) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906463915) (lf 8191075027137100775446) (lf 15906463915) (lf 15906463915))) (node (node (lf 85771907383428) (lf 85768618082315) (lf 85771907383428) (lf 85771907383428)) (node (lf 401425) (lf 1035922479141126188) (lf 401425) (lf 401425)) (node (lf 16040730831) (lf 828759097586614280) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7010555466210603302938) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 1035930177937129530) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 8265123232001670463546) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 6493947545257412608012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8191246178216592326704) (lf 11074183301)) (node (lf 94569074278532) (lf 1117015860944044043) (lf 94569074278532) (lf 94569074278532)) (node (lf 15235375299) (lf 1035947767908565082) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422339960868) (lf 6125039689778361270292) (lf 13134568226422339960868) (lf 13134568226422339960868))) (node (node (lf 1302663) (lf 3252619) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 8486484144393913319452) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 7010438362724686807048) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 8191102048734865047574) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959255) (lf 981879282806915083) (lf 5972959255) (lf 5972959255)) (node (lf 12282388627) (lf 864791190724673590) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 7305766411889671651336) (lf 15101206735) (lf 15101206735)) (node (lf 136905775325369) (lf 7453223284083444187168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956091) (lf 8265060184905422045248) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321693) (lf 828752500785184780) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 1071957877390688292) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79174032212100) (lf 3457359) (lf 1044943977549987910) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 126452897923174) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687883331) (lf 738667312957390860) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 8560027921910960783380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436088337) (lf 3539325) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8486322023603420708908) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 828750301493461000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944113) (lf 1071957876451164182) (lf 7449944113) (lf 7449944113))) (node (node (lf 120407194837147) (lf 918834388870463542) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 981884781036519478) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352149) (lf 8781650052977196253192) (lf 14564352149) (lf 14564352149)) (node (lf 2105533) (lf 8560081971703559094304) (lf 2105533) (lf 2105533))) (node (node (lf 4362346525) (lf 981896878281670732) (lf 4362346525) (lf 4362346525)) (node (lf 7084410014100092207262) (lf 1008911876358930496) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 7453250294686092181516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 7674638259462424887334) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 7969930279830390702118) (lf 1138821)) (node (lf 1008911880453079184) (lf 9328951382) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744801) (lf 1008918473428697164) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025179345) (lf 7674737324360576057356) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479126669) (lf 3342687) (lf 8191327255104513048646) (lf 112710479126669)) (node (lf 102816082665643) (lf 9150404801462079504412) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564335813) (lf 6051162634893771505672) (lf 14564335813) (lf 14564335813)) (node (lf 860263) (lf 8560289130689348747284) (lf 860263) (lf 860263))) (node (node (lf 10403111059) (lf 864776894657298443) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 94564711579692) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 7010510420318724866056) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 828750302701420570) (lf 2023603) (lf 2023603))) (node (node (lf 51129237020685) (lf 864793392365174842) (lf 51129237020685) (lf 51129237020685)) (node (lf 16644513974) (lf 8043699252721969889338) (lf 16644513974) (lf 16644513974)) (node (lf 8120901719) (lf 6272568601973985820684) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 882806693846089776) (lf 4630585349)) (node (lf 12013887651) (lf 1117012562409111563) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 1117015860944044118) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 828744804740546580) (lf 6778806339) (lf 6778806339))) (node (node (lf 385035) (lf 3285391) (lf 385035) (lf 385035)) (node (lf 59926672416805) (lf 8043699236229295472668) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 6272631657866327261206) (lf 15235375275) (lf 15235375275))) (node (node (lf 5838921751) (lf 1116978478555529244) (lf 5838921751) (lf 5838921751)) (node (lf 105564995961004) (lf 1035922480751755308) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972615) (lf 7674638242969750470664) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 972878684917268506) (lf 16712130791) (lf 16712130791))) (node (node (lf 720662262378037388) (lf 1116994970222805003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855787295844221082) (lf 981886981804605498) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 7453178237092054122508) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 7305703376888051138596) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8191327243009885143088) (lf 1105927)) (node (lf 94569074278532) (lf 123154631475296) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512599404548) (lf 1035947769519194202) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8486511165991677591580) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 8559964864919107715080) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 828759098526138390) (lf 1957999) (lf 1957999))) (node (node (lf 5972860937) (lf 1008900883859898412) (lf 5972860937) (lf 5972860937)) (node (lf 20669939732) (lf 918834385313693750) (lf 20669939732) (lf 20669939732)) (node (lf 15101206673) (lf 7453376393276635529224) (lf 15101206673) (lf 15101206673)) (node (lf 1153058410315186392) (lf 8560027928508030550048) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805829787) (lf 105562445217856) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 918839885556187200) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 6272640659568023879692) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 7674755351953225105444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 352267) (lf 3260753) (lf 972891881070067792) (lf 352267)) (node (lf 2617548809) (lf 136347898544139) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504854511622) (lf 101165405528090) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127008828350631) (lf 7969741118750436147220) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 837764095402262572) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323595) (lf 8560009900915381501960) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479568) (lf 7453367393773962166294) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 102815008776339) (lf 981884780365135883) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 8486511180285328752694) (lf 105015642841255) (lf 105015642841255)) (node (lf 14497235092) (lf 6051198665889813790732) (lf 14497235092) (lf 14497235092)) (node (lf 14093884496544902529118) (lf 909828290536620064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 53330676293661) (lf 112156897542155) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144030826654) (lf 1035933474257403968) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 8781415867995595816972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 8781442903887011250214) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 936849888703545382) (lf 155653)) (node (lf 106113677910173) (lf 1117004867103031372) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 1116998269160849472) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 855785093665898508) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1663115) (lf 3178841) (lf 1071975470918910040) (lf 1663115)) (node (lf 3288637449) (lf 774704904525938716) (lf 3288637449) (lf 3288637449)) (node (lf 1035941177349128326) (lf 101166479269930) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 855785094202769428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 9060401163) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 828752500516749320) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 7969903249436533407766) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 100062269456391) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135801968320663) (lf 100064014663734) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 7010429357724455305228) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018049) (lf 7674755349754201849888) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204359) (lf 3522871) (lf 8781650069469870669862) (lf 1204359)) (node (lf 2886000675) (lf 136347495612427) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 1117004865827799116) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 8191264172823892541452) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 112711552966797) (lf 3514795) (lf 8560262142076933308496) (lf 112711552966797)) (node (lf 11745452195) (lf 8264979100320919928860) (lf 11745452195) (lf 11745452195)) (node (lf 15637979273) (lf 7453115184498247565320) (lf 15637979273) (lf 15637979273)) (node (lf 991337) (lf 7969687076654419230742) (lf 991337) (lf 991337))) (node (node (lf 7748434236364146507923) (lf 85767678558219) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401455) (lf 8486484153190006341676) (lf 401455) (lf 401455)) (node (lf 6375989319) (lf 8191102041038283653128) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 102263910219834) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909034) (lf 918836587021303866) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2040025) (lf 7674521151578461880332) (lf 2040025) (lf 2040025)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 999900284157935664) (lf 9463472261)) (node (lf 3020202019) (lf 123152013983751) (lf 3020202019) (lf 3020202019)) (node (lf 13624713411) (lf 1117019159478976598) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779))) (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 1008892084881113116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12175256455500754599946) (lf 5682272789415183171592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857051963562) (lf 8191093041535610290198) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 100065692762246) (lf 819749693805658123) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466419) (lf 837769592960401462) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 855785093397463048) (lf 5436465229) (lf 5436465229)) (node (lf 1693419988264484952) (lf 8781587012478017601562) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302559) (lf 918839882200645639) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 1035930175722520634) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 6125039685380314759180) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 8560081973902582349860) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3260747) (lf 1071961177267748926) (lf 1122439)) (node (lf 6912598055) (lf 136348770959460) (lf 6912598055) (lf 6912598055)) (node (lf 13758931139) (lf 9150621011627589025888) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 6493947543058389352456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 8191147084731138834454) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738724379) (lf 1035922481624170540) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578662) (lf 9150503894947532996662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 8191291192222633558024) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 8191102054232423186464) (lf 1040507) (lf 1040507))) (node (node (lf 12819095707) (lf 1116998268757737483) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 1116998268757917760) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825364451415) (lf 8191102043237306908684) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 8191327236412815376420) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 1071957877524906022) (lf 286731)) (node (lf 123705863938193) (lf 119852807929867) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421873) (lf 1035940071327055948) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332555735073) (lf 1071957875780075532) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 7969885257028256448574) (lf 80999653353768227677749252)) (node (lf 1333122667527847972) (lf 7084369465202851627036) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13356277897) (lf 122058139721822) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266164902) (lf 8191246162823429537812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 774704906874748956) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9150449846254446313516) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 7674584199774221926408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007667) (lf 8560262110191096102934) (lf 1007667) (lf 1007667))) (node (node (lf 1286173) (lf 1035927976698888203) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 7527136375461634375738) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 7674512144379207122956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8191291205416773091360) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3473723) (lf 891813892698193962) (lf 1597579)) (node (lf 11208532131) (lf 1008926169741606923) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1117004866230616140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564909264) (lf 8781695091172493295628) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 864776896133988380) (lf 1417261) (lf 1417261)) (node (lf 15638143113) (lf 5534689829625983565832) (lf 15638143113) (lf 15638143113)) (node (lf 16040960203) (lf 828750302432985110) (lf 16040960203) (lf 16040960203))) (node (node (lf 237589) (lf 1008892084880637963) (lf 237589) (lf 237589)) (node (lf 4362477613) (lf 8486511174787770613804) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 7674611231267590848538) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638235) (lf 1008908580441292858) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124557991190806554) (lf 1035930175722405946) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 6051225687487578062860) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260685) (lf 6494019616045590200356) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 7453340386469849055280) (lf 10000375941)) (node (lf 827429) (lf 1035951066443415563) (lf 827429) (lf 827429)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206628) (lf 828747003763834900) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1302667) (lf 3359091) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 85770363387932) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 6272568599774962565128) (lf 13758980291) (lf 13758980291)) (node (lf 892973) (lf 7305658333195195957270) (lf 892973) (lf 892973))) (node (node (lf 1543675913) (lf 864785690750451723) (lf 1543675913) (lf 1543675913)) (node (lf 3959873587) (lf 864791189785149494) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502292496) (lf 999900281473581064) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956300009) (lf 828752502127362080) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375612447) (lf 981890277923356683) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1035930177333149754) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 6125057699778824273932) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 972878685588357156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3457357) (lf 909835988728627270) (lf 1122313)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931077) (lf 126452293746788) (lf 13758931077) (lf 13758931077)) (node (lf 135805726957799) (lf 7305649324896429572116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8043600165833586163756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 6051252706886319079432) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449976913) (lf 936849887629803542) (lf 7449976913) (lf 7449976913))) (node (node (lf 85232590957989897410068490) (lf 837769595309211702) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957927) (lf 1116992771199778870) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 8560262102494514708488) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 7305703374689027883040) (lf 893021) (lf 893021))) (node (node (lf 14966841503) (lf 112159246434380) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8486484164185122619456) (lf 106115691372703) (lf 106115691372703)) (node (lf 105784551419033653416149022) (lf 828755799320117260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 7453250308979743342630) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 8781505954281794551846) (lf 548899)) (node (lf 1008894837821505680) (lf 123154631229526) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197744825) (lf 981896875664425036) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600452128) (lf 7453367388276404027404) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 86321394720901) (lf 3211615) (lf 8191327250706466537534) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143175) (lf 5534653800828964536328) (lf 15638143175) (lf 15638143175)) (node (lf 66527500755045) (lf 8191291198819703324692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 819740903416971292) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 918828890439909420) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 6272640657369000624136) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 6051252716781923729434) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 18143888187405) (lf 100064618856502) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886417590) (lf 864793389747929146) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 8781623044573571514400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3277119) (lf 999900283755282474) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 1117012562409111638) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214162190496) (lf 6124994653782087483412) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (node (lf 59926403964965) (lf 8486367050803601473564) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874094915720) (lf 6124985639985762959368) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040878283) (lf 8560009908611962896406) (lf 16040878283) (lf 16040878283))) (node (node (lf 1237015) (lf 85771235917852) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 1116987273641754668) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 7010555456314998652936) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638229) (lf 1035930175722176523) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911211163) (lf 981886980059775034) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 828747003226963980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 8560054952304818077732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 8781541988576371720240) (lf 13221666949)) (node (lf 11544076450) (lf 1117015862219309152) (lf 11544076450) (lf 11544076450)) (node (lf 8338874188302428700867) (lf 1117012562409193562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6493974571253223391252) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3375481) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 9150566931048665137180) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 7674521149379438624776) (lf 14698504387) (lf 14698504387)) (node (lf 1941709) (lf 6494019608349008805910) (lf 1941709) (lf 1941709))) (node (node (lf 5972877321) (lf 981879286095626284) (lf 5972877321) (lf 5972877321)) (node (lf 12550824099) (lf 8486367065097252634678) (lf 12550824099) (lf 12550824099)) (node (lf 15101206733) (lf 8191210127429340741640) (lf 15101206733) (lf 15101206733)) (node (lf 141303956185273) (lf 7674584212968361459744) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112407) (lf 1008911878976176192) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 918839883811356736) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241755165) (lf 7453223273088327909388) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 7674701308757696561188) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1138699) (lf 3178833) (lf 1071965575314260038) (lf 1138699)) (node (lf 1035927981531652230) (lf 126452293746699) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630687948871) (lf 909804098797781004) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8781388850795878055956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939107644646129676) (lf 7674566185375712411656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449747505) (lf 7305766419586253045782) (lf 7449747505) (lf 7449747505))) (node (node (lf 102814874558611) (lf 100064618528822) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505339063) (lf 9150566945342316298294) (lf 135802505339063) (lf 135802505339063)) (node (lf 14161584277) (lf 5534689831825006821388) (lf 14161584277) (lf 14161584277)) (node (lf 1941693) (lf 8781442900588476366880) (lf 1941693) (lf 1941693))) (node (node (lf 6509830173) (lf 1008918473160097803) (lf 6509830173) (lf 6509830173)) (node (lf 864796144299327662) (lf 8486511185782886891584) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123160269373646) (lf 7969759128750899150860) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408169) (lf 7969786164642314584102) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 8560226090190170095654) (lf 1204357)) (node (lf 1008911880453062800) (lf 126452897726550) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557171377) (lf 8486511192379956658252) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 8191246158425383026700) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552868493) (lf 3375457) (lf 8781623065464292442182) (lf 112711552868493)) (node (lf 11745468587) (lf 819740902544556060) (lf 11745468587) (lf 11745468587)) (node (lf 15638077637) (lf 6124949611188743929864) (lf 15638077637) (lf 15638077637)) (node (lf 8121032807) (lf 8781650059574266019860) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013723795) (lf 918820094950866972) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 7305658325498614562824) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7674566195271317061658) (lf 1859795) (lf 1859795))) (node (node (lf 10477894764999764770828) (lf 918836583665713163) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136352328261814) (lf 8265060181606887161914) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 6493929530858903093260) (lf 8120967257) (lf 8120967257)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 891813893100847152) (lf 1409392645)) (node (lf 15235113123) (lf 1117012563684425818) (lf 15235113123) (lf 15235113123)) (node (lf 5570601027) (lf 123153758814294) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 7010438369321756573716) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 3309935) (lf 385055) (lf 385055)) (node (lf 59926672416781) (lf 8265060165114212745244) (lf 59926672416781) (lf 59926672416781)) (node (lf 43435877294147) (lf 7969660047360073564168) (lf 43435877294147) (lf 43435877294147)) (node (lf 130857723248842) (lf 6493992586751244533782) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 47832446984211) (lf 1116978477548142603) (lf 47832446984211) (lf 47832446984211)) (node (lf 97318457409680) (lf 1116987274044571692) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 7969786148149640167432) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 999900282681540634) (lf 16712130743) (lf 16712130743))) (node (node (lf 846764701413228692) (lf 1116994971498381370) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855787295844155546) (lf 1008908577824047162) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 8191048000041778364428) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7453277329477995986980) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3342663) (lf 8560289146082511536176) (lf 73735)) (node (lf 11544076420) (lf 126452897726564) (lf 11544076420) (lf 11544076420)) (node (lf 1459221259480481796) (lf 1117012562812010586) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 61029808365639) (lf 7969714097152671875092) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 9150593952646429409308) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140427) (lf 8781325793804024987656) (lf 51132727140427) (lf 51132727140427)) (node (lf 8523735143) (lf 7010555464011580047382) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959241) (lf 94567060504620) (lf 5972959241) (lf 5972959241)) (node (lf 169328146415636) (lf 8043699250522946633782) (lf 169328146415636) (lf 169328146415636)) (node (lf 1008921229322190992) (lf 7674737322161552801800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186360) (lf 6494001599448057430048) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805829783) (lf 1035933476472012864) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705583) (lf 981890277923536960) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 6494001588452941152268) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 7969930278730879074340) (lf 3440925) (lf 3440925)))) (node (node (node (lf 614411) (lf 3342673) (lf 999913478834339920) (lf 614411)) (node (lf 7046750245) (lf 136348771008632) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821735768159698950) (lf 909811795379175450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 8191102047635353419796) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 8781370829800298774536) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479536) (lf 7674728322658879438870) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 120407194820755) (lf 981884783653765174) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 118761350267028) (lf 6124985642184786214924) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902529086) (lf 936849888300892192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1035940071326973963) (lf 6509830161) (lf 6509830161)) (node (lf 860289795624386718) (lf 1116998268758032448) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123160269275294) (lf 828759097855049740) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 972878685722574886) (lf 548869)) (node (lf 123705863954589) (lf 112159246762060) (lf 123705863954589) (lf 123705863954589)) (node (lf 1441187619047604256) (lf 981896874993303628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018337) (lf 891813890684928012) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3359067) (lf 1044957171689521246) (lf 1155085)) (node (lf 7046832165) (lf 9150359765465805717532) (lf 7046832165) (lf 7046832165)) (node (lf 14027382981) (lf 909820591472197674) (lf 14027382981) (lf 14027382981)) (node (lf 9076870068535266394278) (lf 936849887495585812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 123154362793995) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 8265006130714777223212) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 7010501413119470108680) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 7969930271034297679894) (lf 974931) (lf 974931))) (node (node (lf 8043618172539944263818) (lf 100062269456395) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7010591510958326464662) (lf 9150620988537844842550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 7231790286609372577804) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 7969903254934091546656) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335431) (lf 3359035) (lf 7969786166841337839658) (lf 1335431)) (node (lf 3422871587) (lf 9060728918) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695649) (lf 112158642569292) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 8560199054298754662412) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 8560289163674697580624) (lf 6346382602072256233604)) (node (lf 12550791339) (lf 837755299309240348) (lf 12550791339) (lf 12550791339)) (node (lf 15638143185) (lf 7674476113383164837896) (lf 15638143185) (lf 15638143185)) (node (lf 16712016103) (lf 6051252714582900473878) (lf 16712016103) (lf 16712016103))) (node (node (lf 1220629) (lf 85771235803164) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 9150566939844758159404) (lf 4362477615) (lf 4362477615)) (node (lf 7449731143) (lf 8560036922513145774088) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 828755800259641370) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875768844) (lf 981886979388424203) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11585104751532957909018) (lf 981886979388653626) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711950553) (lf 8191029985643268849676) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7969741127546529169444) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1044936280431722544) (lf 10000343173)) (node (lf 368677) (lf 123154362826848) (lf 368677) (lf 368677)) (node (lf 14161584323) (lf 126452293746774) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 8559964871516177481748) (lf 1859747) (lf 1859747))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 11068532859376786292748) (lf 85768618557468) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410416455883) (lf 5903633718300100444168) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613))) (node (node (lf 100066162565254) (lf 819749699509993516) (lf 100066162565254) (lf 100066162565254)) (node (lf 450611) (lf 8486340043499488362550) (lf 450611) (lf 450611)) (node (lf 6510223439) (lf 891813890416492552) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161192) (lf 6125057710773940551712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214846491) (lf 918839882200645643) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 1116994970223149114) (lf 12685107357) (lf 12685107357)) (node (lf 122060489179290) (lf 6272613637970259607564) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3342667) (lf 891820490707484740) (lf 1237127)) (node (lf 6912663591) (lf 9060728932) (lf 6912663591) (lf 6912663591)) (node (lf 1679557) (lf 1035951068054077536) (lf 1679557) (lf 1679557)) (node (lf 131407277777123) (lf 6493992585651732906004) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 1116978477951549468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 7305604282303086018568) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 8781442895090918227990) (lf 16040911023) (lf 16040911023))) (node (node (lf 85231410240267290920763402) (lf 1116987273641295883) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578646) (lf 981884780365398070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 8560226073697495678984) (lf 1794259) (lf 1794259)) (node (lf 1007707) (lf 8560036935707285307424) (lf 1007707) (lf 1007707))) (node (node (lf 14966579355) (lf 1116998270033264704) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 105561572687936) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451407) (lf 8560036924712169029644) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211553) (lf 8560262117887677497380) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3506477) (lf 7305766428382346068006) (lf 548875)) (node (lf 123708011454621) (lf 119856096297046) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1117004865827684428) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332287299617) (lf 7305766414088694906892) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 8191246185913173721150) (lf 81000833945388945089052676)) (node (lf 1333122666856742920) (lf 7527091322972686172188) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14564335815) (lf 127555697860712) (lf 14564335815) (lf 14564335815)) (node (lf 9076870067985174806694) (lf 7674755343157132083220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 774704900767711243) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 864785694911365164) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027697804) (lf 7969732104954111623176) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 1035927979182309430) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 864793388808405050) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 7969660049559096819724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 8560226086891635212320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3506491) (lf 909828291207708714) (lf 1335443)) (node (lf 11476967587) (lf 1008926172627337306) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 1008926169741606998) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1013431976446263456) (lf 5682272796012252938260) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7527046286980775231620) (lf 3539301) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874766020804) (lf 5682263782215928414216) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040960171) (lf 7674566193072293806102) (lf 16040960171) (lf 16040960171))) (node (node (lf 10537312403) (lf 85768618082311) (lf 10537312403) (lf 10537312403)) (node (lf 4362477585) (lf 9150593961442522431532) (lf 4362477585) (lf 4362477585)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 8191120065332397817882) (lf 8523800679) (lf 8523800679))) (node (node (lf 86322065875085) (lf 102261292744715) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648923) (lf 1116994970223034426) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 828755800930730020) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8191210149419573297200) (lf 11074117765)) (node (lf 3020201989) (lf 1117015860944044039) (lf 3020201989) (lf 3020201989)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 13134550210374361710628) (lf 7969687075554907602964) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433739) (lf 3424627) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 8265123215508996046876) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 6493929528659879837704) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972877333) (lf 918828887084204043) (lf 5972877333) (lf 5972877333)) (node (lf 12550856883) (lf 8043645207327418089526) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1044936277747367944) (lf 14027448525) (lf 14027448525)) (node (lf 141303956299961) (lf 7231862355198526914592) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 981890281211904064) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1116994970625966138) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 6272631652368769122316) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 999900283352629284) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73733) (lf 3490125) (lf 972886383511928902) (lf 73733)) (node (lf 819750800901554310) (lf 1117019159478976523) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 136347898544228) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7969732111551181389844) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957257) (lf 3473789) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 6125039683181291503624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976881) (lf 972878684648833046) (lf 7449976881) (lf 7449976881))) (node (node (lf 87421711769747) (lf 837769595577647158) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957911) (lf 100064014549046) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 8781623031379431981064) (lf 14698569875) (lf 14698569875)) (node (lf 208915397443676) (lf 7969786161343779700768) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1318945) (lf 112155958018059) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 9150566950839874437184) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424664121374) (lf 7010528436916257636364) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227943) (lf 828759099599880230) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7969885243834116915238) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 9060515926) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738332016672) (lf 8191237151226128269324) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 95117487743109) (lf 3277151) (lf 8560262132181328658494) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 819740900799725596) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564253833) (lf 5682227753418909384712) (lf 14564253833) (lf 14564253833)) (node (lf 7047274597) (lf 8560226080294565445652) (lf 7047274597) (lf 7047274597))) (node (node (lf 12013707411) (lf 837755296490422283) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 981879282807259180) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 6494001586253917896712) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 6125039693076896153626) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521685) (lf 100064014286859) (lf 51129505521685) (lf 51129505521685)) (node (lf 136352328261814) (lf 8486367067296275890234) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769431) (lf 6051207673089068548108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 8560289137286418513952) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3309887) (lf 1044936280029069354) (lf 1089541)) (node (lf 12013854883) (lf 1035947767908483083) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 123152013983830) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6272568606372032331796) (lf 1859683) (lf 1859683))) (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874766020744) (lf 6493920521460625080328) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040878251) (lf 8781370837496880168982) (lf 16040878251) (lf 16040878251))) (node (node (lf 5838659603) (lf 1035913683047514123) (lf 5838659603) (lf 5838659603)) (node (lf 106114751766673) (lf 94566456524844) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 7305703361494888349704) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 891813891624452122) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638221) (lf 1035930178205564986) (lf 103914654638221) (lf 103914654638221)) (node (lf 102816351084699) (lf 8486484160886587736122) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 7010456379322219577356) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 828759099465662500) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 7969930285327948841008) (lf 13221798021)) (node (lf 94569074278532) (lf 123154363039840) (lf 94569074278532) (lf 94569074278532)) (node (lf 1613893) (lf 119855223963738) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3408249) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 981870489130188828) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 7969669054559328321544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941677) (lf 7969759134248457289750) (lf 1941677) (lf 1941677))) (node (node (lf 2214764553) (lf 1008900883591462956) (lf 2214764553) (lf 2214764553)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 14027432081) (lf 7453367386077380771848) (lf 14027432081) (lf 14027432081)) (node (lf 141303956054201) (lf 7969732118148251156512) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375596055) (lf 105562176782400) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956079) (lf 8486421113790339317824) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7969885242734605287460) (lf 3326235) (lf 3326235)))) (node (node (node (lf 106507) (lf 3211601) (lf 999910180299456586) (lf 106507)) (node (lf 8486322024707295297670) (lf 126453166358630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664488512300269574) (lf 101165137092630) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143526599) (lf 6494001592850987663380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 819749698637578284) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 7969714090555602108424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726417) (lf 7969849206241004863510) (lf 7315726417) (lf 7315726417))) (node (node (lf 120407060603027) (lf 100064886964278) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 981884782781349942) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564237461) (lf 5682263784414951669772) (lf 14564237461) (lf 14564237461)) (node (lf 17181802684) (lf 855785095008075808) (lf 17181802684) (lf 17181802684))) (node (node (lf 35736342732817) (lf 1008918476045942860) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144299327646) (lf 9150593972437638709312) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708908190) (lf 8191120057635816423436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 8191147093527231856678) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8191327237512327004198) (lf 1335429)) (node (lf 1335331) (lf 126450683002891) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 9150593979034708475980) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 8560181039900245147660) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293049477) (lf 3408225) (lf 8781650087062056714310) (lf 95118293049477)) (node (lf 102815948431523) (lf 7084387479601361141788) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027366537) (lf 6272523563778688778248) (lf 14027366537) (lf 14027366537)) (node (lf 8121032805) (lf 6125012669280108625942) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161207443) (lf 918820090991050763) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 1116987273641639980) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 7453232278088559411208) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 6493992588950267789338) (lf 1859763) (lf 1859763))) (node (node (lf 85837127537679366701088780) (lf 918836587893719098) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16644571321) (lf 918836585276473402) (lf 16644571321) (lf 16644571321)) (node (lf 1549304248956297302) (lf 7010438364923710062604) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3482023) (lf 7010510435711887654948) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 909828291610361904) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 119855828156506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 126450683117654) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 7453160227091591118868) (lf 1892579) (lf 1892579))) (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (node (lf 59926403915789) (lf 918820092602056732) (lf 59926403915789) (lf 59926403915789)) (node (lf 99739700883462732043010058) (lf 8191020976244990836744) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248810) (lf 828752501456273430) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 84023517546408279781031942) (lf 1116978478823964700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864788446912544912) (lf 837769592020877366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 7674701303260138422298) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701413228684) (lf 102263642112058) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 846779546229620890) (lf 8486511182484352008250) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 8559982881516640485388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7674638258362913259556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3162443) (lf 891817192172601406) (lf 188423)) (node (lf 1368103) (lf 126450683117579) (lf 1368103) (lf 1368103)) (node (lf 1459221259950268420) (lf 1035951066443448416) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 56631493189671) (lf 8191075026037589147668) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7600842271574581133446) (lf 3506553) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 1008892086894460956) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162635) (lf 5903651732698609958920) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735119) (lf 7305703369191469744150) (lf 8523735119) (lf 8523735119))) (node (node (lf 1261025489326342152) (lf 94564711235595) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 20669825044) (lf 8265060179407863906358) (lf 20669825044) (lf 20669825044)) (node (lf 1728595) (lf 8191246156226359771144) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 828753601639006240) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819112095) (lf 1035933474257109003) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705567) (lf 1008911876090413120) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001951) (lf 828753600296828940) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473693) (lf 8191291207615796346916) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155211) (lf 3359063) (lf 1044949475108126800) (lf 1155211)) (node (lf 3288653833) (lf 7084324429206577840156) (lf 3288653833) (lf 3288653833)) (node (lf 13893165251) (lf 792723702625468452) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941351) (lf 6494019607249497178132) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 3506559) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 837764097147093036) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 6125057697579801018376) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657385142991847472) (lf 8191246163922941165590) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 120409073901723) (lf 1008906381149601846) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 1008906380545622070) (lf 105015642742935) (lf 105015642742935)) (node (lf 14094467220) (lf 6272559594774731063308) (lf 14094467220) (lf 14094467220)) (node (lf 14093884496544902398014) (lf 972878685319921696) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6510092321) (lf 1035940073810214988) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 105561572802624) (lf 1581121) (lf 1581121)) (node (lf 122610177917086) (lf 7453277316283856453644) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 999900283486847014) (lf 548871)) (node (lf 123708011454623) (lf 112158642372619) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222913568) (lf 1008918473160179788) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 999900281742016524) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217707533) (lf 3391835) (lf 1071978769453793374) (lf 42334217707533)) (node (lf 7046733833) (lf 774704906270769180) (lf 7046733833) (lf 7046733833)) (node (lf 14564253893) (lf 101166881923120) (lf 14564253893) (lf 14564253893)) (node (lf 8781695141208057757862) (lf 972878684514615316) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 126452897726475) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 864785693166534700) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 7305649318299359805448) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 8191291199919214952470) (lf 974899) (lf 974899))) (node (node (lf 8043618171440365453450) (lf 100064887078966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1035927978309894198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 7305577262904345001996) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303889002688) (lf 8191264183819008819232) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1204363) (lf 3391803) (lf 8560081977201117233194) (lf 1204363)) (node (lf 6644097059) (lf 8456421387) (lf 6644097059) (lf 6644097059)) (node (lf 141300197630113) (lf 9150621000632472748108) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441441) (lf 8781559983183671934988) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 8560289168072744091736) (lf 7526974222789667537028)) (node (lf 12550758563) (lf 9150422815860589019164) (lf 12550758563) (lf 12550758563)) (node (lf 14564335753) (lf 7969624018563054534664) (lf 14564335753) (lf 14564335753)) (node (lf 16644907238) (lf 6125039690877872898070) (lf 16644907238) (lf 16644907238))) (node (node (lf 172051) (lf 981870486713761803) (lf 172051) (lf 172051)) (node (lf 4362477613) (lf 981879285223211052) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7010528444612839030810) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 981886982677020730) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957843482) (lf 1008908577555529786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 8559964867118130970636) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 8191102056431446442020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3391811) (lf 1071957878195994672) (lf 11074084997)) (node (lf 6778363941) (lf 123152013983755) (lf 6778363941) (lf 6778363941)) (node (lf 15235326147) (lf 136347898544214) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 6051225691885624573972) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 11068532857727317475340) (lf 1035913683047989276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893214411) (lf 6051207670890045292552) (lf 13893214411) (lf 13893214411)) (node (lf 893029) (lf 6494001593950499291158) (lf 893029) (lf 893029))) (node (node (lf 819742003734659206) (lf 837764092583575563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 483379) (lf 9150422830154240180278) (lf 483379) (lf 483379)) (node (lf 6510223437) (lf 936849886690279432) (lf 6510223437) (lf 6510223437)) (node (lf 206716307161176) (lf 6272631663363885400096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 105562176667712) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 102263037919290) (lf 12953559213) (lf 12953559213)) (node (lf 120410617757850) (lf 828750301761896460) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3375437) (lf 972885284000301124) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 8456536075) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 1117015861346893920) (lf 13758931077) (lf 13758931077)) (node (lf 128108608643271) (lf 828752501322055700) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 7527091331768779194412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 7674539163777948139528) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407076245678) (lf 855785094336987158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85232590831888008332066826) (lf 1116987274916986924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512780695877238806) (lf 100062269718582) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 8781587002582412951560) (lf 1728707) (lf 1728707)) (node (lf 1007675) (lf 828755800662294560) (lf 1007675) (lf 1007675))) (node (node (lf 12819095703) (lf 105562176995392) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 8265123235300205346880) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364418639) (lf 8781397853597086302220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 8560289139485441769508) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3522861) (lf 7969849215037097885734) (lf 286739)) (node (lf 123708011454609) (lf 123154362794070) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389105) (lf 112158642454604) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 7453340366678639755276) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 8560181067388035842110) (lf 81000834017446539126980612)) (node (lf 1333122667527831560) (lf 819740899860201500) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15638077639) (lf 1044953869060997208) (lf 15638077639) (lf 15638077639)) (node (lf 1908841) (lf 7969903248337021779988) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 918828888695078956) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 8191093033839028895752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 8560289131788860375062) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 1116992772206690358) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 8043645209526441345082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8191020978444014092300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 8191327234213792120864) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3522875) (lf 936849888971980842) (lf 1597587)) (node (lf 12013838499) (lf 119853479051275) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 119853479051350) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564909216) (lf 5903633724897170210836) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 139275) (lf 3359079) (lf 139275) (lf 139275)) (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882010476680) (lf 5903624711100845686792) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906660523) (lf 7969714098252183502870) (lf 15906660523) (lf 15906660523))) (node (node (lf 10537312389) (lf 85770967482396) (lf 10537312389) (lf 10537312389)) (node (lf 532529) (lf 1008900882987483180) (lf 532529) (lf 532529)) (node (lf 14966989007) (lf 7969759126551875895304) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 828759098794573850) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386186389) (lf 102263910334522) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399583387) (lf 102263037804602) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 6272586616372495335436) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 7453250307880231714852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 7969885249331675054128) (lf 13221601413)) (node (lf 6778363941) (lf 1117015861950873696) (lf 6778363941) (lf 6778363941)) (node (lf 14161633475) (lf 1008926171754922074) (lf 14161633475) (lf 14161633475)) (node (lf 13134568224772871192612) (lf 6051252713483388846100) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1695883) (lf 3539315) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 981870487385358364) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198019) (lf 828744803935240200) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 7969741119849947774998) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214780937) (lf 94567328825388) (lf 2214780937) (lf 2214780937)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 1071957875511640072) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 7305649331493499338784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228112411) (lf 1008911878707740736) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 918839882871832640) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 6493992581253686394892) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 1044936279626416164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 139273) (lf 3539277) (lf 999907981276201030) (lf 139273)) (node (lf 1035923583015338118) (lf 1117019160754192486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834057990211) (lf 1117019159881777254) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 8191093040436098662420) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3506557) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 819749696892747820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 6493974564656153624584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944145) (lf 999900282413105174) (lf 7449944145) (lf 7449944145))) (node (node (lf 102815008792731) (lf 864791193073483830) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015777091751) (lf 8265123229802647207990) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352197) (lf 8560289124092278980616) (lf 14564352197) (lf 14564352197)) (node (lf 2105581) (lf 8191147090228696973344) (lf 2105581) (lf 2105581))) (node (node (lf 6509830175) (lf 981896874993221643) (lf 6509830175) (lf 6509830175)) (node (lf 105015911309471) (lf 981890280339488832) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 7305676342096147333132) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7305703377987562766374) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 8191246172719034187814) (lf 1106053)) (node (lf 8265006124671624773776) (lf 6711590923) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744817) (lf 981896877409255500) (lf 141300197744817) (lf 141300197744817)) (node (lf 12986944727638820388896) (lf 7453376395475658784780) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 95118293082253) (lf 3318163) (lf 8781695118660283990078) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 8486322014807327686684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15637995657) (lf 5903588682303826657288) (lf 15637995657) (lf 15637995657)) (node (lf 8121032807) (lf 8191327227616722354196) (lf 8121032807) (lf 8121032807))) (node (node (lf 14161191059) (lf 837755301926486044) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1008900880974135340) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 828753600028393480) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 6272613645666841002010) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521677) (lf 864793387331960843) (lf 51129505521677) (lf 51129505521677)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288983) (lf 6124994649384040972300) (lf 6510288983) (lf 6510288983)) (node (lf 3326211) (lf 8781650066171335786528) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3350935) (lf 855785096081817648) (lf 872488965)) (node (lf 15235080355) (lf 1117012563415990362) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1035951066443415638) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6493929535256949604372) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 3260783) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 864776898818342940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874766004360) (lf 828743704423596040) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040681643) (lf 6125057705276382412822) (lf 16040681643) (lf 16040681643))) (node (node (lf 5838725143) (lf 1035913685531148316) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544912) (lf 9150620983040286703660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 7453277314084833198088) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 936849887898239002) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 1116994971229945914) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 9150566947541339553850) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825607806998102042) (lf 7305604284502109274124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 7010555471708161441828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 8560226095687728234544) (lf 7231862348606289805445)) (node (lf 11074289796) (lf 123153758814219) (lf 11074289796) (lf 11074289796)) (node (lf 1459208065340948484) (lf 9150621008329054142554) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 61029942616103) (lf 7010483405318030360596) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 1008892085149630492) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8191029983444245594120) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 8191120063133374562326) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959253) (lf 1008900880973791243) (lf 5972959253) (lf 5972959253)) (node (lf 20669939748) (lf 864791192469504054) (lf 20669939748) (lf 20669939748)) (node (lf 123709085556881) (lf 7674728314962298044424) (lf 123709085556881) (lf 123709085556881)) (node (lf 136904835801273) (lf 8191093047033168429088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375858207) (lf 105559827677195) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 9150503900445091135552) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034775) (lf 8560027917512914272268) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 8560181053094384680996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 221195) (lf 3244369) (lf 1071967774337515594) (lf 221195)) (node (lf 3288653861) (lf 136348502573176) (lf 3288653861) (lf 3288653861)) (node (lf 12027736546106338197510) (lf 765696607303057434) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 828753600833699860) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 8191075019440519381000) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 8191210135125922136086) (lf 7047094321) (lf 7047094321))) (node (node (lf 120409073885339) (lf 981884783385329718) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 1008906378800791606) (lf 135802102669479) (lf 135802102669479)) (node (lf 14497235140) (lf 5903624713299868942348) (lf 14497235140) (lf 14497235140)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528777233) (lf 112159246549068) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144299262110) (lf 1008911878103760960) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373598) (lf 8560054939110678544396) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457321) (lf 8560081975002093977638) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 8781623047872106397734) (lf 1597573)) (node (lf 2617548835) (lf 126453166162006) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 1008918475173527628) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490641) (lf 8781541968785162420236) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3440993) (lf 7969930299621600002122) (lf 112710479093893)) (node (lf 11611234467) (lf 837755298369716252) (lf 11611234467) (lf 11611234467)) (node (lf 15638143173) (lf 6493884492663606050824) (lf 15638143173) (lf 15638143173)) (node (lf 860261) (lf 6272586621870053474326) (lf 860261) (lf 860261))) (node (node (lf 12013756563) (lf 918820095219302428) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 8265123224305089069100) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 7674593206973476683784) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 828752501724708890) (lf 1728691) (lf 1728691))) (node (node (lf 10478164982626875818004) (lf 102263641784378) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1531963) (lf 8486421110491804434490) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 7231799293808627335180) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 936849889374634032) (lf 4630618117)) (node (lf 1351717) (lf 119855223881739) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 136347495727190) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 3375473) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 9150503880653881835548) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175202411205714526218) (lf 8559955857719852957704) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723052202) (lf 7674584207470803320854) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 819742003734659206) (lf 85770967695388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105564995960976) (lf 8043618185729653817398) (lf 105564995960976) (lf 105564995960976)) (node (lf 8781650092566125297862) (lf 8560081958509419560968) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136356019617974) (lf 7674755346455666966554) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 846763051944411276) (lf 102263037575179) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 9150593969139103825978) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 8781343810401557757964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3195211) (lf 972881985465417790) (lf 319495)) (node (lf 3691307043) (lf 126453166162020) (lf 3691307043) (lf 3691307043)) (node (lf 13758931139) (lf 1117015860944076896) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 8560009907512451268628) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1116978477548732444) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 6051225685288554807304) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 7674638250666331865110) (lf 8523735087) (lf 8523735087))) (node (node (lf 1261056276323024916) (lf 94567328940076) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1499191) (lf 918834386253217846) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 7674755336560062316552) (lf 6107619411) (lf 6107619411)) (node (lf 1121531562716496056) (lf 7674593220167616217120) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966595743) (lf 1035933476740448320) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 105559827857472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701903) (lf 7305658327697637818380) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 8560226089090658467876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1269899) (lf 3424599) (lf 999917876880851032) (lf 1269899)) (node (lf 7046832167) (lf 8043555121041219354652) (lf 7046832167) (lf 7046832167)) (node (lf 15503777987) (lf 101166076616740) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 828759098391920660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 3539327) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 7527136367765052981292) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 6272631650169745866760) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657384043480219696) (lf 8781541974282720559126) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 120409073868947) (lf 1008906378532012043) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322663) (lf 1035927976699265078) (lf 135802505322663) (lf 135802505322663)) (node (lf 14497120404) (lf 6493920523659648335884) (lf 14497120404) (lf 14497120404)) (node (lf 14093884496544365527102) (lf 999900283084193824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53330676293649) (lf 1117004865827602439) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356162593) (lf 9150620994035402981440) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 7969786150348663422988) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p41219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec05f5237818a48d606b833a8f631ec405f485190a223844248456906720cc05f523380a204c2419c7b7117220ca918c0d7067d48be15583368f27005405f87930f15200e44b8802a45b0444915414380ca050a915c06503d2050290ec1cf00ee4872911c0650222488a426c8d1109948a612b9227845a0baa912c0652447076c0a0485b906e216a910c40f067d1176468884d08b9487e0d8910ea43b0f7c0b28835112e1f4a8d6d1ad017d486e026921985a6485e1168250a42b1ecc05f4863874202fc4318164a42747c4203519b8456466a149c3a1052548462e4855f0bae16c2907c5d718c1460e0339182a41b078c905c30b07ed47f606b91fca41301e41495207864e101a902c103084247ca901c3d10801480617382ed01f247ca8ffc8f7104f23a44134801917220028fec0c5067d47ee031804522ed444e0318045222547e63ab839ca3ef040c19f51f590f620dc3d747ad9006225c3d651f386120cfa8dac07d01f20b648da51f191ae20f28f7c0550af947b6184826ca3d71d148f4c76d11aa23a447351e7902e1fde46387f6a3cb031406891a0a3c701940888142a3070c248c151e1913e18428efc7250e89477647b888791d2221a8edc32f0801235e46c88d68f731ee405f51d99102228c47e5153868e0d62412d15310491df639785db0ef9475e1a38356a3ab1a4c86751d386960f641d2518981ee4622479c8f511e645928e8c53101b946ae07a91aaa39f08ac12851cd809215f28c5c06503ce462a8e5c41101fa08428e1c3472385472614a87fd817e1e4c3fe47fb91c21fea8e3c2230cbe099a3f6c8d10fd947160f38371028b01940a247c180ba02fc3e0813ca3870d5c8a083a4a38323d441251bf820a189410c51bd86ae46ee8b187448f4f238c3d351b98f461df28dbd0b9114946d602680a4a367238c3fe51b1841a10ca8d7c1c5031e02fc04691ad8f6223843d251ab80fa010c05251a9808601140df479990b602fc3cc87ba8f6b1ed405f51a7817e11dc3da885591a221523f8c7f1112e21628d2c1b10421468e21e858b08f546860228070a33f020c8cec52b01b91f063e088d10f69462603e81b123111ef647087bca3370c54033836f04d9466645c87d0a32f092c61a5195894612ac2bb47cf91c61f3a8c9c5350bf91e4647088508f13145c03081d1017e1ec43da87890f2221cc42a854b0bae11d2431c7cf0f27238c3d9478d82ce1f3c3e8878d0f261ecc43180bf000e12f28c8c41507ed061603f8184a31f0fec1858432a31b03d403847ef822204fa3e1c7c311721fba3cac7950fe1462e1b8813e84b71fc405f87950f71094e129801d04b5062603f81190311462602580a4a30f031406383faa30b019c18a9183845609b28c0c067062a08ac137517f91f6231637d879d8f3a23128bed0bb0e8545ee00f803104a145e63bd87a391e61e8c472c8e50ed945de07e8070a2eb150428450bd80fe06221fac72521790fce1fa80d707e5208e06c83f68f431e844115141a28220928b9c235046e1c82895c3c9225545c61328ecea2df168c8b6c6a50eb145ae2e881f30c2145a604c8510a2cf058c0cf51658e4a451289bd1371049458e46a881391d2204a8b0c56522bf11942bb479b91ae1e6c41e8400a2bb0c6c200515b8aca15e28acc1eb22920fda8a3c76d0c26451c47351578e761e0c1c8875ca2ab43dc01951538f4620e28a8c7310ef9453e41c914d83fa100a8a5c839103b23d440e514981b617ea8a3c8e9113945163b1877c902b2054201879b1079450e479914191ea204289fc35921f31db487c8814919b04e41b24885919a1c4a3e5c88511ea1f5a3cfc79f0f9544f60288254a2772234451882ca27323d4442513791ea234a89ac20d0c6544ce3cd882106c921f647a887ca2631f6c897c8d9102944b604c820b037944ae1048099037944a639b8597224f04e42c7512586220aa2891c5a10f021d62890c6d3099a142288fc7630ef21be447988f5117d44763a1911b8c1e227e46b88d9113d446639883d306c5445e117822d07794456031911381fe01c2888c1150261437e22490dea21f0444098510d8f021d82885c131005a095a884c3c30779441e1e38774a20b032406c8212a207215c880c8b90f8519c633386710e4143fe06780d5006543f6363865121f71db445490f991b223aa87bc22f04621c8287ac0690eb21ce424150f38a7a0372878ce971c86161c74550ef83be17d2876c7390ebd43ae2ec8612a1d303f4448c06300e1086e4708890842b086c0628214a1cf16943b0433d82060cf2872c10321c7108419f50e1861a1b9a86fc0830a661352314c6290ee9187e30f87748bef1e143ba44f78106110c27b45f38bee03642f944f789ee14ac26a50dd8eda100447388e91075436e395859b0e8d43661e58774a1af0f243ba50d58b5e434e3b6888511ea2392868c2330551433e3a2864b219b2354453c8e9114d432e3b285cb0da2432616090c78eda202c46388eca18b1b5c3ba50c38e3e1c5c0f081e30711155e04f87710ede155c105851100a60702860c5c90b6142fe2a8855901b942f63a2877b2177234c85cc8f511e542de39485990e8d42d60908182a1671cac3a350b18ace15a401950af8d960cac37f50ad84660c3c13a50ab8b921d942eb855f0b5d13b636485cf09d942a619586cb0581) (q (ReplayFast.packedGroup 6 0x169c2fa467b8a5e17ea33ac6750cf61c82918c5a70bf93c0e2b285c69d1f462416f93089c7b38f40a581591e0538f671e81531d1d218e9188210889b1134225872085bb46240d882df05b91ff603c82fd10c518a603c82fd07421ff216ec2dd0c524c2410a530b8616103c9805309884e107c3ba529185be4a42983c885111216ba982d0e903b6006c0a053038616040c20a8336a603041c19f52ff8a321ec297ec06503ce037297dc62104314be689e92f7805a04c297ac41b0ee94bce36986c0a297452c20052f18da6435a977d18b25db006c44852db87ee0fe41e292daa5d7172442352e9861a0cea933c06524cd4b9e06b8210a5cb1054971c30b23ed4b8616f8774a5bf0e840e78164a5bb0fe496dc34d07794b6620792d786160cfa96ac3e701b94b4e18581eb24b94b460f590f2a59f1b9c966c63d0d814b2e306854aa59310dc23a52c78daa0bb2962c53d254d4b0e29c8482a1e70c6487952c18c7a1a2295fc34707454af6274808ca577385c32c8e24a5730d5c409883b08014ade3368482a56b171c2fe52b3818e03141fb42e185c60b843ba52b1a3822392209c4130ee94a36369928ca55f212c26b8458a55b212c22d52ab8b1604f2954c18b02614a9e18c86e6a54b07ac2fa52a38882120a950c5d323a54a7e1cf83f0a53b194c241529b808e224221dc43b0c914a6632c9297886e11da94ac62904314a4e2968482a5231414054528f8daa0b9a174c1dd04210b96174877305c94a3612882310d814a2e3638868a4ff0c641fb525f8da61dd292ad0fb0c9d493e0f38144a48303ec28180a8a47f1b54175523981161eb414a51d38eda111e4218402888b111c2228720a38f013417185070151470e0e887b0a3730c641fc51af86c6207440851a3808a22428d0c8cf1142183a8a8c11123ca0502885c86d119d43060888140871b012c0d8927e870b0e1438c838c8fe31fc423b478d80f61e323c4c0770f112a7603a8a9c91eb1d8c8dc48f181c646ba477c51d24a90a4e03c829291db03b42a548eb80f6493a474c3012481239e03091c691c7147c8d143f58ec60fd2470c05122152366034925e91a3145c91c48cb80ea48fa463c767238522f63b391d291771d8c8a845b78eca16da2d9c7650b6516be3b285ae82cb01dc0b2408f80ea023a14ac0790529059e03b816682d701dc0b5447780c211da045c075011512fe03d84be88eb018423a447b80c211ea23cc06108f105a603b816884cf017c133413d80ba04f225ec07b0979130603d84c0811b01d4046409180ea0242276c54709d90a5e03c8296898701ec26147798ec61de21d1c767074516d63b285b48b631d942d848b98eca43021d5c76707550ea63b383a8874f1d9c1d343a58ece0e923bdc7630ef51dfe3b1877e916701948d0488591b22212454c8d9116521fe46c887e9043236441047f591b21fd2451c8d9115121a647488ca887f23a421f485d91d221a2403c8e9100d1f6647487d88f1f23443c747b191c21ec2422c8e110b9210e4228842905f2114417481b908a206a407c845101d1fe642287f88fc321143f048a191462282446c8a311192206451888090db228c43647df91461f7a294c8c70a5122d646388b490d7231c43548ab918e22aa3cbc8f50f2d22be47a88ae906f20dc45e4899906e226243dc83710f5213e41b884e912f225c45d4895917222523f3c8b90fcd1e2e471878a9097238c425476d91e21db2467c8ef0ed9232e473876c90e323b43b6484791d61db2389c8cf0e251e5e46587128a5321c4294443f908e10fa00ac79700291e3e3c780148f171e2c00a52898742073c17e83dea3db019c8f652118eca48423bec7630ef9472e0ee91caa2df1ce48b7512581024492888c0512221135604184d4815b01f405640a980fa02a2136c06704d909d6033827484e3019c138426f80ce09ba139c06704e50aa604082a8a1a30204868414780ca051a053c07d014d029603e80a4815701f4055414180ca050285ac07f2169060e03f8182830301fc0c0418780fe061a856c06721591fbe03287eea50f190c019480b918e202a93fc0f700fa029c052821124fe4a1636b83c705cd4a0e109927d04214a060ed8144a4ff03dc03e80a7014a084c10886d705c217da09fc06503b604fa8bbc06503b645da93ec785078e4312419c6d70a111f4603b87d08bc3178c2f0883307c149ee0ef861d042549e630e8214890701a424147d182d61f4414b52778c3a20d60ef85fa900344142fd47d190021f42218c897106910a62188771085149d62ed8b1490cb20dc43247cd91c21f32939c25b04cd49c603a80e5056e00f4045526f85da49b607c833ea4d701fc0f2925ca4d3044c019526783b60372932c0c5019217f23fec7fd052d498e02391148f6f14e434640bf8f6e02fa8c6c04300c64632930c04721d1497e083852d01b94976083925b8a5e0372038c025003a01c254ed1ad011d2a2654483d3153945de09f801b22ed4966186833ea4af01e43e0525580b601ec3cc923aa4a723244228843080d49463e788528f6702fc42f87b2a49f10f4261524d820e492a42fc8e310bd492e040830701b9492607c924780ce0c2406e5241839e01dc92052458192036c19d52438a5e17f2920c10f06c21f0291fc037011d48f6064833ea477145402d843d08ed48e602d84768f77) (ReplayFast.packedGroup 6 0x1b1c472498b92c228d40ce8a6d14e601dc03d8593136627741e487831e52292c2e485d9272a2224446888710fe23f444e861103da28742af877d22520f344c5839108593ca60ce85a114d926ce0ce8a6d1366168452549b394e6164c03b807b0b9217649ca8887113a07f43084961833a29b49e389610eea1e04525878313ba3ca49e289b302ee1d5403b85650b86171c29a85fb03fa077c78c4f2994ba1b1c0ce8a6d278e25843ba878313ba1e045258a730ec601dc03c93b91e5226cc1e8876d105e0e9a794c19d14da4f1c4b087750f02292c9dc8a5d0d8e1e0c4ee8a730ec601d403c88711e52202c9b953c594e601dc03c83d1074e20bc47f877d14394ee62e7916113f53ca60bb819d14da4f1c4b087750f02292c9e2807700ea01e479493b3854236ba4b0ca5d0daa25829a4c5650aed25864b086c514e64f14092819d14da1d8c9d9880f0eda4d2452585a10aca15dc22a93b8a767258436293b2a78f01dc03c83cb078a25844d98347075220ac40586cb26e94f160ce8a6d2787168c8ad53bf8b42456a794c1ad00ee01ec03c93bf099a1b4c2e385c51e521c6c35d8313278314f437353bf94e61d8c03d807513f61b249dec547221613c29ddc0fb0ab54ee6367807500f2093c1638809225e228c1ad870f0c9d4ede1e593b58daa1dd29d9c07500f24d1a9d8c8710f3a1bfa9d7c0fb01514eb61a2881b06ad4eae0f6862ea72f1724308419d833a23549cb53a78e1e19220cec88710ba067403d93a714964e842be845509da11944fd53a7833a221c9d093a58b3e15e29d0ca7300ee01ec2ae8565274228d22dbc5e30b6d4e8e2b2857ca73b0f441d3538f80ea01e49b853538f0a18aa9a6c6a30e8906769d18a350aca06745398725271e24d42e989fb269a1d1c2c9915ea69b067449a85d313f64e8c51a85650ed6049403b807500f2235446987d9100e209c85c819b0da64e743ba934d12c20b14266819d126a174452593a3146a29cc39285c10b8e17542f88113228a06041ff9352a73b067403a812500ee1f640cd85d114961e140f889dca71f4e8c51a8565024a29cc392935913660f140bb85c30baa287485b88d511a6204c85c939d271e45129d1c12514e601dc03d939711aa204c44383590e224e862db85e314394e5e85b8a1c833b4d8c0ce5359a73e20a48979152833b067451a812514e61d8c03b807b11ca211c89c912f0b6a1c441ac4907854244221d7c5d50b8506760ce8a730e4a1d8c42388d714ba1a743a2419d8aca06745258125075e170436493a2875f1b14539872500ee01e42ea890711ee45141d789b307a227743c28775272e4d643eb43af94e61754392890711ee45141e687790db21b1403b8075274224d40d187db0fae44bc8e0939d274a16f41d783b7274e0a844b053a9813614329d3c6cf14b90ebe36283af0d7d4e962e383b9269a258436893a3899a27ea9d0c3cd14e60f140bb83b9069a1dd44c5878507a62772483c5ef0be201dc03a87d91026209c0d18935273e26cc0bb8906a73f01dc03c934aa72708342164907920e01cc1e2939d07720ef418880dd26ee44b40de89fb012e1b444b0538f879a0ee2277c4cd0b8106760ce8a7309de15949c98a35143a221c2ec8595271b227430744ef833a049403b807b00ea4e3c49a81a30fb61f7446b886b09de4e329ccc4550aed4e3e0ce812514e61c942cd874711aa237440988a122a6183c4d985d50bb228d49c0c1770b8513be2c9915f0aee27ec22a84ee833b4e040928a730e4a01dc03d938f0e86235446987d91026221c85c819d0b6645149cc8a35079a24d48a989b3078a05dc1dc939d86860d620cec8872726204c3ec812514e601dc03a85d50bb2181c51a819d0b8624d40bb915313654e3e539938f14e61c943a388d321724e6e3778778a733049403b807503454e5e03b80750792068c49a53958bb216ca9c9c07700f615742b285b514694e4638883a8a71f176c50e538d94e64e2e3928746a7130c441fb5387909621d29c2c5470d9213c29c1c12f0af94d062e89340a703165450e537f8aca17029bec17726f715942e1534d80ee01e41e1934ca6f347c420153778416081406e537580ea01e41e483cb13ba4dce4b0937186560b129afc76b00ee01d403c85cd0b9624d44fd86d326bd4dbe1e18774a6db21bc40782c6a6d71a743a15369879a100a9b3c6c913f54d9615086bca6c71b1c52e535f8eea0f2c1e2896113660d1c1d4935f10554d863b687010e8d4d7e405935d848a0b1a9adc8e526b30d1c8e083a8a6af0f043ba5355a3d21d0a9a9c3c113b94d4615083b6a69f21ac445534d93664d2e1a383a8a68701ec03a9342a693173c36989faa68f091c1635345a3d21d1a9a1c54709e14d0603b8075267f07e40d0533da422222446b874687570d2c1ec83aaa67701f407b80dca673006c1285337809e029a1f0c3a107c14cd60288256a6671e9c429533183be041492d532f80ba162c471910302794cb631e86baa6570bdc1ff87b908620f7a994c043014d04fe08c813ea64f078408c8180a64b1b5c28753238b7642d2990c0c90c7a4a9a98fc30b06754c7624f8578a637044c0ec81a7030148e617d822324714c66073803f09d2023a98bc181030a04842e0531582063a3c8d2531383b6105410c531183ce0502987c10706754a1e3229286a61b))) (q (ReplayFast.packedGroup 6 0x1d9c369891f0b9621a446a87450d3a24caa32d43512525174395808300fa51942e5891f0a1e11544999467849e4fb2a32d45d0ece1db440d936b126551262a98632a1b742e43bd4a199c5a260439583c900fa01fc0df812522a6206c46f94489347254c50c90db13454dae12791d6a1b750d43b3936b1252172486d88d510d251763678932a6d701f403f83c928ba06fa4d1c5ff12260f244d14a1992a61d9c2e88a19130e2394a1a913912f6058c90889749433254c2e8876714321b3c43488d50eda20bc1a5943526d60e940b190b30b2a28329b5d43512a617443b38a190d9e21a446a872b28ca058c9b55465a86a254c2e8876714321b3c43488d50e5651949b5ca0d0b2a4daaa32c3d912a617443b38a190d9e239489c92111451518e37386c294331cac2e887670d9621a446a87470b2a2862a30c6cb10d1517e36c877a9c973954725818f1b01254e4a28937285e50d44a9807f28be243c0b18ea10272253aa2fc07d00fe0f2471681bf12b2517609290db28b723544099152a8b30d64a2bc81b11be1d1aa2ad43512f5514e2e985cd13e1514603e8081284a0b92a27c59f0aed5136325944b9156205aa24c7450d3a42dc50c5447868a04ac1ac5445868a0d62a21c07d00fe06fa716c3c900fa01fc71654418d9e26ba4d1c767130e26044d1915310361db4a1a85c912f550fe727818f1af150f687c91d6a8674b3c35f53c3819e032c041807f0bf6171272bc8d51026475a49bc937073138ee8f4934c9c5b08340de49378f0624dc1e49431041a38b41e49431041a1e0c03e807f286a1dd40df81250d8a0d141ac881b225e38ec3b2876d0b96172436989f49c771b144d38a2d0ece211c2e786d313e138d634f864a9c5b25b44c0834713460d6440d8767286a1dd44bd86c52865268e03e807f024a06fa49bc783285e268c0958019019a00a41368913124a04e48b7893304ae24dc12582651d6d268e0138019026250bc040807f1346244c48b834b06b2204440e8925069650fa4d1ce3b004e006409880cd005209b40608891285e01f403f8e35134604e47198cab1c5a09f42108e369c6b38ec013801902620334014826d01822244a1780cb00fa020403f8e3502724f0c1098e5703e6284a9e1ce3b004e006409893bf287938ee013801902620304448942f00fa020403f896d1c6a0d1c1ac88190fbe38ec2e685d112f64efc4c04e3b9c764f0c0f9814f1302168465d53c3833e058c9e1897a9c77164c0a8915b033e058c4bd4e359c6a38b42088e3aa87f1cdc09c8e3506c9395e7288caf1c5e0d8413e8e57081e394a716ce2d1ae6063c717543da85e0334014826d0696020403f8359102250ec71a813906c228340b18e489c6b38d41d08e2ca8770d2c40e91c1074a058c50694398e6e2332a1bca3b286b020c03f8f02a86717243b6543180fa01fc0de542f8196009c0a3542d8cca1c82958c76725620ea2462c8c510e150ae43888ab0c9150a61759427819a030419f5425803200a412b54238ece21a2899d13311f150861b287a111bd261e3678986a0630d1c89f4f39810201fc79c90310742417aa0fc0cd01820ceaa0ec8a710d21c24325541b8f3211d2a0cc30f046609baa0bc3092821505602780a88e1b1c0c386858c857b204c43482bd06b908e611c823b0e41504e03c82f30f715046115826ea81f4ebc1e580a6a81b17eca05c0c50ab55026083855aa80f197c23c50a1851240227c3c04b28093e167c390a10c0e3e127c3c6030c1a3e1aa02c0f9059a02a2a01c1e307660602a00c72d0ef54ffe08193fd83ba037227ec4fd0ee94fee2108338a7f3040c9fbc1df01b94fd6183833aa7e70c1c16593f1845a0aa29f7c6c714d923ce47988d2a7db1a7432890cd0e894fae26f84d91b094fa619590dca7cf1bec9f2c79d11b54f8e6c681531ae54f868ee85b0a7bf1b0c36984d4a7bb1e041c9875ca7b7041407b8d8aa7b316b425e53d79142233a9eac081062203729e9d0df27a31b4c35e53cf862a09b2085c10b021e35d29e6c11f21794f2e02a8032a79308841589208a78f18fc39e8720a78b0bcc11082ad05294ee6292865508ed4e860f08119028d4dd60f183b306220fc29b9c3cd05220eda9b3c2df068303e405443398682031c19c5363a25e20f29afc3e3069a0eda811c3d9216642ec8a24f2981460702539c43325a618ca536c6370c95297636d90229497198c51ac8af114927ee453864a93bb18444c5c8a111f925863c18774926b044c0c0419d833a29b44ee89350f02297451a8a4a926b27744fd898b0fbe01d44b0893500ee06840f68a5d146a292c319855326cd29764c58a5c93f7277443687df1316258449a807700f601d40d081ed1e5228d452586330a82154c27889fa946b1f7c03b807512c224d44c581a3024a2234539807b272a456c51a4f299316277452ec7df00ea258449a807703423ca40f98a4a93bb4d8c4ee4a1d88ca15fa4eec98b14e61d8c467498b92c224d40ce8a6d0ba617442e689fb149628d42d0916092c3262c50e86c513ba292c0ce8a6d0f02258451a8a730ec64d7c467498b943a1b144c58961146a01ec03a886d111a4e848af857713f611542e584f2943b29740ce8a6d0d8e29cc4ee8a4b0f02258451a876326be1dd4438880b26e9277603d807714e6258451a85c9272a44e43b18a5d1367) (q (ReplayFast.packedGroup 6 0x3e7e7cf82831fdd53be03380631a3e3e8c1418ff0a9db09dc13c8d3aa9d74fbca74d44b06ad539e21b8456a9cb0f341c754e380ca018ca70cec11a1a053c7aa54df9962053466354dd84fa056473254db999a053465a54cd802e009412b94d7299253342cb94d984962912a6bc06700ca018c69094d59d9e053c7b054d380ce019403194d31992056471954d380ce018c0a9814d19655326033806500c65322a68d4cd002e009412b806700ca165c4be8a450272092c75b54cd802e009412b806700ca018c50a824b299333f40a98eb6a0f71a94a6694c49aa753042d18067002e00946a994c720f6407413c82571fc541ee2d18d5300ca5324783907b298e01940338ed101a609f49808ee2a0f7019c03294c91da2168c6a9907b0f060e44a6694cf8e7245b2a66c597299725f41328a48a993168c6a98153298f01a403280631ad2335c2c38d5c9aa7168c83d8063141e531ca648d691aa6271c06880c300c607f410c8cf69aa701940318cd7072225cc0a88d53082233daa64c5a320f6531c034806729920e444b9826514361ce435292c0a993283c4e394c901a2030c03281fd04323ac2a64c5a3138e283c06880c3043207f40a98f8ea98f01940338063203a348c0a98ed0a9870cbc4e3507b8b465304032806900ce41fc83d906f1dde401c2c394c30e721ceca62ca1b04ca25caa61d07f00d241bc0328eef0b0e034c3ae8783138e4c041979042a983035406885faa97f03540688065297e53040a985fb1ddd530606a80d10bf641faa5fc0d501a2018c2fd8d4aa97b35240a88ccea9733954a5c8cb700ca018ca5dc149199d52e60328e5500c633c272ace55029e055471c4e559caa052c75554b784ce1f0c09e54b599a6052465c54b3829e3dfaa58c06500c6335c67b81491979354e032806319ae0d846a94e899a963bbc0a58e88a95f41bc32f9086a95b01a483754ab8db61de2a54c3d31176529e20094a5908623fa69fc2771a7d3ca61e58f28a94705dc0dd548fa91e44a2a50c14f02aa38faa4fc27f1a015276676827f19dd526e06980c3067d526614082891eb5525e1e0842e92b70914125895aa92b09f413c8fb4a92709f481d5491802e009412b548f90fa226aa46c8912917007413654898d6e1ae434154878e361c7c11e5485869a520e1e183b8a90307840a0547f8ce65042a3ecf7104fa3d92a3dc0d901920862a3cc6e328ef18f43415475859e0ceaa39c4ff28e3110c26a546f8b7642f2a36d17304d951ae1e28774a8d316b40b55467839a043c09e546580ba07543dc545d882210741db545588a21c82a29c0c30182110c0298032a8830bec133543b8aea12d2a17c1d302794e9e1e581bd0382044c85e535f82820e3a966c3c126bd4ac6033826f00520372949c8d5114e19223e5c7cb0341441e3c29106a51b12cc94984b6a39f168c8af50d38e1e0d6a79cc7250e853c9646086fe9e3f1dcc77dc1bd0376012c0544ed7899a143a6d1d12f11464e9c1ac4d9f8ede131c2864c838b9217642d74c798b9e442c2764c7587961b5c05182ea94b30f4c2014a41809e02b2514c08301024b3250cc42b141b0c6c37d49a79146230a4b6c2652011253e34f8a6292931ce449ec7830eb5245e15a83c700fa0204a1292c68fa3211c8978356856b0ad449e89bb126e25b4395942f129e0f349a689170e562524a20808100fe2354469881d10d21d943858c8318ea31e41b182fb0446073408787d0929f0ad449b896d129250bc06680c10052283248bc9a7135638b448b85cd129d2836194826d06763b647f68361206d269e2e4894fa86a269a49ec2b512da24dc3c18933128a1d6c35289b5135e252406680c1003200a419d82550652091c1328f98922721f42c742b5926e244c3c282b5127a251606780cd0106020438a873928c524f62d0875c856b244c71682b5126e259c49e8945010601f436985530a19251603e807f14060224a1a8a3b02c636ca492c2470ca1244e49b8913143224941e480cf019601f4040807f286a06f44a785f51c0e3cec81983a1055e418420a9042924b28644898937286a249406780cb00fe28342fa8944943350d44898a0d142617645144913922625d62ea89751347020c03f85c492f725ec6d184d91b3d25ee26f84e31df5244e4bd8912930f4ba4219497b926e50bc06780cd01960fec2fd808100fe3cec83083a102723b5a4bac975145a176c52049758bae178c52c497182723bba4a2c1631e7524ce066891f805209b2489c91f28aa26044a289870ece01f403f85c91266244c1e481bd12ea07b42eb859712a74f5c308493382c626042e48945130e1d9c4ba90d32421247e49b94551c5a244c0b1891f12890ad649b89531346286415a8913286a25ec0b1891f810601f400c808100fe3c946d98089056225c49468f1e856b50bc49b895313462864395891f12660ad43659435010601f479c94530a1e1154a338a309e731d9c750c76d103604ac8a942b5819a01f4040802900fe17340b1834b0ece3c946d98ea1056a1db441783a506c209b4791493392a6268ca1789371432247c1a5876700fa006403f86c5126617340b1876d256236cc750882f05620e9478f8361239e3c8a499c93712a6268c50c891f286a28b42cf943512663ce42cc8a0c926750d41e68a0d2876234c85b491fa86a24a4a32945d0e56) (ReplayFast.packedGroup 6 0x4a4a330c72d0cc151f6a4c947c92db1a6c4b6540d8a5e5032997c1d5265d0f8617e83e091df03b44774e358d8e38d2879c07d21e5550e36a9542a627040c989548d86125232a34c1d128d1501e2929406a57b039c95e53ff86164ffa2dbc55f0b6d4e562e49394a6871b249a1429385fa0a4a475c51d11d5239e17f88e691c7018447150eb8b9243aaab6c2352ad9554628a9550aa930794aa4553f83ca54baa91c03b2a45549618690e4a9030464a4053ef8d224fbaa37c3d31175503e0f591b8a71f03eca07529181f64a42977c0ff25dd232e07088caa1cf1e04873536d83ca51ba991c6692a7d43460f293229a6f0c3c8684d098b92173c4f74c8582ee171263dc1770b861c7c1de4c778a7a31ce18980dc929b2534684827d1f75253613b82791a6d21be89883588b67151c30744f1ab1e54943b284f12b1e549463b87670ec61b542d9894d09ae1dcc3b7807b00ea01e42de8c7b190a31cc9c780ab10de03dc07c83b3085d13c636a86c500ea01e44a88a2f049e4db427855258d8a442c9c7d58f09e301ec03a86c5129a13c42a084f308aa4d0cac386d50ede01dc03c859f0c6615fc2bb81df23121594a928db90d6236ba2d9c6c500ee01d4acb85b30daa56343b687e1101e4e3c48681a183e20682ac6c6c5129a16cc36a807700f601d43b18c7703ca4c8caca84f308aa563440687df1282068cac5c1250af916ce36a95970baa2534362807700f601d4ac9938f2b1621c4472886b22724d0c27985b32b0e1154abb8950ab171b143b2876718ee25440bb958aab271754362807700f62014407880b22721db4ac985b30ec631dc51f8c7b82ee26fa63bc07700f601e463d86b118ed565e36286d52b3a202c4f495918ec621c2437c86f10d6203cac8558f929a1dbc362807b00ea565cac79598ab3b01d403c894b268e275aacac86f10d6203caca559b8ec61d9451f559989e21504ac25597ab0e1b144a693432b1f21ac437880f2b1d5656438958d8ec65632ac8c6d52b21564e3b38870ab231b1443887672b15563e36288710ec61b54ac6c07500f225a49a38a66ab1701d403c89ad268e251aac3c94d0d8a01ec03a80790daa255c523824f058e2024402880d225e44e443684f308aa561c2be9589824a0d72ac3c07700f615742b285b5145556162cf862aab0708343185581845609b2abfd0c7058925364a686d313f12536abf86d5129955fe362807900ea093c1638809225e203c1ab870b0ed92536369894c9c6b092c71a557d8ede55ee2bb87170eb955e63978778aaef167c9a455758aee1c5c3ac55738d2a091c3678a6caae30c24139556f805a006c12b556d86d609c2ab5c22b04e155a63638648aacf1c7434453dfa7be1af2ab2c6ff27ca1d22ab1c71f0715558607d80aaa54b14f4952544184465102aafc7330e521cbc637555d820e040c316555b81fe0cfaaacc9a70df551be090946ea1e7018c07a90f2a65303d4994555783ca24d28b3c5cd22cd555639084452aa71904019517d8e4a45f43bc55518872136425e554f87f60fe41e083bcaa9b04842df90bcaa4b069c85a4f9f9f3e09f4a92554b86720c1c17651a583b603dc8d255498a6a16f42fc518b8232462aaa3c6d30c86132c35d5545848a092c54143838d0e1a0c1c18146aa870a8417355418db61dec47c882111520d8c3878662949718dc9f786db149554fe38a871b22e654f6184826ea70f013c052485189d200fc28b8437270e2144964538789d200fc073859708ae4e1c2a5553b80ee01842c181d10f324b22a9cc85508e954de109910704214a4e393863725261d12a9ac6cd219d54ce2ad84aea1771de485d8746a7af4bd41ce4617a7ae185aa98c619261954be2de8182aa5b2284420552b824a15faa94c7170e3e0e3aa93c1b50ee9549613c8fb8aa47064c071808caa4311549d153158e2e15e21c6d31523120b541c6551f90be12faa8ed49b25eb108c97a46618db61982a8dc3c50305546640d835caa2f1ca43a355158e8a458c1ac55138b16283aa88c6cf049e0d74a87d44b0ca1543647991deaa1715dc2b285fc994b357c2718ca4aa1305dc1a683b8aa0f035406885fca8af515c8a955058e0e0d6269fc8132889089611382250f2d349669f8d2491e301dc478550390be1faaa80c6370c911a2e409835c8d0f1a2c38a8686a9ff03440618218a9fb071c78a54fb8e4a1de2a7cc4cd0d7553de36b80a30a21538e1e89164a9a30f141fb54cd887a12f2a2dc81306ad337612591d6992f516c3a44c95992a32bc648818f1959325664a8c970322337264ac193031a3252a5cc0d101860864a5c54c3902a454aa51c3c5294524963678924a973019403194b8a97f172447a5333a666023283dc6c712a527de2d189f69aa701b43c9493d8e760e4449e49f7a0f6354c4fb8067002e0094a5f82572986535c7d2842105063fcaa61c27904fa538c2108fbea0f7354c4fb80d10186086400b802529ae09e412b94e29aa727dc03194c11ad127de4fb8d530a8201a4031907b096a1d3ca5f507ba2ae1e0c3ac907b29a127de6a980d10186005c012821913ee095ca6194cc93ef15040348063095e29142a3846513ed530e12580c301a60cfc0328063298653d668081531d75530e034806500c609f466394c31a0d4ae61a292b8a9e70cbc20354f18b0e3adaa61c5872985)))) (q (q (ReplayFast.packedGroup 6 0x6ea4eec9dd22895c7e38288b88c2f151c30b571d865e1a7c37d464f88aa193a93ac5d924e95c6e1a29714ad47093cb5182c6ae33093c49282c7101e22b2abfc32b2afd494e92986feae2f5c3c2005715a29a5c4e9b183588f93204c3e45691ad22163aaf2c54d2bc94da60fe9368ae2305dc781444d889a120aa36c31728d95c3e3ce883ea67b1ca499e570d823a050aa47d48f0c1d5c2e082821901b2156a8bac4b922e94e362e4938d0b5d58aeb15876cae130ca437f570786521beab82d1390b615c0e0fe8952ae03176ca5556ffadce5bf602781beadf7157c2eb9128adf30dbc1db56f7ad9e171ab7ac32b0df55bce19496f1865e2c12b77c86911ee1de2b76c86911ee1dfab75c345227d5ba60fe8406a237446c3a356e7837606fc07b80a8a6c34d8440d83570e161c1c9a256e58e160d5ab71c7310ef55b8619482c0aa831cc4aa056df864e1002b6ec52f098a1422b6dc07f00425b22b6cd0a31f22181c85356d7ad7e0edab6ac10522d15b4e0a08384ada304b42be56cf8a6a17eab66c3c52d760ee4b65c1dd03755b261dc83bb01025afab63c59716395b1603f808107755b0e2cb8c32ad830304065821928615afe1a98355006516ce2e785b2ad7b491421756bb837606fc07b8218a6c3237c9b056b98b9e17245ad56b78a8e173c8d05143a2860d62b5ac72528b142ae2eb938d21555ace3c1916e9317176c2ca898b29f55ac6104842ead5f1b6c88f56ad8e2e15bc3ac56aba94e1dea9afc3e3069a4d7ab54c24506ad55e62f19578ac7f58fc1ab53e7a7ce477aacec1252b395a9e36d86970df145f62ed859522f95a965b785cb16b95a8eae48808a15342a4405883f08015a861229622ad3f21a4b4ec83b080d5a6e01983532aa95a662ed916aad2f093c34e96958e4a5a32b49c1f312a55a4643f8888ad1f0584b0f52b98656093c95c568da3be5a2e86788d52d131c3ca2d56878e0e53a2b42c04b01495a0e0f9819eab1356248ad56818d9a54eab3fc7db0fc244bc3b6870b06b159f6a258a6cacf7157c2d755f78bb257dab3cc5cf0b92304ab3bc12b03e2574ab3ad6750b96172460e5675989a173c60a5673a25e434ab38cb7317da0f4c62d566f8e7a1904390566d98a6172462f566b8abe310ab34c5e30bb230e2b33d667189a173456d56678b92174456955a5813e569260bd6670b92173c60b5667983e172c6275665a00609f46a356639832172c62456618e4e1ca46224aaf955a172455755bf83f256fab2fc71d076d21be1a2812b10de068ab2ec5cf15b1596e1a683ed076d5966b2c8abf0b9e2b6ab2cc5d30ba23072b2bd6570b9e174455e56579832174c56b565598c2173c61256538aca594602a80510af9593e1e990dcac9b0d3439d8720ac9744bcb11479b8f361d1279cd11b1e7159261a683beac8f0f4c95c56278636589ab22c24b2571590640d9640ac87178c61a56418e0e0d5ab1fc343076d58f62eb8c409ce707e4ae94e6b9cc239cc32f8e6aac7703dc05252dd83064b741dd563991aa04ac345548d81fe5232b1bc3452a8a0d5ab1ac5db0ef1475631b872723a958ce1a287350f2d45761e6915cac630b240cb8406ac5f512c1ae562d8e7a0e2ab15c843240d58a62df8720ac4f07b42035625849e588e1a2835698f70f1463d5455889e5152a8cd5190ed94eb69d6876cac43206c1ad561f87820d341f183b8ac3b1c5c2e1561b809a029ab08c3452c215866a25835aac2f0c6c17355d387a6574a202c7e1108607e41e19109076e05841e6933f080a021418d82eaac2b03ec0535613879a1002b08c23f06ad583e1258a6c8d271b34349560d895a012425a4447888e23fa96ec18325b9582e1a683ef076d5826392872d18d1581e1db81e3030543ee87d864aac0b02841755603a2a60d641a28b42ab8b57143a35601810642c42bb8579088604b401955ff8dd6183aafec72f0bc623d24c5c98b0c1d57ee0f98ab0abf303641fc5269810615dc2bc844324d157de2ed8c2eabeb11ac9c155f3878e2582af8c11302614de61e99378abdf1194098857ca9d71ca4a7555ed862257ae0f183f6aa5b54b4203538d910e4e32af4c1612695574636395d0abcf0d141ad55e58aaa0372af1c7810ee9484e9098746abc31cc41e9877aabbf04940b081beabbb05bc0de55db88aa53da8a0d141257d40c63b39030a26f0f448ef9137257d458e8a9916323bd576634b94ab2b47568c47c55d7871257560f081190305574e40a9444ab331d8cacc55d18d3a47a2a82c869108e235489795050e89573e31b86910d8e50aaa55c72d295557369f786fb2b9709dc33155c9a25e0d72ae3c81106ad571634588d4ab87178c61b55c1a6c6101aadfc40723e21d12aded139113556ee00f8256ab73076421755b78d3a433aadad3ef177956ce19a82eeab63035c10c489f913e1d22ad7d34b2282475a479c8f30e8d56b61e88bc4ab571a9434255a9a1725682ad3c0550a2156962338510a6f34de485955a391ae477aad0c6db2801567e0ec80dcab3b08fc1ae559990d223548ef55978cb245f2acac3d1118d564e3b1886911aa3ce2ac7c6c70ed95636183833eab0f12942468686a6b71d9c9ad553b8ec61c949a251e9a3d21d22a75c5952689526634894eaa0471cc481147fd839e1ff2314c1cf0c51292e3488a4aa527148ca9d46938d26) (q (ReplayFast.packedGroup 6 0x4f9c09d877707b226a4772833b04aa25541238fc0827729540338069148a1b1c351872523be234c85c881d0c7a283c346873d00b225f476d93e70dba1b7c46d879d0dfe2354409890501a6030c0328063228a17a41b189a91dca0cecbd4813b1fdd3b9636a93648277097c36386a304f203b486793ed242a1c3c31c803906ca04ec3c5436392fa034c068806900c60e7c1a583fb06c60d942c58d5104f2475a76dc97d14aa034c068806900c60ca44aa86d50d7a0a841fd89a906960f641b1914506ca09f42c58d50939f034c06189cf067e0cbc7728a5500ce01a434386a5149e1a3c8ef88d321723b6c31e897d0e7a1a32772c9cf0186034c19f8a491ff23b945278727269a237c4218f6a9dcb0cbc034806513ee295436d90532a263b927fcca49139e0cbc06180d3067e019c7fc86db14a93dae197806900ca018c8248d351dba53fc0a78f6aa0930194031865f1dca35040a784069db70d7c4e780d301a201a40328a0f14aa0fe41e9946f2092162c76d57e58cfe5e92525c72d14950f860e783e0ad3b028c99255838f0a560a879c1eb21e5550e1e195429daf1b4c76b53438b9e4d0aae0c7632fc94cae0e4932aa9bb09e4a6e42bdab82454a15dc76905760af4b4e5819866a0ccc06e58178b96211ac0ac59f0c5d459e39485990e8544c68b3913122a5604e22a944eb0230d1cc07c12b28b15dae34b976ab01b0c349fc5713ae265f0a743ce871a92052c776580b8bb222eaad9c0972b65602669b868cb00f01f4041850eb00b01fc04185c6b0070dcc390577d80fe01f406080cb2ef9600638b871902455b6e1e2807f0102032c06692db2db55ffe07a80a8affb06e406280a8aff705540a48cccaabf1c94aaf467d8cfa1c82bfcc3c9041a0702bfbc1eb07ed5fd639e8688af735afcbdc57a38e7a42c4bd157f38aca15a485e57f1a71207740f181bcaf735ee401957ef818e56c2bf6c1d921795fae1a890bcaf8b5f1460157e983ba06e2b63c03302e65b229d5d3ab080552eeb638b2c9cab395467894bb196d5f9e1a397d6849309248eb57c1848a5f02855c5c921555f963b2876717715f8ebf18bb10b962e6abf1c5c90b9e2e62bf0c7771f895f7e14892beafbb01fc04083bcafb70f34b6f57d98ee20702be6c3d12dbd409604197cc9f6317e4aa48dff83d60ee26eacdd5204a37fc1588fbe9bab375415682b71be537566ea82af1f615f5e1e883a4afab19ec2e257d38182033419b577182ea5dc2be8c307061a1af295ec03f25795f3e0f190bca67300b499c57cd888600ca72dd7cd1cb632ec0a78e40af9b33d466a81551d5d33d60a4814b19e9113e22784d4a6230e2c9888386af9759a461985db1899205640a8356aea33524820827d2009557eaaf9750af930c5413757c782da06ec0ed8122af8b2f341e78b88af870f4420157c1adbe4d8c8eb57bfa0be5ef683f877721055eee0b885c2af7304b40b996cca8431c94a10938aaf6f1cf4bd1d79d0e415e2ebc597a2af6b2efc2ed8bacaf671b44164578d848a56baa4ad78d1a0652547cd57b1848a0a2abd7c24523ad5eb61c597ab823a1c82bcec34f2f5549060279240af1b5e74bc657ab86a200ca7f7cfef0b163b1abd4cd350b1633327fad7a91fea0a2469157a984fe0a0469e57a79ade416c13e9020af4b0c5c13750bb8e4a42ea84cd0990cbe4072bd1cb9707b22d528ffd0051f9609e46a443a787a245148ff83a6af43079c1fb579f84fa352abcec28304ee345abcdca55147a175c51257999a9a411413e9008af2f42c4019812d0af15e56051850caf271c7c1c357918d924d6a59ec3d107a62cf2bc7c3d107455e367f694951a615e2e1e983d1168d5e260f48384af0f1cecbc15785822a045c3904b6b8e4a2daabc1c351070d5e060ee83f6aecf5d9c7f682811a6145068eb83d122815dfe1a3834516815df610c81b8aef726a42ed899e9caf395c8ef54a9865e52a29c6c5d927195de61e895a0aeef172cafe577580ca03441fb8384aee7025c0de53a7a6ee037404b93a6aee315b42e1576f8d162302bb6c6c927615dae3649354aed30e74b6956618e8a477cb30576784fe0a2468b55a38d9238ea462c32f118953eead194faaecb1e1c9b752d587ca4b52bb1c16f07755d8636a9106aebf0f2c04b833505d5543ea878356aebb12d4b068890ad1b093cb46575b82ee171abacc7170aed5d5e82090790de6420abaac5672ea7118c2bb57518e5a310aba7c0c7018a0fe2ba6c24f166d539639794e4a24f178c893574b8baa51baba4c30b07f15d1e39e8684ae8b0f4c20051278abe449ab82d70511c92dae397873116d55d0ea52877aae83217c43a516d8e7245b286dc55f21b545b63c085a522d94f8639785e30abe4f843bc573f8f021694a24573d8b3230d2b43d6870c95554e31f9552a9cb21f485c855f0bc6163c8a2813329c95cee231857ca3b347642c757358d9e5cd2b9cd721242123ce39288f29227244c4695737865642bc3058406ae6b093c423864f914644bc1ae8357024a1c3c327857ca67b165499e5733ac3e2e02b98c80710755cbe0fe91d2ae5b47d42a5572b908a1e9286dc73721b55a46b828810a1b704e4b4885b0917f436c45f5729817e22542f557278e5e157c2f193e12289307e60385e3183d5c965b783d3189d5c8e04f81c0ac97093cb25572182c2) (ReplayFast.packedGroup 6 0x28841cb8909127e0d1cb5a43978046005c954426381aa03442fd813b024a008c00b92a90aca176c2e084b926921154484834706b2205c8af886b09da27aa09ac13b026a0e5c2c982630e8227dc39d890312aa29548ad81250b2e28942c7971a84c70e5c131893f8b3604ea490d4a52f851d462cb813a872f04d41cb875101aa03442fd89f7120604ec061821903fa0e747bf4751826a0e5c481813b01a6034403480670ea2288439d873907f2295450d8a2507a6168c82f908b201e1d3c32c90948ea31d441cb8edb02751d4609a83970ea2240a48dd06d0cb24012239c5db14e2019c032847322e11d4639d813b0bb6264c06880c300ca08640fe81391d561d4475749038276278448d89f6872f04d448183970276246e4e385db13cd240e09d81fd120524264909381133d240e391874711be1cfe42194f28c2b173c43441ff91be210c46e88a103fe185407984068b1f271c1e98972872f04d406180d104321d0406a806500c617ec2c783970d273bbca598d4a8b1f163c06881350e82019c01188f3079a5da22c7c1350186034410c813b0e460354033806313ce17ec0fe8f6319ee09f490941fba0c6197c82e41ef878a0ee209ac72302762424767891b0d2604d45128a3d0b92157c85b933d11aa234c46e8161102621f445091290b1e18444c981492c3e454c4de41358d26246c06a80d10bf63b3c09d89090e821c8c02c8135120628242e4874711e642ec46e83051142184430781ef03f6146c3dd885b0e7e1cf436d8a1a8e7f1cfc3298479073252b209ac74107fa1c8c85b88f32176234c182887d127e1cf44bb9127026925de032909d12ed24fe47990bb060a1d041fe87230e7e0d7c09a86db146504d685b88dd114245ac469887d11aa204c2e4855f267a18442c781350292454c90e4693921204ec2ca87170b26457c4f5891b1412172451287630d26286c39e8973068a4c5409286c9227d246e09d89090b36035406885fb1d9e04ec48487171236289485b88d511ba204c450916b127e4e047eb496b80ce019480e83611e11246e484874112361cfc76787230e8e42ec47988d50db2204c413896b079a4d2a4b5c9090e82035406885fb1d9e01944b583d9133e42761cc897092d742744b5534b81aa03442fd87170b821c6403480670046005c1e083b7270204c42be8579093e1adc343491b8ec6035406885fb0e2e1704767813b12121c8c38c806700ca018c01180170e7a4d941c287472176235446988dd0db2204c41390b911424d2c1e083b7270204c42be8579093e57bc48d860f0d624bd443486f52f4d4d2e767909d295626c284ed09d02c21c548eb934b05221af436a895aa6cb0f344795351904e3fba84ec0d501a217ecb0e491b8ba2173c48d505388ca15f2824c1632421405603480631aba197c6b846938e2e0354061806900c6164c8af89eb2a6611543498a149fdf0d1c1d24ecf8276242439187171d9e28947f7977b068e166ca2c81250afa11944f58a150b9e5a027f7cecf12aa175448487230e2e4e047f74ff98b36603a7f7c92102760344061806700c6008c00b81310426166c09581f3195e571413c8e509d9f04ec2ed89090b2a1c5ca8b88d510263b3c7ebc9bd0ece454c77fc1250afa11945028a650b9e1b34a754ecf921204ec2ca951711aa204c2ed89550baa1c8c38b8023002e4e0449f85d102565114a2c89930e1657bc39e8a052ed629c26a9c5952a2e23743cf88d51026354c092812b0afa24fc2329381140a29944de85cf0d9a1d9ca754d5382be454c0f989bd270224fa52ec65f2b2d292603283611ddd255609d979b0bb617645044909827601a4033806504c627dc39d873929821e0c52a85a31212176c2398a7104ca255476749098e2e289450d94c50bb228242e18ecb0daa28544ad8a4a88e701a403385db0b16161453882652029098e06a80d100ce01945108a5d04c63b242fd8a4884c729740328063002e00941318ccf04f2095c75e42639442242409d80d501a201a40318059027204d409b898f0e7a29ac2fd8edb04c2098c6a5847320dd29766a983990276035406980d100ce1cf453585fb14ee3b6c3738a5c9aa73bfc51089090276035406980d100d2018c02c8f6b131e1cf453585fb14ee3b6c37386db04c2098c09a8137213a35c4239c47108e601bc6a94f6b86be0e6277fc3990276035406980d100d2019c032873d14d617ec76d8ed11dfa197c3738f109db729dc2ed8a209d97034401193570eea0f240c04a5592e6176c4c94a4fa7ca1d12524c06900ce3ffc2c59006948b052c0a48cf8941f1d9c1a38796939f345c32f8d449353127c2be497d8db63bfa4aac5831d9504ee522824b0d8e04ec52786a32d2a2952482c3c326a104ee09d806900ca005c01289f70d4a291412b869f04963b14a898fd6827704ec06a80d30dcd04ee4e7813b149e24145248699148a29544828a490e5a1b6c45495a1079a2554a65824b14952556033806507220e12454c6370d8e23dc47c88fb114e22a43ce95cc920b01a403386a50d0d04ee4e7813b14922954393934d11a642e446a88130db656841e68363120a53648eb490592aa26a41e085e99dca0a84b2f43638d460ca436593e682771a8c06a80d301a2030c0348067002e009452286c714aa477c39288d32172207431e868d141e17ec39e897d1db6))) (q (ReplayFast.packedGroup 6 0x330a656cce9029e3a8a2b7d3a503da3b3c0c9818f03161e142b7862f21a232b40ad8e4c9feb0d2c1d24fd783ca06027b5c1e902890e5e1cb97fb19693d8e2cf86329dff01e403b8dae9c33146c2928e189dfb05246c04ecf83da1e147674edb893a18ca768d61912493b3e24e84a10c653ac642787ae9d5f011c12b4e9787963a2e36a95e29cbb1d643b787712a960cfa559cad903fa2aca721c0fd03b6086271bc7810c65369e549826515b1365e119830f04d9354e13980d7028933de07f91f299af03f410c4c938a6611242414c79ab420cbca534a7783fa07cc5554a7194e22fdc0f98ab694e307f40f88adc94d70c3491e90e094cb149c3704a5d899a171a2efc6dd0bbe1de252dc31704e5295652a87032d0d2956b4587449493175c9cb4a3d80aa096251bc53509a9224e2f581670f9e224a519c6cb2d2d2896369896094331b6c53689eb114e0f344608a1894432eec1ec8b76942b42c42bb4a098bce02fa502c4d30b8127de40d91d693d756848db93ee937b19fc25949b78ba656624d8c0552049267e27d93ba9327227447b939b0c1d263e32f865720e126263989133117525de369946a92e7076403f8105233925be0ec818092d707748c84955835a060a484d17304e12406ab68483089a00c41bb827091e7040403181eb24b51d4622493d30c7a120a32dc51d087a11d211dc2a904761aea20cc1192a7d103620c840d0ee9163e0ea92aa872f05540a78e3684c7369c64982811b2d08969a8883a83ff053c760413b8496526209ac225026a098c3a8858f03fe164c09d951711a642e446a88130e820344034806700ca008c1ce839926be0e5c2ed877d21760f3436c838f0e3a1a344d891d70496296a112c13504c61d442c781ff0b2604eca8b88d510261d0406a80d10bf6019c011839d07324d7c1128397937a475c1258a64844b164ca8b88d321722354409872900d2019c03287630bb61df485d83cd0db20e3c1a182250cbe405477e814b06b10896034806700ca405c768865b0b121e5a0ffc5930276545c46990b901aa03442fd806503fe242409c8eef12aa15946a941ff8b2607fc09d872901aa03442fd806700ca008c112899326be0e2c4de871f0ece3bfca2b4225aa2e234c85c806900ce01942ed877d217641bc80383cd0db229741c289890c7a1a320ffc13b2a2e234c39480d501a217ec034806700ca01641cb896b14aa24044c9896f191642ec4798eef20de401c0ff83050a4a0f5c2c48a5d044a49ca4b5c729068a516409294b89213019c2ed896b0ef90e5e069806700ca0e5cbba458f8ea2098c2c98135121204942c78a250e4a034403380232716515c46a899f10264d7ca22897292e318f4772458f944a04ec2c9806700ca271cb5a938b0b1e0d0c46f838f10864da2484c2630ea2289406a80d10bf6242409d859312ee4e2c0f688dd114218442e485cf141227ac49fc56520a5242651287250ec604ec2c989550aca15f423289eb142a173c36693448ea31d4413185a31441163e4b98345138e163cb8a475184c6168c3a8813901aa03442fd813b00ca3b6c7b58eee8ea324fc13180d501a217ec09a813b00ce019403185a31db6263c4b889770ea2242466b8ed11dde108413e8ee2921325dc033806500c6052c6a5841108420e3c7fa871f135235ba3a8c97714ee1cbc034806700ca3a2c73d8751082224241c7497780ca52c44bb8e5d029e390a4bbc14b02aa3ac24b8c13b01a2030c032821913c252c40fe8e5d02963ac249fc263027624fc2d18eda927f098c0118017026204942c980d501a217ec09a813b00d2019c03289f714ee1cbc3a88f6b131e24fc4db9153102242e43be8779079a1b641c7871d0d1a52ac535493f81a2019c032802326fa4d7c1a68a3713c20e3ca7283cd229d242603480670e3a0d344db9153102242e43bc86d90cbe1a3453549038e5e44cc3be475180ca1d444b8898e8ea329dc0338065070a0e2c1e6834322861df21cbc34d0715098e09a813b00ca018c13183970ea2240c2cb8e86920728843ae878329711d4603280630b363a1a239c79504cd0e5e1cb826301aa03442fd847300ca018c7848d6902963a5a1cbc93f02760e5c2cb82630ea10e5e1cb826301aa03442fd89030ea31d445104903827601a403285db298e3c240a590f0872f098c09a83968ea327dc239d15b12a90e5e512813b01a2030c03280630b2e396c0f68219084a0e5c53b951711ba22848ad8955272e28f21cbca25027627dc1c8875914aa1a94239426381aa03442fd813b0046005c0928263144a1d44098839714ee27dc4aa856526924dfc9be915f08aa12e44de8a050ece13b63648c78872f289406a80d10bf604ec032872928ae545c4de88dd26fa22844aa8a3d298e3c242e4814f0c21098e06a80d10bf604d409d826312aa27dc1cb8a2109da25cc481890892d729248034909824a459469f88f6920713b44b9859b12d513b6392812500ce019427683cd071e0d344cf859b28ad13b62cd88f2872f098c4aa80d501a217eca63813b0186019c03283970b2e4074784814f1f1e0864210827d20b10e5e03480651dde41fc2c3906e84c7035406885fb04c613b4a6389f70aca170c09d806512120e5c49c8751034e240c7844909a98e16542b285c300ca3c2401180170262069c481c14f1f1d13b64fb8565024a) (q (ReplayFast.packedGroup 6 0x27f61ec88f4810f033406786e7019a00a413a80831a3a147403e8c9b00fe33840408d1300c2032c69386550d7e1b0c36a86d30e3a258c4fe954f2252022404387fd1a31494632c8a1ea25301fc67080cb004e043c0a38cc89a67033c06680830102518a499c0cd0196020403f89331a661c6439e954e9a671a3ca3b868f258224cc066802927365c7c06780cd0106020434792cf0ede1d6c4a749339266253a66fc85508ed266642d912892671a3c4cc873912664b024e0c0cf019617ea4ccc07f01025924347893d0196030400c802904ae34cc4e08cdf135e2664125916d135608640fe8cea99bf00640148257010201fc1e88cdf13b1270600c802904ae020403f8a691382337e1258cde9a67006401482571a0a03340608285067e34ca66fccdf074233fa6acc08100fe35461e083ba91c7238c92894689a57327467f82b71a513396347968d2d1635146ac8ce5300a033c06585fc99cb0334065808100fe1c5c38d871f0d125c6c03f8ce5010234ac6a883bf2d695c7e06680cb010201fcb8dc36f2a9d356603f8ce501063562b5ac3a113755a563b78a28ad1701f406680c100320204014868f2d1624f412b8d072d2a5a5e19f82e4ad2b5f4c1428d34ad170334014826d1a360064b454d598b8a356451d568d819a0064014826f1a365a2e13d82571a0d5a1e2d18a1cad0300bc2b585c71fae1702b14c3c3059a0c2c1de81e301b958763b5935f8d424d7a551caa3176217445504aa38b9a172455155ef95aa17446274aaf955e17442e68be6ab9b00cc0bf96c8ab8b0a841e195432b2f0bb4aa5c0f9014d0d261e897432f8504a61a4812906b154fe2638508aa670c6435e55138a6e4a9a866d0cd27dd516ea2d870f0c9943be2de90eea9ff1b3452a51bb8e5646ecb1154eb8496091459454e58e1e0d5aa6cc1772c3d532e3638651115a206cb7290fca98f1b1c52a53c98d9e4f22a62c20d0c5d212615092cc8f231e4442445038a064cdaa60c6c7297b18dca1554b982060bbaa59c6c70d923022a58c1eb0c5d52b61ec8988a94f1b54a2cc63d0d79095615082a704a9515e1258e56a807479cbd853f58ece43729f6d78500654f961c3838b03ce5eb40a053d38b8e555c2e053c9849e29529ddc29d22114e6e1bc826ca72f012c0565365a25e4daa9afc24b14a94d4607e82129fef14f4c064c85899a32127d4c53d0a6a4cb26ffc1e51bfd34967d48d251a213ea67d4827d04f23f0a7d4cfa905063fda9a5c60704014cf63b981bca62f00c40148025003a0f14b6b52f984564cd2955c7250d9e5a3288ec7290bae44728ecc72f23b24512954c0432ffd49ce02693aea4b7092c57c521d8d4e1f9482d521380a615da8cec3d906960e8a8a7d62907794446395934c99970144888813102fe0ee265dd14f1976332a8c8c113022e170a8b8c69122cb1b6c396911ea29f064c6655143832606346d64b958e2e5e4a5a9cc01172a0f645a9513388424962894c1c901e21eea829d0531f9e411413b9008a0a7414c142827b1fd9414e7da827f1f353b562ec90b922725c7c3bc4ecfa94a2962724c62b020a18ba697cd2f1af5371e96086e69a5f39240c78e509997371c0c68db29977064478c47e58d461f92527ca4f0dfd247e125824515dd1f9634f869918d115be48f80dc89fb09f46f240bb83da1e141fe85ff010a038c767856f197615d4319862f20a6243c05d83c9202a1dd427e87e503fe332c207912724e21eac14182850fce08040e391329997038c7678cbb0aea414c2b780bb03da1e141e487750c5e021480a84fd0fca07fc01e86331c5a014c1fe85ff085e118424d8d2f19960aac04587ab0fce08040e481c719a1332e0838ccb067534be0a791429997034c18683072f2e191436147e583da1e1471683c90fca10bc3fdc2db04a51f960f687850c6618bc36a8a3d004a08c4116855925a21b0a05dcecf197615d4829856f07fa17fc3f282ab017623840ff40bb81c600f404587a50f561fec3f38201038602ec0e481c5038e32b40898935073e4f24665815b1daa0ecc77a4ccb99a2500c66547e59d9e32ec2ba90530fca44a40ff490fa97a056c0a78eec8fcb1e140f68cbb0aea18cc24d85ff07fa3b3c2b78cbb0aea07b43c286330c5e414c3f2803d121e0ac4083914f029e05449fa8d2ea29f450c9fa8ccaa287056c1438f0a921f038c485890f01164b4c3d587e7040207240e38cd102b63bd23f2d05303da1e1465d85750c663b3c89387e5225207fc14182852267126c66c51299976014c97c47e581c63b3c65d857520a6014c2b783fd0bfe071c10087e50f4e49c497c81fea24f449c0ad814f1dc1449e8948ccc83ff449c0ad81fea253054469d51279a1a054466350f184e609bc1bb9172a16f5e14098509da1ee4cd284ac10f02cd418e37282a30d79414e0f68cbb0f0a15d4916862ea02f499406e5015879206f2807c239055132ee76781ed0f0a32ec0ab859f0c6618bc6748e5a89fb13f4751c5350b7a51c26aec1e307664c5a6accd5d0b5a356265dc1ed0f0a32ec7b14e418a6a51c265dc7851d9e07b465d9815029e1864674815b1c8132ee0f698150c3233a465d4e4d887a16b42614cbb997632ae0a88caa99d318640f485790ad20502661c5a7030515be2b7857500a6062c76795f100a6063c0c58131022232b6656815b02a2) (ReplayFast.packedGroup 6 0x5274ad69176b05f1bbc6c556498de235faa8fc4a11b1a4c146c8849d0916362cb248d86a93b35ec9828d91293a364ca8f8999933235fac16c27b1af1547e982951ea93b60b46bd546f892251ba982c4971b0e52746bd93051b2660b6930982d1af1522e6c0831506de522c874582d84ee3604a928d7ea827194c0078d8b061e35f41848d7f062e364c02e82f12826225c370982b81b6035c3bb8d8f0bf6188430c98299aee52de0a88d8c801f0c246bf83172e35002e0e9805d06c200243da87c10fda003c13340098012002ca5b582785e20c241858d7b1b06088c1b0982584ce1f0ca335823838e07241becd7306fa360ac10d6b51b155eae08d97aab03f1bbc6c8581d829e3242c0dcd891926361ac06c14f225160163298478a56b07ac35b92b4afff04046c580ff1afe125cbcc57fb8922362abe9c6530dcd5f1603180ff01b95ea61658338af4f01e417e87b4a8ef145c28a85190a36361c6c48d8f1b26020c6498ff728ee35fa926c2f505f635fc9268d7caf3709e46c083751af54f2e22293caa77311dc9dc86530cb2364c6bd80712f495e6637b8d90af2704640a0578b8dce364abbdcd732eeb52046ba576b818e032437352ef83aa07449778d72aed31bcc6bf568d8506324267bc23304560f0c963413f846608ac1728d8b0a2e01841558d912d1a35dc0788cf7078e0bb43b781c1027e5d9e2078d80a253051c6b9413f846635f403c8235043a00b46c183b7085a04fc17e8181242a44a46ba4cf7846608ac67b82e4ae3f35e41428d7e91e7148c4798d8ea93b4c146c983170cde09bc00e90e8a60b1b64b8f8d73260a52746bf5305894636142929305259221643ca92631af25da41849766aed335ec181865f043e099c6c0836108424b8c6c1571fa8fa364c07e81db2e3635fc87480192e3e036cbb3d1f72e8710846c0571f80c6491c9258d7b0fe235f2b8dc6f31b255c4e3798d8aa60b12ac6c68587260a35cab6fc4ab1b195ad637b8d7ead2b0a1c1428c911afe5a366c0968b061a03f4871568b8dde364ab24c68f08da15042c984ad009243a209fc1c903a6073c6bb8d731aea0dd409f55ad86ea3602ab3c36f1b0154b6254951f8de23642a4fc27f04fa3644648949d8de651f62548d8a91e7147428b8d891b16020c47954778cda36440ef85390bf61884a37c6f71b15518e1e281c0a8a30a0c6bc52efa74235d270cc1c302891fc63f88d91133309ec9318d788fe3128c6c284970952361c70c865f086e1fc42518d8500f20c0c02f865f11ce149421b835f22ee35dc6c092ef1b0612a423b89991b1550b6335942ca87f0f2c04b81c0a86f5b7c9b196a8a7eb18343018f569ecf181c7b34e4b8d9e1b345894cbb9976392a5e5d5ad17f52d4e5a98bcb079e2e1a9e1cb8317fa0f3c5e3539ba7362d441ec8b92a7370f4c1e88b42968b2d4c1e983d1168933c67be8cf102a63aaa960d78b2f8942ce8598b829c5f2d3c1ec8b909b37054c0ac815b1c5d327e1e18c9e9b2b365415882ad1b3536566ca82af1d753a369608e8d09c6362a960c4e909b23622928c437277144a68d982929f9f547c43a4fbb86be239a7dbc53b09053eaea0c941705d93e6600884749e3b376c7e7900904f235326edcddb050209ec6814ddb9f360a1c68b4c9fa212078c1db44fd89fa376c64f827f1935376e14082891bb513f670084fd19513b3ebb397989c8f51f4a4e8cf89b9f2bb41278b769b8337047a2828119d53706143827b19d934961e883d3168117e62fc93c301b933f608f818093bf34946e089df19fa34946e089df1a01370e5d78b6d079e2f926e0cd25050a0a1c13d8d1499fb09fc67e4d3383fa54b43084d2b87a24fd230bc5cf0c2d349e041808100fe0efc38f85c680431a8c010419f83e2233c3ef819e9a3301f403f901493eb120c25649f19a3227d42e489f09a33172c2e78a2c929f3b3ca374021929e0084067802b1a32120a68ec07d01021dbc3b882ec9a335a548b74d1385620abc7324d0587825f72672c5cb286d29d636a8a2894d300ac24149178e321c7434143378d964fa2043c3472e25008604380cd0182253c01083370adf0cfca2843378ade008406080cd066e0a1c144805b010601f40398019010200a403f8251122e3ed47dd8f1d1f72373c7d5826f06ea0dbc28e843d01c2194c75d8fb708ee073417e879894bf50fc72349459b823c4c0c88e4e8adf00841c9856e922f0334060801900520cdc12889de8adf1a3c2b789450eb515be06780cd010602043b7943280431a3c49e89170042032c06780c1019a1a3c49e856f010201fc6ac954f0e3a257c69949df85020a241438f9893b3157c2d849b5869a5f724d7c08100fe0d34884498d8322370a4b1cd2b12c632641568c9e92c70abc1588d0092bf1c64ab349339af2191c6c24087810e096606080191121021e0438933019a032c347825912be29bc53a89b5127a0fdc4ef83d1019a0064014826f04ae346413d8d0492bf0964043893319ca1a3c32c8695019a032c0148a6314d226bc49e83f713b20f441378d1884b3021c4998ce5019a0064040802900fe0d34884825912c6196434a895f048a09bc67e4963803200a4040807f069a442412c92cd019a030452f8963049e09bc19b949f19f9021e4998ce50196009c00c8029010e19644c6814704ae494409c827b198d))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1c03887b110e623b4a8f93e309ae020c224853321be169c2418fcf028a199c00d856d2f6d3f3e02d8603258e01c4b948585028235ca746c51b0a823624746951f08723f3ac2ac0310906324c7db8d891b2614e46c78513303e124c24b84891b1a32446c293eb0c0610e47e788ecb09f1a9c3f28d90b04b0c0c2c5865f3049236628d85250a42362c6c38d8901062362c24c51b060a1ed2bbacd8303a635cc0e79774b07301c40a0579b82b635dabc5c66d1925547e96385411b123a3428a854aa91b14ec038830d2f8a008424b8d90a7f70c64910c0ff2441474618691d0a5c709fc2548d90a40b056c6bb92051af63eec94ad49f1afd481621b85250ca611dc42a80610b2648146bf80eb050635e49f1919b06ea360c6cb8e192f4e35f2902c15b240a35da16bc2db05ae4a527ddc6d91b0243949fd8307294d3e667cc81d70396360c6bb976725c53e66963852500c20bfc03c80bf0f76440442d951f1f76197c6bd957106be52346b9858b1f32163a7ddc07905fe1494a8f8061258e1ee43ca87bb10b601c4c1c8d73291a35ec7dd8144aa3f018496387bb10b601c432998391ae605040a2979b2ade35e2a5bc2ff05295276329949d1af60c24ab8833f0d4e0e446c0549d8ca6197c6c9853d21c14a4e6bf8d910de2364a871c07105e20be4be28d7e93331e54a20407180e235dca8f8c911332360c0f390e31ae52666a8f8c9100e235dc4cc8d8721c635cc24a81e92526363a871c9991b0e1254a5b407180e235eca4e8c9104fa36048718d7f2a4a364a963c0ed01e24b1aa8fd51f1332361c0388d7b09260a046c849999332362c0388d7b00be070c06c80d70a2e61246b981e703c207a40ed8d831aea363c6bb830100ee03c43da8855309e3244bc585831b1a61546c997d308ee0a0421b8d91093e3612c2ad84f21c63242bc5c0711af661246b981e71b060c040e181e11aea01dc4cc8d8b03b635dc078805f0a2e1ed442a80d901ae5e2ac27c9991b16145cc248d7303c235d403b81c300e235ec02f81db1aee03c40f38d8306021ed442a81e91b1e036406b92991b1a160cbc5c479280e194cbc558499332362c28b80711af6017c0e198491b1a613c6bb80f130aa162c6c781eb03ca360c6ba830100ee1ed442a814f30af324494cc4ab0942364494c8d84b0ab26646c5984f1aee03c428b80711af6017c0e198571b06078c6ba807730aa61643da885508f16166c2a89991b16613c6bb98571b0607ac6c786070a2e03c40a78c91309236340388d7b06060bec6c98d7d094211e46c2885510ee152c35b8e8cb0ab613c6bb814f192261246c6807130aa35eac2bc9991b16613c6bb851701e2053c64898491b1a01c46bd83010016615632c985389563642c27c9991b16145c0388d7b293a07640ef81dd192235d46c78d8301da162c47458499332362c28b80711af6161c0a88d77293a07640ee8c911aea360c07688e8933301c46bd98491922613c6c88999309e3644038985184fe35eac27d84909523242c26c48f1b0d612e13e8d7ab09361246c884a52a3d612603882811af5611e0a78d72b08b1adc6be58438d6e3622bf2c0ef01d64b1e6bb8e5d192104ceab38d82821719cc137407180e235cc06280d702163244448801d2b5a09b2085c0711ae6035c8718d931b024b1c1ba958080e3035c099835f00e23244871814f1b2635dc96381d903be08aca08810b1b1e5f943298d870b1e162c29187c710b611e2099c0c501ae09b400e822b1122324487192c71b2501c60388e5d1aee04ccb6fc1512dbd04ce13581331b2200d46bf82851d5e35e2038c0c501ae01c413758418a4a364ac1ec33b1afd60ee3e3983790b660e2963cd79050e0a0c6c892c71afd4a4e6c680c501ae547c6488e5d1aee22440a8801d1ae636049498d7b06ea09b2949cd8d2a3e324472e8d7702a235cc0f08d75018a22440238d7906024a4c13d8d90a527056c64884a31b0a125c2548d871b1603c494950e3a1c6547e6c693e302b6076c6bb50e3a1c660dc6bb50e381ae053c6b98d8121c6547c6bd50e3b076438c6c8814f1ae603a40e1805b03ce360c18281e11aea01dc3dc889703d2363c3bb983d14c960fe225857cb07b197c2498d86b06f438c6c898371b01438e8718d80b077149cc1d8d8f03d24f8a871c0d7050235ec8718d732a3f0dd4a8f583b8a4a146c6c3848d1b15438e0a78d771b0204cc87193e2b073162c23c50e3a1c63644c1bc0d721ca35fc37984a51b15438e06280d70de2438c6bf52c7818a035c33792e9067e50641e392c6b06b32441448d7eb0670b2c19d583186be09b2b4acd8b020e0a0c6bf568b912232429dcc67f1f6d24ce0f38146895b08cc6cb95ad006b03fc184826f11221cf46b98e5d1aee608c6c88035008e01244998d8106de360cb4a8d851b22362c72e8d7701e2017407f84ad092a361c28b84372772214c42a884b2f4e11646be94891d1912b66c58d91095a19fcb4556959cba35dc25394b6aa3f09b40168142a91b0c24a0b82732f3635e2a45c10324cd4c1628a8439097d44ceb248d929cbb3604c188d731cba361ca4e948b1b064c146c8802101fa018c930951f1af224cc14296951afe362c1849133094e4cc46c98d8d1b1e161c3bb8c409cbb52749828d9101fa36049308d79092a0a146bf948d08420ddc72e839cb063) (q (ReplayFast.packedGroup 6 0x584c00802d0cee364400792c72fca362c6bf91ed061212a498083510712324421080e91aed003e33b8d910cd200bc00d8023004e00b40078d7f2f4647b2007c06f1ae6360c33b8d910cde364c334867d00ba19c46c38525039a02f403b87b9086204243e0800f0b0e36342c58d8f005a1a046be8165073e0aa436a8fa900e21bcc2fd86191b1505963388d8700de35cc03b81cd021202f43e085871b1a162c6c7805d0f7210c490a87cf26560f7c0b28d7707fa062c93c46818ce2361c0378d7300ee073408480bd0f82161c6c6858b1b1e01743dc8431242a1f3c96f83a12512062c99583fd24f235da007c30f001e35f46c5982b07c119f63388d871b2614940378d73039a01dc02e80bd021200bc016835f0fa635fcbf2826d1b2e485406d8d7d0f9e0e840b585a727bd19de0b086711b0e01bc011802700e21a3c48b83170cee144c28b867d01b919de037867102c21a3c48b831703ee19dc6b981cd00ee361c02e80bd021200bc00d8023004e00b403880bf22021a042c78d8f0a7a17f42b697b704d9245ec0089170d061c6c0914fbb8a5a362a338c06f1ae619c47dd8d7b1b020d846c1913319220d7c038929d25a635fc985c40f07f14b4e89992b584fa324294ec30b252709f46bf4fbb9f7619c41af802d0cfe19cc8f69292a26719c41af806f1ae600b4899929d1b0544ce7dd8023004e01c424084972ffe364406e8319061644ca94ec3611af609b400797faa49b01bc6b98023004e01c49264fbb805e3eec241524da5a6041c6c1924706c235ea7ddc67106be01bc01680db04ea35ec6b98fbb249a3242338c06f1ae602f408486710a2614e4299852d0a76363c6c48d8b1b26075403d92c70f8216146c68493303d49361408d9109264f8a338c06f1ae6008c7dd8c9127c6053c24684931aee362c6c894770ce25ad27ddce5d092a60a2338c06f1ae6017405e802f1f760c2418583071af6360c6be81d300f219c43da92c71b16123424893e319211f0e3e194409f7701bc6b98023004e01c4726c0dd2f8a040c532cc91112b053c6bb47d386121a0601698308ce31fb494e94408a430d7c13840b38fa610c4401822306c20a4c193928880df02cc0378d93062e35ec00d80c7061a35fc181c27d2d1501be34080b3023235d403b811d023602f41818d7f060e0c246be8d7b112a01bc3f88c910502364429086711b0d14866bd805f0a4a48540748fbb1aed01be44a80b3060635fc1848d7b00be04646ba83071afa1a0403b80bd0a4248543f8806f1921225608c8d7501660c0c6bf830b1b060c1c6be83a1061235ec11180bd11290c0ea4f8d7b1b020dd418148978de21bcca3e8d908d0302cc06d81191aea008c01381c5039e35dc6c18e5d27fe0c54648984b1afd02ce013802300e2225c06e80b31b061a046bd8a651b26527c6bf8d8106e2103cba74a65804e1a046bd889704aa364408e811b285a1b9a44bc8970166360c3408d7b258e07dc6c58d93293e35fc45bd30b1b01225e0598d83112e36041b88e18912f144c06480b31b061a046bd805f023235d403b80bd0f76219410f8d93293e35fcbb3833e843f144c29d853d0a6e361c6c78e4d1b1102ce3408d7b00be04646ba8077017a073c05981f7043e144c29d853d0a6e1eec6c38d8f1b122194726421f81661a046bd811d0236009c10f942d04aa364244ad1b3052d0956038827f050235fcbe28c90843f1b9c05941f78046009c03880df258e03742988d8a816704646ba81cf0d0235ec05e81090046009c0388d93043e037c96380dd1b1614b42978d871b1e197c3bb80b3116e2992059d2c71b1614bc6c7852b1b1216b40599199112a059c2f6818b0bfe07dc8828d76843f364c92681191aea01dc05e81cf0d0235ec02f85210f7621943dc8897043e363c12a865f0cae361c6c88c93091e36242448d8b0b5a55446c242558eee02f4532421f8a4200bc9618d871ed61a046bd865f00be04646ba8077017a073c3dc879500360d7ca2082671afa087ca4f8d791afe09549f945218a4a1484c0d524d80e2493439e8144a49b047408d863d0e411a06ad6924c8cf319e43408720860701c40a240bd85e200b418180bd04d919f66c58107020260d205ed3b91b264ad46c38303017a0424038835f06a25dec32986e30cfa04742b68d730bfa363cc1d858eaef70c0c1789469805a09ba9dcc30305e200b4136830528d2360a95ac303256a04cc181802f060a4ee46c95469aace0c0a95ac30305e24936016826ca24b51a46c45103827a440c32d496b84de19f633b867c898317f46c743039af60bec6be83011b0644941d9896b0606364c03884c11b1e1f5695a856d0bf913066bd82fb1afa0c0c6c986b71b120c046c19125076635d41cf82f51afe01c401382f112d65f14648802327fe35dc9268d8b017a04242d694690faa219426184c1087a4fac6c3848702b63632892cd7b05ea35fc038802705e225ac1808d830046037417d8d7d005a449419a938892d735ec17d8d7d05ea35fc1808d830606364c17880712ef60fec4b583f706a235dc20786b52f5a0e0477e8d72aef70c0c6c985371b1214ec6c3843d0a7a363c17d8d7d0602360c05e8109073e0ecc6ba85ad28d21f5443284c2a49b0c0c6c980710a624932a8fc1d71c320dc46c14fcf83aa0744bbd466780b601a430185930a32) (ReplayFast.packedGroup 6 0x36041af806d1b0619c46c385871b1a003c6ba805d017a01c490a91b304be05946bf840f26ea0fc46be839f24120aac19c416584fa09fc34041338012363c09981f71b2602cc29e97d302c901b63388d8700de35cc2c38d8d006a35ec02e80bd06c207dc6c980b30f6a485442a816508e200d46bd86711b0e01bc6b9805d021209843c5806d30ad05960378d73017a01743da87ed10aa00d46bd867102ca361a0fbc133006a35ec3388d8700de35cc02e80bd0cbe0f7c09bc0091b1e003c6ba8023004e01c403d8d890a6a16f480b4133826635fc06380351af6006c1814133806a35ec3388d8700de35cc02e80bd061a0c1c6c98d7d0cbe01e412d9440806b00246c78035061e35f403c80bd061235fcbf2806f1ae6017418a8d8303a61eec432812301b601c42fe4123801e35d43388d870b4e16f44758d88806b00d43388d8700de35cc084802d28d2194c23c8857220209b41af942f026500d609180091b1e003c6ba86711b0e01bc6b980bd005a161c6c6813704ea364c01a8c91029e35dc30e81f71b1213044774275801e35d4090811f005a25aa01ac00f1aea0484037802f0036008c013802d04da09bcbdb8669006a5da210fc53d24ed07de29a90ee824700246c7806f1ae6008c01380711b164cc42978d7701ba0404c0e400d8046009c03880df258e03742978d8a801300b40048d7b03ee0c54c1880091af607dc18a806f1ae607543388d870b16003c6ba8121023e02f4084802d0b1e1f1c42d81230f8201e403d800d1afa362423d865304ea1ae41bf8720824700b409141f7801235ec0168d8303ee087cbf28d7f0612048e09184c18ca609ba10fcd830ce2361c084806f1ae607dc0ea858b017a1f040598d930eee289a0fbc0091af61f4c6bf97e506be01bc6b981d5005a09c4a09826c801301bc6b9800906c214846c14009843e35fc3388d8703ee364c32f84c100de35cc0ea858b017a042409180090f81148610f8d7f0ce2361c0fb8d930cbe1304038835f26163602260c6711b0e01bc6b98109060e0c2c6be8d8306c21f0c2c744318016360c6c0840f23ed07de10f8d7f00de35cc0ea86711b0e162c0078d75017a0424038830d03ee02cc3e0843106be0d846bb8d83082a040c1f88173042110c610f8d7f061a07dc0378d7303aa19c46c3858b017a04243e0814f1dfa0d8464893fb1b05087e0378d7303aa19c46c3805d017a5f9413e8c911cba35dca4f8d9301661eec0a8885b02d74a646c640b380f201ecc218d7c801f19c46c3806f1ae6017405e8077039a10c46bf84c12fca194c0078d8f0a4660dc3dd400f843e360c2188d7f0166003c6bd86711b0e19dc10f8d83004e10c46bf80b3004601c4bf2867d01ba01bc6b981cd00ee017405e8109242a1f3c3ea835f07f60e7c290816a8fab01dc0078d7b00de35cc0e684311afe5f943388d87017a04243e0858704fa09fc6c68681b0a6324210fc4311afe003c6bd806f1ae60d8410f44318862364c0378d730046009c038830d03ee393433ec4311b2601bc6b981cd00ee19c46c3805d017a144c29b853d0f7636246c7885b0cf913062188d9300de35cc0e680770ce2361c02e80bd1afe5f9434087bb10b6130429b853d1b12363c33ec43d0b1611d2260cd7f00de35cc0078d7b09820d846c1835f01660584017801b0046009c038867d00de35cc03881610862364c6bf80b309820d7c0078d7b06c2360c6c087d51b1e5f940e680bd00ee017434092150f9e042403883fb0d6e0e7c89247d5804e008c017801b281e0fec20496bf0faa0ef2340c06f1ae6003c6bd84c106c2360c1af8d7f016610c46c981610ce2361c017801b0046009c038851d1b121adc33ec3fb2d7e553a260cd7f0166003c6bd86711b0e087c6c184c10cef23cc95a44c19afe087c6c197e50862364c0378d73039a01dc3388d87017a04243e0858b258a363a10fc0b32fca10c46c9800f1af601bc6b981cd00ee19c46c3805d017a008c013807109824854474868110be162c6be8d8f043e037435b8d89087a130c290c5a724c913063388d870046009c03885130a2e03746c58101256902cebf284311b26003c6bd806f1ae607343388d87021201c406d83190626360c6be8361074202cc340816b0a46169c2604431801e35ec0378d73086219dc6bf97e5112e14846488361253a360a33bc43101b619c46c3800f1af6197c0378d73039a04240388307061635f46c18223304e0e841b098250b0e239c2908d8f1b1a1fac96387cf1b1654c40b544318ce2361c0078d7b0cbe01bc6b981090046009c03884310cee037c96397e5024603746c58d7f06c214bc2958d831b02363c6c4840f253e238a33bc00f1af64a540378d73001e35ec2908d8106c2360c2188071261514863388d870a4a01bc6b981cd017a01dc02e87bb10b61ee43ca800f1af6197c0b244318ce2361c292800f1af6197c0378d73039a01dc02e80bd06be048c1efc7b90f761e5442d816584ce004c23b41238ce2361c0378d730212008c013807101be4b1c06e8d8b0a5e14ac6c7932f1b11003e016800f02465f94a9e8d7e824705840078123005a05941878315061235f46c18d7f0a421a020b2c00f28d1048e3388d8700de008c013802d00e2144c29285231b26363c18b827501ba0d44091856d24c9003e016800f062a559c136400f80de))) (q (ReplayFast.packedGroup 6 0x360cbba97a70fda239c1af836122510e0e038949b24950b2e09b80710106491c6bd8d8700ae0b2c6c9830d01ba01946b9984506ff145c09f8c91258e016c6c0840f1b065dd41b097a70fda5102165c517027e3244963805b001201c413c8d791b0210842078d771b0607241f88d7d2f4e1fb4473835f3019099ebb38d8284c3365c8c182ec826f036c19d851301b604fc648805b001201c415582670ee60cfc16782db1afa35e403c822104f235ec6c090e5081e35dc0e08d8301d2072409b82fd0f7247b44018cf705260982133c0db067e4bd46c040b384ce360a02bc37f1af6015c92c8d930cbe361c1818d9100ae49646c9848f092612246c28d8d0ca6324c6c580711d1a17fc30682191aed015e1bf8d7b00ae4ba46c9865f1b0e0c0c6c8813f1922124c037cd8d02b601ba02bc37f1af6194c1818d9100e20ccc1c18d8b0166361c03480571afa01e417d82cb1b1e14e453480dc859712246c284931b1a04fc6488fcf0ccd015e1818d91091201a409f800900e20b2c925805708fa615487f40b386060dfc6bd83831b160aac6c8813f1922145ca4e84151afa0b2c05944159b1e4b1c09f8c9100b601e417d82232ece360c0eb91c88707364405e8d930cbe61321bfc65306063644184957106fe362c980984f094a455a1bfc65306063644a0c8d7d00e20e0c6c9830925620dfc6c3813f19223e64a4e8d8e87070c24974833f078e1b547d5437f861204fc648816b1f750c0e09f8c9105020a1c6bd8d791b020c248c1813721ca35da13ad17304dd099e20a8d76827f04fc329847904ce09d46bf426788f2099c6c983031b220084031807106fe362c29880dd062e61421bfc3032f3104fe1818d9107060dfc6c383031b2204fc6bd865904ea09fc6bf427586fe361c1338d93060636440108e5d1aee018c038800f061a09d46c580dd1b124b1c28b853d087a363c23b860710aa21dc2a593eb08f70124448413f86fe361c1338d9306063644010806300e20c5cbd2847901ba14c46c5813f0dee60f223cc3031b220e0e07f810130410dfe1338d93291a35fc181946f1b21099e1818d9104ce19546c38491305d099e1818d91070635ecc16837f1b16099c6c38525093a361421b847710b21e541c18d7b08f20404a968d7f07e235f43f88d811ae60d846c1830b244111e608083031b22510413f827b1afa10c66bf8d7907e30c1cc194383870606741338d870a4a0dfc6c5849d1b0a10dc23b885b00c239746bb94191afa0bfc21898230f765f946bf941707e110c61818d912ae255acb8f438384ce361c29283031b220dfc6c5849d1b0a10dc23b885500c21b640108e5d1aee018c00480710d0e10c4023822b006618fc34183830e7a35cc8c18d97230a071c6bf8d7d1b065f94bd344318db20c0c13386871b220fc4256964887e30c0c6c8837f1b1612746bc82671b0e14946c2843708ee214c8d981011afa5c7c110830907bf0cec15594b684cf099c2968d8b06ff0c0cc0f4267860636441338d7f04fe0a146bd8d7906fb08ac75742678606364401090e31cba35dc031807101fe492cbe292471afa0c2c6bd807904461fc46c1805f1ae6072424883611b16099c96387ed30910c0e72e8d7700da5b7c6b942758a6e0c34be24261830235d212fc517252d096e6c985371b1214f46c7807b00c24b1c289822b046635e46be82f304b61ee440193c484b74bbc0ea81d706f905ae0b5853b1b26607c085d855021505ae0b58071256107de038853903ee0c240b592b083ef14e46bf848300625e94b8d416baae205960818d77026f36041ba9846816302c4ab5837527c504ce6be81c92f4d02f66c881330202324405e8d7f0a62612c063866f0dcd04ce6c880bd1afe14c403881231af609f49718c9082470c5c33792b0817b36442548c91094a36346c095252f3502ce13c8d7880df5d0c6bb406d801260e201ac6d505dd003e08391d0801b3244006800f1afe019c6bd8d8101a6030c13c8d7906760b6ca8e400d806a01c4006830d24b900d604180211b12364428e984c801f019cc25400d9afe32442898071001a17ec03890be801b0c5cc254009805e19c46c3800f1aea002428985230a3a145c6c78d891b1616f426a85532a91002e6c593db02022992004c06d1b2600d46bd80091b1e008c013800b1aee39747fb92931921002e005806d1b2602cc0048d8f001a00d46bd86711b0e01bc6b9805d017a071c0a787b51922054442a816a80db01bc6b9801b024635fc0368d77029e4454648406d801600246c781231afe01b40378d73006a35ec00680bd0ce2361c32f8430824700d4058d49f1af5002e03680351af619c46c3806f1ae602f405881231b26197c0058d8306164a52058c0db00da00d46bd80091b1e19c46c3806f1ae6042405892c72fca362c6bf924d061a0c1c09e8d931afa1f1432f8998824701b401a8d7b00de35cc05e810906320c4c6c18d7d03a60d8492b406d806a35ec0048d8f0ce2361c0378d7300e2161c6c6806d258e5f940068d8b1afe036c30c924d061a0c1c2fa8d931afa197ca209503024501b63388d8700de35cc2c38d8d006a35ec0048d8f0046009c03681c703a635dc6c18e5d0c3a3244099827d1afe4fe420a947a8267036c93b406d806a35ec0368d8302660c2c18c8d7f293e364a099c13700de35cc01a8d7b0266) (q (ReplayFast.packedGroup 6 0x5dc1fd873d1b8d362618c81eb1b0e14f41fb81770bf9329e0a78151194d361e0de901529a136160f583190a7a4b449ea807f202a4b6a389c6370e661c4a6c1c3472a1d36062b284cd27a615f26abc66f14b535566ab84df1aa935fe4bd8ef89afb02146ca8eb9056e3b4a6bdc0e7006e4ccc91d4d79818e4b9a6bbc0f7015535d63c293569ae7437c2578d718a56135267bc51f27b133c606c940a996f06f402581ba9923014402681be842f0304065821694d31b54af94a658226060a506c04b2c29266608981d9030525ae07b89558096029a3e4c12b02be1f24a224937967a2d2a48bc6c105da14dca39490faf96319a479c5f12f7523ae36994f891cf00c415483132a8d1fae12587eb06b9238e322825491b323644718cef04f23d6a471c28304ee33b246ccf4919d609f47a24799a4a214943cc48b78d3e1b2c36d95592ae5225e36a82a107860bb244ac5470df12196453881321a6192a42bc709219d20de0f892a08fe3174c3b647ed879606ea3f5d44b0c991f5619497b08fa71b1c9af47c5ae2e1bea3e1d51b076d1f06017801f02611e56596854716211e2e041853527ed02c60588e011bae0ab46fb46e18aa61442340c6c90d8e304a33ecc310bb6312a33bc1d926a119c60f290bc8cd30d34bf546679d0e199c71c8159199d199e0a9814d196d18fe38b871f071117d6bd286bc8b1f3c446b8814b1d3514863c283c92725130639d84ada9020e2223cc6c70d2218dc37c89a70c9110c64878cf0882b0d14c0743dfa1f25a82165c3c505950e0e1b2858511750dfe09c859928410dde36a94a705ce1b6450643038af212642be42d788fe114a165d3812eb637fcb67426783d617ea12dc6d505421b0212ac4cd25e507de06196d5020a26c4286416b8ede1424287816581f6029209fc09f08d6143a09bc6d72f2904ce38e8715070d048e28c81d70f61042e18c93fc817b044c4aa40b3879210ba058c0b1204e0ac47e140b1856e0abc7d9407183c65fa2037c0f125fd01b637385370d81015e03e83c5013e5b1a006c4c700171b4c9964009801204fc648800b1af60bd418082fb04f235fc6c18d7d1af2360420797a8801700240368d8305ee002c6bf4009801200346c380570192031c060806f1af601c428d85151b2636242248255256e3642038c057027e32446c58107252501be02b813f192201bc6bc9695001a361c09f8c910a32146c6c78d930cfe07da006c13f0a2e14942918d8b1b2600346c7406f8456015c063813f192209bc0378d7f05123644a3f866f3082361a037c057018e01c408388d91b16364c28b867f1b0d0026004806f1af601b6ab3806d1ae6015c09f8c91230a35e414180b0801301b46b98057027e324400480b0801704fc648805700da002c6b94009827e3244c25800900ae031cac080b31af100266c1806f001235ea059c13f2d1900260368d7300ae04fc6488009016335fc005c1031129002600480791afa01b46b98057027e324405e813f19220a246c880b3283100260368d7303a6015c06f80c7027e324402d87b510aa002c05880091afe361414482831b2235e4a3f94111b0e194c12f400b80da35cc0058056817b4f6c44a4009827e324402b80c3018200240588d7f1b020dac1bb945104564f2a058c057027e0594648406f80da35cc02b813f1922053c6bb81032525015e02b806f1af604fc95a406f80ae01bc18b8d932e2601bc18b8d9300ae04fc64882831af20a246c88d81091e129424d8d871b1a361490280b080df019c02b97e5027e324402d807100de362c8cf8d8900f6042c6c3851d087a0a2414180bd1af236046c99411233656041ba82f90ca6360c6b981d3234d042e0378d8b00ce01c429680dd0042123c6c8406f80ae0c6c03796b51b2101be02b806f016719bcb8d406f80de361c02b831b00e25da4137825b256101be339810a80af04fc6488d7f0606364403780b31b16015c6bd83090ce605aa02bc0b31b1635fc037806900e204dc02b851b0a2a364c6c4830d0106037202bc267026e048c6be82fb00f204fc6488d810166362c9638d7f00de01a402b805b00e21ed43f6944106be04cc6c9830d24b2037449b840f1ab104ce6bf8057024635f417d80b31b164b1c09f8c9100b6099c03c87b50fda51043dc88030f7620dc111813306161b8414b83d91b05099e6c08d7f25b25dd209bc1231afa088c17d813f192236040598d8b258e35fc037805b01b6144c29c853b1b1e364c099951f03aa35ca099c0790f72200c1ef4123827e324413c8430816735fc1818d91091e01be1818d910166048c09f8c91094a01ba091c4791b0e0c0c6c880b30936361421b80bd1b26149402b813f1922016c23b8855116e048c19f8d831aee0c1c0748132824702cc09f8c9100e209e419c82d71af102ce09b8d8700ae01c46c582cb1b12048c6be80812496491c6bd838300ca35cc09f8c91016623bc18082668167071c0e980b28247361c02b813f1922362c1658d89247621643ca8415024635ec17d944106fe23bc1af8e191ae5048e14882cb026e0c0c6c880712646048c3614415859636246c38d8b082a11e68f98d7a882b015c09f8c912476214c8d9822305f623bc92c8d932eea52dc185922e8597361c6c58517027e3244963813700b600240388083248e35ec16583831afa0cfc92c830b1b26) (ReplayFast.packedGroup 6 0x403e39083b5201d565635d86c10626403aab3cfb50eae3efa6dcd7850ae6455252fc4df119525164a28a5e95872b3456185e315b936ae03f959e928b25140c9818d1b551e467ca860d21491166274803f086e097c3c884588cd316f433447c380ea01ec6dc45b98b7214d422746698cd21f0c85e55639efe381c0c78f3a9c331a8c70c555982c65c9a991c3c3076d469e3949322811f145426f854b23ea023a849c07900ea01ec6f8508d8b3e15fa845d0b10af941462c3858520a120c6418858b0b0a422a418d08d0b0e424a292c0610a4a469a1f0c1cf07c20e8441887cf02d13ba62c18ee89e0315b42b580329aff0cbc880497b92f635fc6d084e91e01555e36b86e0aa9f40ec2c38ed8aa7b18cc0ef862aaa634f0c7d947138496588438954c18eca172ca60552d84b614dc7725525809a095aa8fd0b50e4154762cc8c96aa371d8c3b38bcca9fb088c17d8294a2e703248b94e9d9d3a07140e68ea69d3b53f474e55178daa191414f86bc9f27054c7c94f6182a63d828e1c3c3054248fa3e1c7c3077d31de0408c76955301dc8e14a9b83c60ec467e4a8995122a6c55454778c6e092ca3b550fac863182a81c3c1076d53e6915838ea75b1d8c9d64f8da9f23e3430196d8a7db018c02293eca9f31814b6c498fa112263c8044d139a260022a68cc6f0d2231b2a66d79d3005531606784d10b8a171c968871b0d8552de03c82f30f6937be03c80751bdd479e8f3828e888f111cad04ef38b06161477953878a1a4e1c28454a5a94a308c3688b32a94b1b3c3668b10a93f092c66e86952cf9360e125869f1b05527636488e4a8fb0f2ca3e8adea91b1334005547f8ad204c2a3ec3cb07862a9c1e38ab519ba204c41d832f24062b92a3bc6950c9908960b08224a8e71b343b6881b19b951be34f8d92a8d30a7c322823ca8bf2ad40fe8adaa8af209c44383a50e2222e289dd13b27295146be89300a8830cbcb22542f8e565452a16c5470dfd50861e891f0a8273f2c820827720094ee607393b8844b089420152d9810a4b62a07c53709a9502eae9944503da204431790b92e954ff66cd8157195547c620191f123bd4fee36486c718494fde137941906120b929f5c02702614f8e1188256a7b71b1c3648b9ca7b31b1c6c94e498c5e076c72453c38dca4cb255bc1632d22454a544ca8915372a6c55b83d915154ee626f85151539392672482110c5d4e6e1e8876311ca23d48e087072fad4e4e5df85d1154d4e1634e8a5495370f441e78a9aa6eb1b6c44a536d83f25f0a72fce5f148a3aca746c71d1d194d46bd2838e86031ae439042fd86020bf47f4436986d20fca9a3c23f2b294cfe0c697c2a6674e6c9e14933823624ca4b7d55712de18b2998c55f0bc61632997c3d90ef94cae1ec88baa6471cac3928b6ca6432dac39b8b88a6175f2c62d52ff8d965bd297dc72f2c694bbe2649680a5d30f24b5851718d8e45c2973c6a128ad4b8e0ef92fa8ea314cc3a852df879256ca96cc5d1267d428613e90a08a3b1474a6652d389b24c12963c78529894a5e28b92c8a37f076c8df524980fa4922831c64120c5267e295899e9dff00ac94b496b836225aa4ccc1a71331140e03a8efe831307840c440fb81f6140a7d8c5351f614ad61e296c6a5631ce4ad552a18d9e5c6294fc6cf268d4a7636796a2a533166cb614cf5829a33d294bc0192db54a562e79384a5270d3cb375289888260fa639c6bb0d8214ec639527987825b2292ec0f7266d45560289154a4b304c40299348a4af147c26c86072aa25d04476441783c64f52205c40b082e1dd2928c7172ac549362d087810c5548ee097812d2aa548be18a8272a443166c44f916aa2eb183c8ba85aea4130c6c2a086fea40b0f3c89251f3865e5a7a8f0c3cd287147467fa816126f5472636b83b52c0a5afa4fec5db13f944ce09c9132a3374784a8b51858db622fa8c1c4b7254612d24a4c6a5129145fe2d19160a2e703142fd480183be2002899c3d90696240a894c1f9129d2256364889491531b6c45494aaa24b0d2ca1c51018e5e0f4490194a5228929ce2d0857892271e141e48a730a411d0e4898742a1df17340b19704a1cb0494b9050e38db60fd2869c1f12f85431e3659598a04f1b5c9b750178d96211a7e7c6cb2dc13f1612794989f7702242e990c7059122de19488b69f671b0435d8fab86261b9a45fc8bf0df13e6636d84789e2306cc20e82149b2b01e48e44d7d9afa36546cc4efd8206086277cc32f1076480a769c13906cd1f2609c87c89d970a9c11e4eb98ba25a4a536d62f14d93ac6b1793ee9d37092cb178e349d1b0e241c5831504e93a1e7ae8ec9029e345a72ed5a9114939362ea937a9c330cbc8224e018e5647aa6e3c5cf0a8e5db26c9c24b1b19115e01f84571d6202326c6c8710eda22ac40d8d8c9b231b3c1278d8f914e204c6c6d4e50c95362e31a870328be1af26c4c2550e3629723ccc0610f31361e09986849b0b0f443be49879f363f141b08ebc8b770c640f58d870a7a36342dd8d85063207ac6c38d89079214f41f1936d04ce1e14962873d26421c841b48433020e3d8a3bfd17f0efd16ee0f5853d0bf64b146c48785063207ac6c383c901863b2c36a8987063207ac6c38d8b0a7a17f40f583190b7605dca16836907f536362fe817707f5362e962806900ce07ac18c853d0bfa)))) (q (q (ReplayFast.packedGroup 6 0x589c84d501f8796407a937d26f05cd55560f196caaaa707cc83d5541ac3a364a6dcc20f0c65005e00b8db8a117005c8454c77802e31da6d5c0171b553c0600b8f00a2ab005c8aa5279802e49e2a62c0172989533600b94cc98e7005c639523b802e48ea20bc017082d244e00b8912a393005c8e4478b802e1e2aa83c0172aa5015e00b8056a33f005c8cf53cb802e4f2a4d8c0171361003e00b800e8217005c08554fd802e58a2a77c0172f6d537e00b95cc8bf3005c2fc4a15802e2852a6bc0172dad534e00b98189fef005c7fb52b5802e4ad2a64c0172f71409600b9024a5ab005c96a54c3802e5e5aa4dc0172f394e9e00b93a6a923005caf25407802e5afa9ffc0172d914ff600b969aa4d3005c93453f9802e58029ecc0172aa9492e00b924aa7ab005c9fc5381802e4f529bbc01727fd4cee00b933aa5a3005c9bb52c5802e4b42935c01724d5037600b80dca17f005c85f4033802e00ca858c01721614a1e0fc94f2a4e307c42035247994e3b928fcc1f10256530a8d8c69f27b125ce00b80a31e5253dcb4e8973037d45ae2008291063631d2881c6d72be543561258637068a58ccae350918792289280fc6d701460bb277ac6c726b539d61e195a89ccb0a84b2f825a9ad31ae41de4d5d802e0f140bb971109a65b226aac04b0af935062b283c502ee5c446a086b10775350600b83c502ee5d6ca3584d30c4632dcb644d3b9a760ecc52e4d3b8da6133412a86bf0c7a4b12671c4ef190a1c6c6714d298a7a17ea691d01f22b5345646092fe99c7133412a8d5d0b89281600b8f01140a00ca670cca70e4132d61aa8130994f005c9434ca1865e1f1223cc54708f1286e36a936e9433481cb8792fe93c31ab43ba47ad8b2a446a158c01718f64e0414e8f0085275fb40e042638eca43520c2c1d9034e084209ac01700fa00cc858975281ab25ac0d88131022e457a068c3b30309019e01e82b10442022c3d6829280cb040cac6406384d65d1a02cc107248d0096bd581408047355465040179dea018c09a802500b2005c01180650262083471b849b2692541c9634065826a3bd42bf915b004a018c06a80d1093617f49264063804a3bd402c87830eb21c5c09a949100ce01940318023002e15dc2bc81310792578c1068e3713be58bc94880bb194e098a4bec691143124e634e93c8925f41b4802865f2105242e3668ef68f8f1e141e491b08f7f1754963432d89b216ba128cfe31ad209e480e4025804a04d2069c2650d325502061c6d50d7900960338063004a005c3df87c704a2034c061833b13be0cb44f08938865b0cb40338063004a005c12880d301860cec4ef868f12fa242c9e4892e92fb0494012801704a2034c061833b00b208342cf897c865b019c0318025002e094406980c30676277c19689e180b208343c280d501a2167c96386330bfa126c9a4432d804a005c1288023121604c4122832c92fb019c03188d900ca449c0ff8e5b04ee534a4b1c3c72769256e1cc859f08611efe3df87c78daa441c02c47bf81a6030c19d818b0046005c01282510262256c095832d80ce018c190ce61196209f473241cd9cea32d413c8e6480b32784b1091f900b104f62ea916a80b3524402c8063027a3434b02949b1a7504f609e827d2936592209ec05901a6019ca6b8fa523ee58147f9405981a64244a4891f700b2592413e8283299101660699091292247dc033806500c601646668069999209dc663405981a64244068949127fa47dc06182110362069c0c5813512fa01a4033806300b204f468a8d1b19c2326ca64832d064201dc0e692710f4a1ec428b8d230c4253ba09ec0d321220344a4893fd23ee030c10881b1034e58844f0806900c6537c13b8d3519c6161c09e835f04ca0e6c3528a1a827b043c0e6806300d234d409e91030f7e1f1c4a691b310b6501c6a086b712c653f469454df81a64244a4891f712fa018c1978d00a7fb034c032806329a659f48fb93fd04ee537ab3ec15902a609e471853fd80ca018ca6d509180ca018c012967d266a4ff4848567da936019c03280632cdf2364893815b02a207fc13b8cc89edb33bc75481531ed95926033964902a63efc13c8ff2ac93019c0328ebb2c8b09e4763564392c637540a98d7cac6b448c2d09314ac5f019c0318dc19b823d6467c82791ec95886033806301a6030c19f949113bd54261e29508a12f043c84b56158b4e135284bc5a702cd348e034806700c6348c2918d1aa12301940318d9b198a05346575013a12e404c32c9090ac0b019c031828304ee3482ab4c8a71026539471a4ef78eca605a418c8311ded466e2ca919aa85f0d14a1747eb8c6e1faa84dc3cb01461b5c1774ee18b163b8280fc61d29453bd62cf8134938f271c7e34a358e721d724f3d569146a19824f0c0d30186019c0318017004a0cfc12b949492fb034c0618017004a0cfc12b897d00ce018ca4a49c78cbe3f424bec9e7026a25f44e3839c93b70a0c69049d590623bd24e3c0d501a601a4033806522da16944ed86e70e5a1b6c4e3909b1e1a407c2c5865913a925f606a80d300d201944e3961513c245b4b0289db0dce160c2c2897cac2b16644e35605938e45b44ed86990e5e275645489d4aba718dc3488648ab670824bb955ad854e0ef2ad5c0532df956a6150890707761c741a681eb23723b92acfc5652169) (q (ReplayFast.packedGroup 6 0x5eca4a2c94519293916a70827929a932ce72f8155029e3912658ccb104ee32ca522c31521e126365228cd8928b251413c898c9f77091c7dd434b87b20d2cb3e54eda9020e129e7c6d30a1d28d63c18a34a3db40140a98ec89fe73fcc32b865920e53fce7ff865520153e9603686bc899f133c35d431386260aa27c8cf0b21c201b432190fe9e171af435f8083194d35ae7c88d6b029e3c2a686d1ed279e10ba4edc9db29da343413e8fbe93b73fcc4ed8fa4b06b031c06b8212a46b48d41094e478a5e18ba27ece47017613f2c19cc3f18a6178c63644538e3a114ac18c13916f560be082855ab05b176c42b582ba4ca18b2c14c5cf0b96174c5665827a5a232dac12cb9d0ba62a92b4ac76b240e0c9c1229694957717342e58aba95b32b642e68c4aaa0f4f1ca8394eea6ab1ca42ca9354a67f5f9c99f9152b047324c2845821952617345b756a5ad725a92a14c08100fa50a2a90c1252a41607e2e791ea93e350d44f8581d9892173456b581b8f0e4362700c5d31c01606664984aeaff70f0c1a9829d077a327c53251938b7a07948c957c78496588a582c1f316095cee018827096030ca458056c5a136019480f55fb8c1653caadbc27d206d4096a7b9025026d4826904909aab67050c0a2811b2f8d2ae6bfd8ab8a9fb60640f895fb17e105e601381789b0f0c246c342b193460ac29a5c3c72b654c863949320a6631cbc99848578e5a215a3b4c7010ed144762ca911ca59703c496552e381e24d2a89ac7852269018e320806281a3078c0684e65878639928e4c10525c51f0e03b87c292670dec49951758ace5cea48bc5c922e90e0e39783828983245c35e41f78722130204cc09903ed10162e88404875b0eb48e454df80fa53f2449c1d1112522a636395b690af1a7c45447698ed2215a20ac72b082935ee26f8d7a80df072c0374d279a4e537aae2c6d52b894b2e28b92caa697072c9a5543d8ece50f2a6bd6c529ad606655881fd15ad598eb3c9662abdf4b440dd4addabde17242e68adcb02f17242e88aceb01f0f64892580da4960edac01c59f0732244ab9ec59b2e79600661285d315c15d4e0629752af531754bd457ff8ede1dc4173434185b20d02bd4d58309324b1abd1c14323c615a42bc50ef8abe178c877484faf52174cbd14015802a213c22d57fb8b922aeabf6cb5f0ba62a52bf5c7290e562d9abf4cee702a6350abf2c1e323715f4e2328510ab0f1a1cac38685090a5d62ae1c46900a215fa9ffc131006611848455143abee543a78ac17300652d4e0be8b530b8a1c7c6ff4b5382fa171a0bcc3c3005e006ca6b93ff053205e406e4b45968a2d4a697c48d08a526366979143131a3c5233ec67d0bb2570abdccb130b9e2cba5d1cbc10b9e2e8a546ca8d0ba2174c5ae569387825a4a546ca8d0b9e2a4abdbc59f22c159762e9965caedb5db41735727ae4e456abd6d2650c615eae1cc8520ac7b58f462a4b5b8ba617345ad57a9959e172c55e57a38b9a304abcecbbb0b9e2e72bcdc7250ef5490689a92412ff105ee780817b0b8d5e66026805103815e5e06b80248deb174437a47a38b9e1e8c97d50d78f0a435abcad1fb0c6615648d1577b81b6120a209c0c701b6156a204c409082517d6a0c85f4aeeb07c4559577383c649fabb6d61b05d55da62eb8c64adbb5b742fd5767861243c2350c4612985185636686148c7f1a84bb342758c7e09d2a87d50f18915d9e34d8c6aaea7080c1e481712e9732dc0549014ae8f135401882a8ae8708ec35f57278aca4f4ab90c71b0b815c7e5708b3501123092b8dc5650e415c6685894eeae2f11a425b80450afd5c4e18d96e0ae1f0fb41f780dca4d3484c93457058bf607942e356fd8e3648ec2bc56f59dd6053c6a356e185ce54941755213a42615e2b6fc7250b92176488d56db8b32166c61d4db9a17e36e406e56d78226061ab6ac5e329c5575e1a683e32bae587ab67c71f29364e0e2349382956f157c55b4fbb8da23eea55bc5cd156d5b2e365962a9b0f1cf46c352598b3e456c92c863d2f09361e185830d1b0d4d8e8eb936324055b263648ef6ad8f167cb63846126915b1e2cf85652d6a4a4c09794c2ad8752041c756bf84d65fd2b5ac5650afa11a4b58c4612d4718f4a77569b825a00ca37ac5db0de9185e364861693270bdc09146f593261bd443451798ec645e24c5c11107151bd637a86e913150fae1f580dca177176c2ca90ba8bd30f0c2f44d419a824df2b4ac19705911efe10687850e4a1efc31983cd0a82597c18d8a4ead274b54a6b569185420eea691cd2326f9515e1ec980b0bb2058ca2b88f6ad1b134c35d568b87965a0605181bca3a304e41a583d92d0250e245dc3d9217247048e888ba920704e44815681903e262441391d18baa4742a5fc5d9297d59f609c85e31311597e3c2820d0165244e1068e2d12264b1a3dfc7bf2a19592637186e501b958ce17590f72a491f2e3e585b48f9307cc2cb87c8ac5f04aca825191a3224962b14c02507091996337866527c9589e06480d9042158862bf81c1009e4d9ab02c16f29a558068ad85790ad20a4aaf2c1ff1eab57947aa81531d4957960ff8ceaa63f4c7c2164ca58c6e3a6a011c023194a13642748ca285270a4c0df55cda75e18caae3c5d7228d56a62669710a4134824a7b4e099c1200dc0709238a23b172488e558d9e52) (ReplayFast.packedGroup 6 0x4e8c45d8455186a2ddc09396b518ba5764b5395a103ae179c2a484db07b61e4c23885610c7610fa85dcc090e4a176c85d86eb223538eec3f8e3aa9f74d8496f80aa8b6716542d952df8daa550c44b92df00fa02746bb92d52a5a1c746538173120d4d8663893610fa61c94b2b959930fe166c36493db30222af2677c2a12b8a627c677801b003e4e8c9e4871d310e241a9b0cc7101561f4c9b053c984b654b426a53618e4a1d8cb2b91eb30fe627c67793a32bee543457394faa3c337fc2fd4e018d4e12c26bbc2a11cca35442f485372c0931c6bb080aa95cf0f34520c6d90bd11da62a0970881571da405547bf824a11548464769ac7a4d7a055c7691c962cd412280ab18c2595452040ab8ed2392c59a80ab0d46167c89a85410652293c37f87070f7e2302055c769166a0914725980101563184520d3610b2a3102055c76930025c7c5708b35048a392c35180ab18e258ba3dfc8132d5102ae52095611aee4e5c05593a331551da63b486a323be235440988070e4a1d8c57391e12c7a3804b1e859f0f7d380612297af23d63804bce51e18ed22b9c35191df11aa204c40387250ec658f48f582452f5e6094700d2cd05223f3a573c6a3161e3804587859f2c7a1efcc5f47698d461da2543cabd2d3230223b4ca8723c22b9c725824b27921da4bdc8d8c95cf2a1c8f091df11aa204c57392ab8ec655028f0d2ab23be235440991e1312a2c3a8f0d1df11aa204c39287631c021b44c0f94eb2c462dda700cb290b9e62e2449c52711252c4e194942c95eb512c4924a87a3c21d04b1b98030496392c9e48769150e2bd47008b12ac6f4784955cb8331362cd28f0c741300647849559636a3c3477c46a881323c22b9c9af51e1a3be234c40e87850e822bbc58783452c7a62fc1e4820d07322c648f0842cb17f26dc54158bd89ca03b422b58bb86520b22c5cd63d2b316256b508b5eac6f6254b1b86c51ae958de8ef88d510265664bf694472c6d2b9ebe38ae6b16f488c915862ead870d34b6183b8811f039c0474e479c8e18cabc4c5fb04ce5e22c5ac0250711208e06d8822b16709ac1c750bf8b3e42fa746c71b1d1962b6966961f283262b2c58c579242657c2c57c01b025e0a4aba5c20d07925d2ac56d5d5070962ae3c297acaf075e0c9158384b15309a47d2585f893e617ac53c6c923d5629615394c8b147126c24f862ab1431b24a164d499f963524141904089830f0c15084c0b13f57140278896b13b079406e589b848a46eac4cc4cd11d63eccbb58531270d625e04b809d2c925a32b7cd4192df12b9e36686cf15cd62568ef88d30e4a1d8cc4a963d23d56256427982511765fb2b4cc5972d31624e78e911520a562466858d0f0c0e33aa3a1c7290e85623ea4885108adf329c060856eb11b0304066856e937b19bc4de54bba9761c82c45d49109695a5e040807d01820334b4b54bb847a42c2762cec5297562268c6926305d53b6e20993009a6b01248748eda9a373e7c68d82771a6961f6197987cb10b131c06e57319926621215fd731057d0b0e19482c2b10f327c0c158859f6e1afac41cc912dcd6206ab880b2868301341a0587f8d923062c3ec329161561ee36486c717a561e634f8bc4b0ef61dc56985cb157d61de2e985cd182942fe85f8632b03b1c6c35d4ec58b36166458b4d119eb23b140a78d10b02f605cc0e56ef85265bbcb7f586f8d8e61bac34c2a130d1617656f85d118bd05ae3b7816b300e6172c3acae30ba6309aa5acbcb18d95286a5094b4b0db11a49d14ea98d7a1afc32184d49ca7241c0d6889699df57140258896941b255450680c930910e5e1cb8e5319de052c7544e639a26398aa76d4ed0771392e725986c91cf329c4738032ad1b3c2c0408ca72d1a00cac29c1fd30a547a635191e88e4f1ca43938c3c8cc718dc33158738a7a3ecac0cd8190a1161c636386cb15f161be3658b28addf013cb77585383e22a02717c6cb0d8e2c1a692c6cd0ed92cf659e8d251c5d224e0878892ae4b5c945f3545fb0a6517ac36cc250da22cd2c35c7630eca316ac34c3bd30ca2992c33c3b707f261961db81e30779618e3c392d1037933460aa8cd0997f02840194cb38d961b1c599498d9966263465f5861813a0a4ac2fc49b0c651aa632286a8b0bb5154019585ba7423dac9bd46a9994e1aa40408f0ab083268c78085c2addf0a4c05480c5217957e60bb856b09a6171a806c0db2bf1370e32b86552019114e38f845291cf239cc1f4b3d97822fdc1e78b7c8d53329c35a86a9019a610249bcdc3126e0f6459e8b8cacfb1d8cb77467d8cfa59f2c2cc44908fa3ecaacbd59705cd5346347875e86271b4c97983130d7518fe31f94d0afd35fa482f58578aa661563698510b0a707cc0f88bf4b0a31b243638c2294ef165c53b584f98de318c2ed8c42b09b1e043ae4c118ba23042c25c66f0d79612624184aea1fb1d8c87e520fa41e3152c23d6490d0d611620984aeb08714cc36158398be660e28c2c72d230961063218f0b21fe1b9ac1fc4cb25e560f629a86beb0771ac41de56f7adee170ac1cc90f20fd60de2139014af671d9c5e3563d8d961b243638b0eaa1f543c33e86912bee58f233ec67d18b2175c622550facfa1a44a87567d8cfa3192985c6c51f49243ebe5890f2616175c62354d58bae303a72fd057203609dc7ef4c958112))) (q (ReplayFast.packedGroup 6 0x51da235d755298611ac097857eaa3b0d3448247338e661b6ca8e50ab897242aa8dbd1b728ed54762ed967caa2b08e4acb550b878661a2277c4ef11d6095452e917303ca31da55cd829157132063b18c81049e2cea9fad3f51fb954162b296f6a9f71b4c27784cd231d537e7269144a98b319c2e78c2a98230d341f192cd2c3e05bc0b996d328321cf431e98b482cb13348908ed7062600740b24ab995722aec608547f898e5d0a988d62d02224c42085cf0b0d8214dc085542d853e423a4fdc70313f54f0e14e9316a7531b1c37f5379813a62ba458c0a108ce555a2ccc8b111ee1662350c6a114294d868af947f14394c1e42495c0a5df0f1436995a508c614a2973c7712d75118e36984630996142296cc813104e26da8f8c09f2b4d1b8623286e0a3ab05cc1de518fb0e61aea894c4cb00654466369981aa1f7038422b50e581460f2c36996c5203e426c79481bd05360a7c9808113067e1434a29851096a705cc7854abd878a2d4c38d8abca11f5dc42b050118aaa45a2739c68d09261a1270ec8472ce643ea6bbd18f085935768c392e888ff11fcc2c4d29825e5c8a691d0b119c134765419154990b35dc8e14c71aa8e4f44153803296a71334bad4b0f8da64f4435d82a531092af626688eb190a2d4c6944a83806256ea540d75f25a9260e1e68982936f454c8728fee8a5314a495a498382ee357409795ab27451ffe69181772bf25c44097940730751f6624d84a50aed1ee612980aa8f371334b93478f9bca197c70e46dfa11e197c8084383a2c2167c1c146dd8d9e093c86445e7912e3eec05094068a870a84c334529854e535a0bdc63d0da6105425d84cd25de4f0c0058255053e00cc0bd964929224ea2229c47f08a513d614c80dc897702842338ed688df1b644b84415899a096c732871b09e90ddec1085d106ed0e0e26686d30aca11949bf8a5d03ca5b721bfc37f0b921734540437f963e174453f43778b922a4214bc5db1581090e25c8c82825304a43e98c25052e1a8c05587d302522f4c55e8243183207e4b2b87252b325084adf86c5173a0d343ec8327161d0a5e05587d302522f4c55e824318322d7c61281f91ce644a49bc81250bb2164c8ad8c1284871f4c1219801052e090c3e980ab02522f4c55e86a323be4644c1288df1086235440391192d2a2c3a14bc7d3048602ac0948bd316be0dfc604424382521f4c61280ab0fa604a45e98abd2cee2d7c351959923be46441bb8b9c82531f4c1c19801136e1f4c1c181290d46174c56287290e8a237c42188db0f3a2354403892d12621b248f8839f22322a0c19590af25fe481c3cd84eb0a92150c36f81c905924dc43dc824310060a5a1c1c7d30d461b241c1812b1a390e0e351959915c109361a98c7082534b6409481f5082a1f4c5c141f58fa63102094d2d90ba61f4c4db86c90ec654ec47292e702520d141e991d4825302ac3e986c90ba654ec3b18869103e23dc41d876d105e211c897933f070604a44078871130a260c6778aef01120cacb65833726e20b240e481f507aa088414b824d0ffe46cc3c79215097611bc2a186dd0bce14a21c1d33316860d141c152e78ec621a447b883b2b322d9cba286f12bc14b663e989b7152a2b1496c837fb0020d141e9837ea5b31f4c54a8345158a1b2457087632a760f4c8ea88e4936f1a8c05587d315621b244db8bfca5572ac45a89241882a2f7a1bbc3772c7947c646990b911aa209c5628aa52fce5b54a7181611c9a2b3a8ead0b9103a0e0a8c8c8d511be204c4138843267d45763b197b2a2330d347dd47d983f20f0c39291df23e256fc46a83cd06361f64a4182ef02c24b6285dc6a30d8e4aaa1bbc34d112e571448389052a860ddc00d81e3030654b42f784d12e413eee482915d2a853e36095951c9d9709dc88c4e3b869a5c6a6c1c763108d2b5e56b944716ed34ee1948fba8cc34ca499b84ae8b3352ac2c18660882b166420a4d1daa0a1c04385951499c7167c3c2841103d618ccc2f85512a1531c63228eca957360a455c417b803605ea4b9c3cb12e52aee2e48aba9487190cc1f46f58e5e1bd2502c6c92d6d199639e866493fb1d9498349a38e5e27f24bec6c712f925be3b996208f9717343e54135809604d215dc76b057505ee065817a8f270ff4bba463b8f0a490206ac04b01a915864d18a0489eb34ec67144db8d8e360a238c0c9298910fe089896e87b717547c643ad80fe0eb21bbc0f929bd09268c8915a81571a8c0554127849650f2055c7d3024e02ac6388c612caa4fec1248bc70ece4d546204249a5be33ba093d4fb26c2477c46d879d11aa217405583c7024e1b1c1bb83db25ce1b5486c8d1d114e092c8ea865110ca09245cf43db8daa436468e942d0b9e22542a3831b0db20bbca8b8085013a4a5427a90b10972115435d857d025a329a1bbd4fb024e1b1c055936118e2477c46d879d11aa0f1c97386d521b23474453824b0ca22194ada824988aa04941bb93a30afa0a7c2b498612161049e05593610daa436468e94fb18e2477c46990b911aa204c3928763024e2e7460c9153024a09248f59679117630245af97012d6a3082124c76b0b3642ea093c7250ec6049c2e798a6824f02ac9b086d521b23474a7d8c7123be234c85c88db0f3a235440987250ec6290c5238bbb30fe38ec1248e5722a6172c12081251892) (q (ReplayFast.packedGroup 6 0x52943f286a704a65a9c6408d9289030f8c0b583c1259a0a9c1a6917d06fe60ec38b961f29020a94682884903ee1dbc35886d32b721d243ea84810b822004b5e85fa8fab094c35387e52b721f542e085ef01ba083c21797c52e0e34423eaca6527491d261f181f729b21d24240c2530d4e1f94b0485f3121e092c7f3437f87c60f041a694ec82d7212439e863d09021a8c1bf8e3b259a0a9c1a68d052c3e0f8c1e087210242094c05586d30016497cb619481095a19bc21287d5030603140b584670a1e46acb42898c82d700cc222816a8fab1b4c8589723013e15cc28744819c760dfc31e873d259a0a9c1a68d052c3e0f8c240876f265a1c843ea89bd13c304bc85849bd8ae6048439e95d503060e3c8f2857113791f56b0f834d0c7a1cf424087210f0a07dc71d986b259a0a4442483e30faa575c8689667084a094c659876d101e243cb838f571f9e57123ead61f069a18f439e872106fe1dbc99692cd054e34141e0816f2c9208240e08093216112061e083e32c3e2124adc8e3b0c7a1cf41a6951f07c6212471d92cd054a12043a4d65f041a0cec08397ac89030f041f1961f109256e496689e106fe38ec31e873d259a0a94153834d1a0a0f0439085f3216211a4097857f090203741048093038112062409479094a14fa1bfd2cd07821ac43ba84b91c7618f439e961f02c20d3442483e303ee1e14390855d161e5754a94825d18221a8c3a488d511b6221c3fb837f0b6a3c1c69490c7163d0dfe3ea837e9e0f16d469492992b261b2c53f8b1524ea07cc8cd4d298faa2c9a3a4d1df2db61d22608c90f2cce30445968c4d0d96098a608cc111966098a608cb2515a61b2c095967f2d052c3eb0f834d0c7a1cf43908121259a0a9c682945500661e14aa482a5109234a419d86b71c760f040fb816f161e467c608812f004a1094bec9799255202ac48798431f16358c0a78f06b0870e5c379858eae0f092cb204d299c7618f439e834d1a0a587c1f183c1018a03243909455089e42d429482091a5138ee31e873d1c7556e691b95b8ac830914599538183d64e029d5c6cb2e0d47ae3b6964123d5262609c9439131220842ea883d275527f62af85e313f95c561a283d32e2960fe19382452c8d24864908d84b0770f04c0f58298d3646eac10c23f015544c609581f32261500e34c832904ca500cb50581f869a5be4b615811879a5472c01ca8327916006125920ea6e71b3c34f97069a2b364468a50c9866e4dcc86457b784963f3c404912f11465aa43878e34a5af5d3c96b579d865e5e72b00c6a52c015ece38f871731655e761948b06ac035e742b385650e361c5c891947b042a168c3ac857f0ede1dc4b00968709aa1b0423498a4af3b45b406580c104314cfe421881b105e4cfabbac3c305424b72bafc3930e760e721dfd407077d413e666904eaeb71c8487b811f13615d1607b961aae831dbc2885727a9d607f4b77c24b048a2c1a059c78301652aceaa281f329d51e4e559879303e62fcab68c7710ede0ce48fe924b05d959162b293830d4200cc24396d0ab63456c2bc857f0ad25bba8a1d23b0af9346e68d9143188133e60a8815319f153c66489216a36f46dca55538f9bfe17f2939c9070e3a096a907c32f26c5416647f8d84a0a30914a8c501d8b3e28727dccedd2e82554230fc04d271e49cc171861e81cb0394a5b4f9fa83262a42fa4edd8a2a13644764e5b87624f326cdc2e13105346e8a1920e9a0f050c0a2801b018a224267ad059199b414477185831db9331e6668cf5198e09dc68d85871991331e6838587198d33d67cf828304fa53c2662d47b2ed656c43734caf82b253740a98e329957396c6cd8cab19ea055c6624cab9b3632ac6574ef39fc6416413b901c999b3ee42c38ebb2c8a3332418cef310615c86257862b0a721132b37d66f13b52c061978b00a47b036c91e569583825a540df571f9dfa035c8fb57099b2e55c41724a198db62862b6ed45509a93ee668d8fb89d5b3964679814b1d595b5639d984c93171f04098949b13155b4e3b897d9037e076466b56cb8a621b9ab62d0b1211612842bc553b8e2e54eab5dc5710ae612ba4d4c9a90af11ede29e87b6ad6f3ffc291900687eb1a8c1fa42fb80be0beab5ad48124464cf2aaccc6d296a55645e256af8baa557ab04d60918d95a9e62f8c6918da30fc659873285f7088c17d8d9480cb0bb403282eea6ab168c8ab517da8325f241db42978bb20a5a79cc76326aa45f42ca86eb1e71545687b9514ad2b076477e55c78eca571ab04cc5f2c12308c61f985118d2151c2ed96ae8a9f154c2cf95852a7a153c2fe56798b9a174c62997b7184559ce3b285d7140931ce2998c72ac6f1d8c3b28c54895b0d3425683b8ac5f18f469b984a9f235f447c853118e7a4c42524d2112b7a2922861d0c32fe5575ec56873d2bad42ae23294f72d3a15048554e7d8e3e0d3c1a892130af21a8409842758e7609d41c24d138012344c15b8e7cac5b18f4b2480dd30861a32b10c27d1cc158160958a8483ef0d341f181f72c3d57de3e09174ab8b2cb40f98a84ab7f1dbc3b98432aabf557c8a255bb825a3382adac12f2b5615f2ad3d7872da54e1ea4096f68a9f1b4c06484c70a9e4e1aab0c6d32ac213baacccc630b9e309aacbc12f30d9558652e81750d51550639d953b8e361c7c9f24e5d9cba) (ReplayFast.packedGroup 6 0x49c5ff835b17920f144638e3b18ae05dc6408337166e310c61386c923a607b4a518cb7024a0ac489f87070baa23d46374e4d824e2ffc59b8c81066d38ee3b2812717fe231c6218c2718d21b3419790dc9887231c0938bff066e2cdc6218cd18d8e31a2621d1d321ba1db40f6831b10363ca4ace909a918f231c59b8c6f024e2ffc1958401107242e41ad8bc919a2315c62185e32abd3346b57937c918f231c61380a30ed6049c5ff835b179231bc63491c3112e0c6ca0b823f2c8e10045c2883d0c9e0e74a9d48c7824e0d6c5e485cb18ae0f960bb8e7526f90d6e1ad8c6e875b1dbc1e58097297250fa112c225024a454c4088813238220ec8b592be844b028c1e58f29037e07b4112435b824e2ffc1e883ad063633448eb9141118e2044897829102c242e41f28c2706b631d471d4cd1875a049c5ff835b19a238ee1958b3699a3049c5ff83d11c9a4afc413883b075a5f0c0f68829225e454c09291c1047e0c6c3b3839f0796426c0dd8c27293a172c0a48c571c7605c40ba915b27464e240a084a119a1393611f83ad05220ab459b835b203e38ea1d6c12717fe0f442008843075938ee0938bff07a20d6c1e58e3b1c9a210c41797c303da26da726c35b07960eb418d928e875b23fc0938bff07a21d9c2009363107608fc41392bf1fde0a440b083ad0eda0acc59b8e4d184e1b346344e4da03e0d6a1d6c291047e049c5ff83d106b60eb480f974d18d10eb661385cb075938ee613812717fe0f44408912f217247047f7816107cb1b2477b83ad98ae3934aaf435b824e2ffc1e891f915c50a661e880a3053220ec409882722a6577c7f74299af86480c0f6831b2d02426c0b09346827f178c621412787ca04fc5e4835b024e0f1c48282a10bd2399452183bb0a6e43841d6412799020a6461398750d9243e414c8ae3024e511c5c2429987ca04fc5e4835b078e38ec14c8333077639c40d4923e9ce30f941ad8e3b066604fc5e48299078e4c5c217876f05ce5e6412b4e3b87ca04fc5e4893f06b5344636b94912b4a409249fc6d5120a0a8438e8fa487cb31a409f8bc918de0f941ad8a6f0daa0a847d2871b0e3a1c5432291091c761b6435f893f25be05cc4d88d1d0af924fe3638763024e2e141ad83c715c6344449f4e3b8c6a31bc0938b850e620f343bd88f7114e38d209fcc6f18d21b1c09f8c5706b6049c5c28e632ec2318a09fc35b18d21d9c0938b852ec2318c63786c7027e38ec571413f98d20d6c36386d518de1594bb08767024e2e1445d88e52b32133409f95609cc71cc41ec94be9c771744a2b88e51176315a69dc6cb1c750e8e3b18d3a86b70d6c1d18ae318c6049c5c28c81166e1b2c2e8893f908e44bca23435b927e1e141e0835b24be309a1adc3a315c604ac1d18b3715c6049c5c2834518d25d3404485d307821e14537835b102e206440587df253e068c0d2829102c207b41dd83e507ce42fa71dd6a1048a205c40598ba927f2f241d18127170a310c57194471022207449f91248747310c6348127170a0d141d18b372c4a204440e9439079a5eaa6c4c6d1108d32063b18c6e87472cdc1d18c270da256640938b8518de268e3b183de87472cdc1d186cb18c6049c5c28c6f0ec6268c4238bc910fe2af462b96fb1885268e4d18c42927f0f6463743a398c617246c441279902318c49f812702d62f241d183470ece44fc705c5c92b32362662b85652bea5582640c12718d20e8c106878507925d8492f90d7166e094cba687e50d4e3d641948e711f8604bc88993670b3e5ad40ff493f87461b1449f90d718c524fe49f8597188524fe2ff8c6f0ed6049c0b58bc922a6204440c90b91142310cc2795ff25f5049e1d183c902d62f243b381251902318c0938c571886165c2eb8953127e309c85586cb166d254e2eb85c9119e254c44681ed2e7124fe0b58bc90ece2812093cc81127e5664613816b179231a43668126927f049449f4c81824a36246408c571a27167c8ad4c8187460f2410681bb02c2310c2af8d130b62172c6408c269b1304941d183c9041a5fe43c2816b17920d1c444888f225e20bc4db83cd085e5aa49708b369a27178c63743a38746309c364816b17920d1cc3a8ae30ece344a694d1b118d10e8e1d183c718d21b4c571816b17921b1c6888126874705ac5e4834718d22b8c59b974d0d9e475c40891c11a520a4469b95af074605840b183cd18ae133452e85c50e2e1c7c2b694f89a531b4c0b58bc91a52315c4718d8904aa13340b093270e3a1c5435f88c7079a4d42694c16b17922b8c2e6943c9a2704ac89f4d118ba217dc6314c818f0a4bc2608c7632c9d29262cb8a48961f4b043e9933293ab331c4ed4831906227524dec245162120062de8a368fab10e42718cf72e5602323a4cd131cc5120600e92f687c743cc2dd43858b4e17ca15bcfd1208e0adc705437f841203720b5c37f1092094c05586d303ee05ac35383c1259a0a9c1a6917d054a3414b0f83e309020e141c7952925ea1c543a4801b02265b144ef4749a9f6094c3538749030603643738c7113be47948e64749abea31c4b6592ee89035204b0f437f87824b34153834d02d645f442483e303ee0dfcc1d871509021dd46ba92f5084a1d24a6c85f3121e1f943538253243a408413b8fe68e931f9435382530e9262642f9890f1f2a2acc7f34749acb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39600980f501ee03467ae8c571a2d017663490030926402402e8ddd01f2023e37b8fec80bb03242499009090e3ff4634900309d2023c7f6810301fe345c06886ef201643847fe8c69200613a4042801301be19d402e90010a2a152c2ff917281a33d7443a87a711322b8a02ed8550b71004e6349003200e004c30386031eba40140818fed00ba3ffc047c49318d2400c37b900880bb31a480190070a8e017480080c5018e032463490030c0e3d7499d8ddd02063fb404782af0bd5023e06280c7019231a480186071eba4cec6ee80fd1a2e00dc02d81031fda180c802851901be232c3d4885521420c8c54e85dd252e127c7fe405d98d2400c3038f5d02063fb406280c701924cec6ee80fd1a2e146421e84df0652297c3d487a510aa211432d85d70979004e6349003200e01747ff80d11bba310c7ae80fd0206345c7f6803700264004526831d011d004e07e8d1702063fb417c8c692006146406f80130a9621d43d38c811195004e0818fed01fa345c03a806118d2400c28c80df0192031426b84e90d6e3ff47f4947105e6004c8d98803242a51940e88ec92f263c8a009c2af05e6018414a93c5043a004c7cd89b10ada318c07281d103aa3c8c08c8ec898c7215423a90a10b164c749118ec8988701d40308c692006146406f8c6300de21cc621854b1a2e13a407f8ffd1fda1bdc251900898c70be463490030a32310c68b80ff1fda0bdc1798ffb1fd2318c43b887510aa217c35b9001087a137c32d8cf7097a162c79185a71d920ecc0c44c6398d2400c06f854b09be1adc8004c4380d607b46314bc98aea3ff217cd00b05f22aa67f680ff02062342477c5a728e123460628c4285f331a4379900281a301747ff900718d2400c07c8fed05f20344379900a81a3400407a8d1718d2400c80388d101a23ff2468cedd10ea217c96940d1a00203dc7ae81cb01f23fb407a8d1718d2400c4688fe905e6034447748d1809e03e407a9219292917ae3798aa885f303dc7ae81cb01f23fb40308c692006146406f86f70de6402480586b71fd252dc2f5885505f117ae07b8f5d01ea345c21b815b1ffa127c80242f998d2400c07c8fed0de6402c07a8d1711a20346329976a80bb401c2f580d12002017468b80ff1fda0be41798aa998f6402a02ec0d1200201747f681031eba22640aa8e76913301ac0628aa881a331a48018519018a226443a885f0f4e03447f680f9020603fc6ee8f5d09be548c5e44aa9a1823a1a068cc6920060bdc1798ffb1fd22aa46ee80d11ffa1224850848b1a2d0346aa892bd0b4e16b40c580d11e452aa618d80f51d9e31a4801848925a63ff244ccc692006037c2a584df09b237747fe80f91c763fb22f5cc692006401c0038ddd01ea03e407b8d171fda17ac37b805d201240042448edd1ff917ae68b805b18d2400c28c80df10e62aa47268e8680bb31a480186f30dee402cbc59008800f31a480190070a32037c03a80071d9201740ea87b10f7621cc44c854b09ae13a426f8ffd2002437c2d385eb0b0a121c802400798d2400c803851901be032406380c1000e3d7407e948b1a2e3fb402d8e0b1ce32aa4726d4811e4538ee37b84892011382e634900301be21cc2a590a109d212247fe4a4d9a2e00dc02d8fed00ea31a4801851901be031c26f808f0a960aac1578873292a3fa4554812327e23c8c1d98ffa800f01d46349003200e14640f68e0b108a01bc0038a4d2002137c25f4a4d80b6345c6348c93092a125c316900921da1a8c5264e0b98d2400c06f88730a9613a47fe8487200a122c0ad8d169a5301747644d159cee4004668c18b031e3c8c089952e99030abc63dc6b71fd131be8608ec898d3040468b81051eba318e0628c2698af3a1c0aa922d1ced310e68b8f5d184f3a1c0aa8b8497ff3c8ca408ec897933a1c5c2d0c11ced2cde2ba8e7695c7548c73b4a6f9eba345c74381550fde39da4c1c6911a2923ae38e87150c8a1ad49e5901e826f028c76b88c7099a1b5c47595170d7e1c6c38e87150536297409b93cb006923260df82912bd108961e78224918f05d42b68a5c91871b541e582ef251e0274a1647f58656591a2d8c25306723f0a1adc245064e230446188c910261fd4421835d051e0554903433790762304b9b4137826e49ac2e0413f82c25212093c5b1024e04fc571835b1792105462b85cd066d1b763bb91468b6304fcc3a833798de1d8c6944127827e2b8c19b85cd18ae15943b58b37024e2ffc1958c692e9a193c404883d2c610ae6897884106ba0ae42034337824e2ffc09f8ae3166e0c9c9388b371076204cb54870b28c104fe1ad8bc9118e04fc62b8337078a260c726413f827e318c36e8c270a8e231c19b812717fe2cdc1958c690d8e16c236ec35b179204fc4638337024e2ffc59b832b18d21b1c1e28abd18ae5d343b286dd21ba1db414883cd103658fa463c127027e446446348f5879a535a463c35b1792049c15088c70eca315c0bb8e7518f5231e09f95991a5116c63b287e527610cde09f8e0b18c50ac69528fb10d7d04fe1ad8bc9078a049c5ff8a6f05620f3419b8c5718de0f4c5c2834d076e04fc2e58c27054e167c235413f99a20d6c5e482b1079a0f140938bff18de0f4c5c2834d0772058419b8c570eca239489c966b027e16c219bc3cd06b62f240938bff2a122e141e98c6e8563) (q (ReplayFast.packedGroup 6 0x7b4035815502b63a1c73b90050222034480380130006050c0a094812622036479192a319263ff4800848d0b5a495c8014003802601ac0f6815b200a034480381551cee3a1c08880e91ffe00dc791805d000615d49bd8ffd007210dc09887c1009637740c787d508ae13a480084d71ae2400a001c1e703de04442ba8ffd02860d7c5ca97bb1ffe10dc01c818b03ce3fec06c80d71e465adc80381cb01d2016c0f680031bba06f401e87d508ae0f2c003900109ae5d1a001c18b03ce3fec06b81cb01d2016c0358011000e000c035822d292a0b3491b40119ffe10dc01c8ffb039603a402d806b259200444298003109608b422d824b1f35017603581ed184d00de03581ed29023a1a009c06b03da056c80280d1200e055473b8e8701d21c7c38c871d0026377401b806f06be0dec1a6834f1ff615d47fe80671ffe5adcbcb8e4d006e401c0e580e9031e1f548008ffb006e401c02d805d0116001e7f482fd000d022e03a82a90d6e0aac805808b060a46b2033c111028252040658f23031e1f548008449192645547398f9b0d6e019c7f4406f80d607b40aa8e7723c63a1a02ecbc9007b3fec01b807500b60004964885310aa1e9c3da808b05ee0aac19d8fec802701ac0f680d102aa39dc74380e900b6043c00991e280233ffc7f487fd2f4e0044a9c401383c23c8c03b81e71ff6035c025807d200e072c088835f069a0d3ca4d8131086a062cc2080031fd20bf41d08007174a16b480084491ffe5adca0d4007874201dc2f083a100ee05a41f091991411000e15482cd0079000606080c500061c640098f5d0002377407a8d17000e062c0aa8a6f1cee012c4c5403d85a65252003c00102123772000c05d200e004c7ae8c692006181c28c80df00ea02fc2a5887510e621e43d387e7000e4b8c0468001007a00dc0378f9b1a2e498c7f6831f0121001e07b8e7700263d7400380c50316063c07240bf98d2400c27480bf1ff903de634900300ba401c0098f5d0c0e146406f803b0326059c7fe80bf2e5a023205fc00718d2400c06484d709be51c48004013802639dc07e8d170006052c0e48ec88027000c00980bf045e095a05fc0fd02065252009c10301fa0144a4a400780ba169c9bd80070316000c062811f03020d340098ddd01ea03dc53740139552000c003818b023e03140c083b51fd22a6c7fd82fd00ba401c0eb831b055e004c68b80fd1eba064c0e28e76802731a4801805d200e1464001871d0e321c7c06f806b00b600dc9dc8a9d292a4004274975b1ff9001e634900300ba401c28c800301be04246ee8075000e3d7407e81031a2e3fb402d8037038e072476480bf212a3c8c00981d501163fec4c987a4817f00dc02d807523321eac05f831d0115075607e8d1700062a6c0d3814b1ced072608d9224838f0174803800303a207540eb8f231d923fec1bd93a0800f04246ee8c692006017480385190006037c0f68607000e3fec4998ec902ce3ff47438151038d059e274972d2579001e02e900718d2400c0f681091bba000c062800725c60ffc7f680ff021f3a1c08d8140800f017480381cb18d2400c30380750a32037c3f187e9043621ec2f6854b0eee137c80590010d6e0bf400387b100c23ffa084cc692006017480385190006037c07a80f901ee345c7f68f5d00b604244998ffb07fe0bdc9718e710fc5042607b80f51d0d0176084816700ba3d7400180c501ea3774087818f03263c8c73b8cfd038b011465a410f821e3ff4634900301ea37740b3800300ba3d740e292bd0f4a1f340e489331536499476490971e45072607f8fed02ce000c02e8f5d0e3a1c640628ffb08520ffc55580252f063b2409c8a8a82cf043c7fe800300ba3d740e28c692006037c0c581671e46042407f80f51fda377499e803f09d24af48b487ab0fce1bcc80583e31ff610a41ff82f713860804478860d0a2e401424a8ffe82cf04240c5810f1ffa000c02e8f5d038a1c7438c8c692006037c06280ff01ea3fb46ee803f09d24af400987ab0fce1bcc80583e31ff60ffc17b82010a8a00946948a9c821f043c68b8167038f128480241c58392071c7fd89331d91059e02e8f5d00061c7438c80c502a20094764410f80d6042602e88d0800b00148f6405d818a031c0648c69200603f468b80c127aa3fb4001871d0e3200948f686f3043e402a009c0030e3a1c6438f80c705560abc8078fe8800b052c59b4003800a345c0019005018a47b40ac8b84800b31a480180051ffe03fc7f686f7092e4022002c0f51bba01d407e8f5d01fe3fb40019005002631a480180df00ba3ff400284d709be40042218e411002169c791818f038a08740b38109021e48ac764421d8a2e018430691990f9a02fc3f183250401001663490030a2e03f47ae80f51bba000c8028013018a4b2c43b887510aa217c3d395231cee087400284750b0e31ba10ec0f51bba03f47ae95231cee037c062808d043a062c0c785a701cb2994791405d81fa3d7407a8ddd18d2400c274803f259621dc42694e68007004c02e8fff01ca377414a82f91ffa31a480184e900050be62508294800703f47ae8c692006145c06f80c522e649942ff85a70a9621d43e7885f0f4e087428e95230006400473b85bd19a248b47918e9d02cd0a5600980c9052a49dc7ae429583da034210ec0df018a548c046851d1a29) (ReplayFast.packedGroup 6 0x410424f8493094a40e481d903f008210dc12f92ad10a500febce8253007d016e3518042807f0ce401f40438672094cc3e9707007f0e747da403d9d7a340c0a78f4a806f1dcc3b7931f2b7d009e1ed87912db10056b8285f28023006c1aa89070149001e2d384f6800b2f8434a8bde8007243c3e98d1a8003000c7ae80111a2e00540038ddd0022345c070805b00ea001480180031eba00043128027042649ec0e181dd03b6401c7fd8ec9094a123424c90091ffe5adc7fe858b086e11d442a87b505ee0bf47f683f11bb5009e002900309323ff42468fff086e1294804802100063d7431280071bba004468b80e100ea00048508fed1bb65c7c972802707e2080c7fd8f2305fa003c0d3900b1cee1e640a581d71d9200fc803402780423ffc0038ddd0022345c0708075000a400c0018f5d2e3e4b941018ffb001e073c8058ff3060a1492008c0052006129c0018f5d002247ec73b40138262045c2bb4011800a400c24e952a800f001480180031eba004c0d88011000e345c2538a1c800f0014801801109f6400428284d7000e000c7ae801303523c8c0d88e77021a062c0a581591d9240148df805d007e103498490071ff63fb428f85ad05ee03ac3c6401180063d7400981b11cee004468b8159200a001480184a5004e0d0478e4027800a400c0018f5d002606c473b80111a2e056480284a51d9d004600380031eba004c0d48f2300ee06c473b810d000a400c0008043093a12a42488ffd20123ffc030843700223fb42ad85310de2402a003c0031eba004c0d88e77000a400c312900502b2001a009c0052006000c7ae8001231a345c01382130c4a40148f68159002639da013d18d1a2e016c002900301f63ff40018f5d038607640ef81dd03b63c8c8038ffb1d9201dc0a58e7705ba25ac7f684d709f603ac17b90010872147c3d98cf6800f463468b40058002009c0018f5d000e001401b8210800b00148c680031eba076c68b859f23d900de0038027000a000c7ae8001040e00dc68b803d231258ec73b801b02960504764403d8002000c7ae8005004e001c10380370f0a0b84a9b82df292900de99492832355001e002918d000e3ffc0018f5d0002009c10981db1d92077c803858b03b23c8c03b81dd1ff6070c8828215306a145c03080051a2e03b40a58e771d1e3fb437982f720161ed437388553009009e0038fff0a2e018400280031eba00040c581b1035239dc791810d004e345c0a58ec903b600dc10c803d028a54ec2be403f83b600fa02ec0031eba076c0e89007007f48ac08e93870be500f668b80ed007a10349848ffb0ffa3fa490d9494807b013c000803c806f00140018f5d036239dc0138d1702b240140da80010c4e1dd401b8ffd009e00f68e3850726ce525201bc00500063d740d48f23036239dc0138d1702b2401430e90070c4e17fc01b90010b5a3ee201bc0031eba00140da8775004e345c07681b11cee06a4791810d0316001c7ff851700c214043588d9b1fd252543fe92e51ff5009e8c68004800f00148c680068027012c90f4007800a000c7ae80071cee46240d8896b0002004c0ed91a524fa084a009c00500063d740038e770362345c8f684932012023c8da8f1c800f345c0018f5d029605647649005244a00bc2499009000e3edc01b400780063d7468b814b1d92076c0ac9005028a072424990092a7619d401b4005804e004c76480071ffa001468b4027800e3ff4000847a8027004c0138d16806f1bbc805401380063d740ed81410036004a013c03f1ffe000c7ae92231cee3774a408f23032200dc0ed8141004e05140038ffd00020564802849f20121a8c02e9001007a3fcc343812721ce4c4cad3405d8d3235ea01fc0031eba488c73b80071ffa121c245900502b2345a01ec30d0a6e499a01bc0071ffa000c7ae800108f6345c01b80148073509468e40378002001c7fe847b1a2e3fb424f90a0802b40148f68159244639da003cddd09d211542a080031eba005401b8007019a4b9401c91f6800f000c7ae80071a2e016c27492e5007a0aac98c87af10f623b42ff971f00063d7420f842705564c643d28ffb000e00fc17e82cf0ee900fe7fd80e700ea1ec40e981cf17fd00f60018f5d25ca3fec0038d1700b6039c03a8001007a062c95e87a5108a0cec91b82f1060e1ec409181d3039e401c9698ec91e46400408c8669274100f60018f5d25ca3fec0038d1700b613a40738075000200f443a887310be0cec17887b10246074c0e7900725a63b247918419200100f647685ff246900e67fd807f0102020c6ac8f231fd2142c1d0899c806f005468b8ddd1fda00e44268015006e377201cc4e90f52218446586f3055e402c7f486b7260a400201bcfed1a2e13a401f80031eba4284a4a80371cee539c7ff9223092647b201bc0031eba052c764956f244900566ee80130032011c0228f9b1cee0054804864720a613a401f80031eba001c22e84e901ce000c7ae87a910ee4af42a5818b032217fc33b8f22802b12ac24b900510a23ffa003c51b0a32402c7fb9006800700040018d17000e3b240a491a31ced004e00088908023498ca028f9b1fd2010432382210029001ea4080031a2e00040038e7702ae401497684a11ffa3c8c73b818d2456401c253849520065adc078860702ce46346ee40078006345c00088b28007))) (q (ReplayFast.packedGroup 6 0x373c576832b05822d741628a9305ba3252162cb4f06560c3c5b7876505890c3e5a7832b0b461b3c4c0934922b61594acb8461024a04b43278eb1107a2de4200873927fa2cf2162cb5d0d9e2dbcb5290cb287a4374b9a829103ce0f3438f832485832d3c576832b0b461b3c6e79161143a5d545b781250eca3ac41ae819316f2205c4098a9322de202c41d812f16fa1dc4160920308020a4447a81e682cb176c3b181650b2e28120b2c5dd02ca0e0c2ba41658676178435287390bba1b4c514863d0ba2062c1cf8763061e13340bd948d04aa34dc0b286d905221a24243848525f61d6428688f70f060214403928b1c5e2c1cbce82c4861f178435287390bba18f42e885db0ec617fc2f9857b02c641249f0888922721b6443f93d125621a0c187846d2662164c47287590dd61bb4374878320b64c04852457b8b2e1a942e885db0e5e1d8c2bd85e516e20f640f989dc8bcb17442ed87632aa515ee2e8893d2aa62fa22bac57b0aea17443b188872516412462845e18bba0e0c2bd84390ba21d8c443928b2092314a0c6cfef031a454a2eec5e10ba2062c2ed87630aea17742f2932b11ee23f494588a1150d17962e885db0ec6165c0f9907b18422d7c352893c8bbb17443b185e51b0a17745e945e58ba21d8c47b88ff2516210c9b68bd28bc310e42e8876318461776945857b913a5a6221cc5d10bb61d8c21c8f388aeb5c0447e88a12d31153e2cb948e8a9705cc5218ca70da6535cbf286bc8a8b0d148d794448a87461c44845258b9e5272290c7592ebe1d820dac5a10f02497c9df8565036a1e6a28fc32f3141147631b97c704961a54a2645158d2255cc4d393aa8027004c2bf450ba1ba50f43b6831b047e20bcbef82e68a0f17242ec96ec8a0b173c6c9450187b25b8a272c8a70496516a18fc763108e208418f8c10865b172c2af85e322e252ac47b88a7110e0cb4a3b40658ede0194bec44c183fa24820f0c78103c103ee68280fa811f0f2c04744bdaad65c22248c3cb26f111fe38a8e8c88e71904b5f445d83c6396a006c6e30019116e36a989688b30204c5244578f0a36e2224c06b1c8910e62ca86f4886b0444c5b4427b00e623a20fc76521dd10663b187a287ff1b2458943f186d65be21f1c6d509810f86365937087b7190c23f43b58c7a1aa21d0d2c7226a455c7b58913041a0f242548cab025a04bc1d0871f0aca0ed433881bd19c608021dad2c7226a14bc1e4938e874308343c2985f0aed0dee09585d12d050d060758ee6867707e44904325878a0eda191d017048a57220c1d56f03050c7e1a28ecb27590c765bc8c6507a62fca182d70f2a390bf636a981a85f320ec8ed42f193c206fa170c3c30a8508a62b293a31dae36040d68a5c83331b1cc3f41978eca1db4417939b2fae4e742f282291b29064e16e86cf049e0cac164819706ba064c0cc962a832f206c409876d1076065c90342dd849e1b3c404880f101644bc41f835d06ae481c38581950ed9039e2328553289e167c07397410aca5a148c4982a855f5c3cc0642a9a47a47f408393012496596a14ac329043709148f396a88423087c10841e79776087c10d8bbf03ce5acc10842218d8e1a7c12596190ca1087e10f8bbf044204942d196871776456c5d897e30eca46c2110c21f177e0a541108b9b0d922eec125832f0d3e3a6c345835d0e12230440b91b10dfe22ac272865084432eec10f8bbf04420a569aa8b9084431a7c11042479d361c248d842218d8e087c5df89ab0b4645fc5d8824b065e1d944328d8d1d6223045518bbd0df611ac35286d900c5087e3518ba722ce23544538bbb1c6a092cb44421d8d32411210dd0bb1781084e125832f051e55a43f9421197762d045c88b3d2881079e5de977f027507863c18b3c83ab12249a440598db61a5c9f3400f83c23464b7e81d50bf617f489a965f26920164007849b2b0d07560f081e71a325bf41e481e5196e405435082010be64584ba981d5053e030a100d13521ae4a44b2f41e78a4220d429083c90bf607940f481bb23ca10c20eac1d503c3083441a41d583aa346489a90d72cbe25bc007812f03ca4a4480a41d59a3217ec2f997530aca4d24acb84612d4629a41cc41cf8f1e38aa0e4cbad02722d1a0e3d831187103d607a8af2838b1b2c46741c3865e34aa0dac1af14b90646be8926c831f4a04927842e82d309ec64d41679bae379413c8ca882475f847e6411f8ba6362208ec3e7292d045eadb8d42821f3fcc4c7410d84f2271a084c24b048a2cd207dd2d52a0503de4a68fa081eb091c5c040f1a3c65c342be40eba3c65c34ad940e9ac9225c2073c59f22c2153a072c5bf216903860b083cd2909037e0258113035a04c2068ce6f1cf609e465e40bf8796028c464901e812311cc42c408f813a0baa046cd4f04fa411a045c9cf1a9d01be3b191b080cf1b64b55405d87a20fd202dc6c7049651bc385949880873d846764041a182050408e857a807f010c02d803f0d8e2954125803f86725e7401f805d0d4e194c0338253073a3da40208d3102a6056476c92231cfd010625184a9092e0102033c03f2f3a0ce41ce815702b6054473f8d3122a23b62020cfb5207240fc81d804108b2097c21b8dfb10a64abc954405daf3a016c19c805c807f5e7402d8339007e1a9c02ec39d208900febce805b007e0ce4329839d208a) (q (ReplayFast.packedGroup 6 0xa36aa2891f0f9253aa0ffcd972ae20b9a0e6c53925861a9487a415da12205720c7d18d23f64794bf981bc82bb457c88182530e3e1c5c01a9157143a478c092878322de0734240827102ba07fc0c7891f0b2e53820c7c03522ae478c24082710b2e063a0ffc03508561084882844d13a9063e2158253006a276c210815f8272112466a415d84a600d48ab94eb0582579c40c879f03fe04e40af8035085607fc09c8ea502ba108437640f799b2056c75940a595ea589201ac03500871e0ca674035867600d461e869f0856455c01a8b69051a049414a8ac7288a20643ef8817115630f4125818f18161b342e98a1f090209c43e080a50dde194432584550c6a4d2402181ff1ae63d540d2842109c603da021d1a327da0324080874f13e900d61468125031e455c01a8b5916ce1b34125869514d900d68ab828d024a1e0c39a8265006a47ec8898663078e10bc1e68544806b09942159157052a0a342408271014a1bbc1b08043084200d4331436183fe0d846908151199100d605283c700690d86035828306c2276c210844886c3054c0ad8ea708423b1a146d15708560a54052818f0dde0f7c2088361051a2b14604812b001202245348b18851b1a542f6828d151d17b631b812b1d350d865638b69181630f4095824b001238c4734808906c22c6c25e8e6087bf455c2158295014a1bbc1ef8ac7187a04ac12586a887bf455c2158295014a1bbc2f683df02560d9c56245ed8d5217b412584bd16ce09947288e7902a238ca377d1c52742478c0a192811a0e00b400d802f04e249e44a28a9f151e2b1c5628acb04ca092c1ec8f9c831f063c14a88e11439063e14a818f143a07360229360831f10ac0c7841b1449063e8ab80a5031e1bbc8f1928103991bbe8ab842b014a063c3c1966f0cb7107492f418fa15a09c4ab582732ae212f400e802d018e050c44896430cb62c6a052c29522ae063c85682712ad609ccab8801d018e029c94280a4831f463414a9157031e2384ab78143143a5d14655418f852a063c50e804b26c101a60348caa831f0a543c191570dde050c0c7801b078e02b2377d18d052a1bbc92e804f2a9659ba377c42b231a0a5437786f500d3108403446f58dde32aa0c7c143031e006caa546ef8f822832376c1531d6e09f475d46eb94b642b49ef46e3a15a55b49179502839b073446c46a99c9e39b40a88e3089d734840ab814d19da4a0466443df82562a3a0e6c9db02ae0732034c06913b50b1691b811c852b29a4162878322ae0a5403586a90eb21ce46228b6916361d8c1948d3b0d965a841ef88170f3a13ac33b86fe89d7150427584b708ca302a354c2c50d1e1a9461e8b1b1b220ca44609091181662841d08c36852b0b148ab86a90d1e1a945b48b1b068a0a52354c2c50f06455c3ac873916d22c6c1a282950cef1a7c61e45ed849617b233ad22f31010b168ab82c50cc7196ca018b67116e2db232dcae916320d9e34c828c8167277c91780b2851b09941a287350c6e092c71a88a5115a20743fc881b06ce0a340a595e68b33463494d82ee8857166433a87830eba1c5451a876122ae10aa2ccc6eb0cea1b6c354865b0f061d84347875d0e2a1c6451a91570dc6166433194ab11ee23ec409879d22a64eac5a1867715dd198e2ea85db31462dda2ccd1570f0619d437587610dc61aa425186db08aa1a3c3ae87230c6e1b1ca3b88a5114e22bc46085990cc61bec12e831b2ea11bae33a87830ec2455c51a875d0e2a10ac8ab8b830cea196c65246e9aede4eaa371cb67116e092c57483c712f91aa63c1957a885709940008d57215a10ac3b986bc8ceb1e0c3ae87170cea15da33bd52d1dca4a9c482467594d219d432d87830ec21a3c51a91570936094c22a86770d522cc4578834504411aa63658455048a1aa4a888b7e8d530d1463f913f1f9618247e4467796f231745958345049e3b4233ad7610f061d7438b85770ec229cc4898053026200b451e86690cb628d48ab979504e25254c2f84552606039c33a8b8716fe2a5c5b083a315e119d61a28987044209145984669a2ae5e8a215d22f2ae210aa32dc7830eba049498a464398822ea41e88bde8c8330fcaac8c528c4b5d7c891460d893a15da2f6c245163117ae8a981e68bcb175c56a45e1893a32aa2eec69d024d01a60e68caf0bba053403441cd839a32c41419620804725ec0a980228bbb32bca6d457b9f7a3fc413d8e5e861f0ca4187404380863a9a2baccfb1f263ad21bbc3770aea3d6c1428f648aeb09ec13b8f7086ef3d247a2827f1eb10c3ec298b0514f90b7616e8b768583168c5bb830f05ba1b1c1c98b7d0ec60b045ae837708aa15fc9a48577024a5a9438b94d11c390dde34f837688b31db492a881b29c90dde3668651115a206c26b83770b465624b524377a1fa2df219dca6904a50c968eb81e685832d3c3e98b7b13020b042d191cf2d0e0f2c14c97550e3e04bc0f384590a96241a187c5a3152604ac125835d10362df436387630eda2a348b0837685bb0b043e98b7b0f0645bc1258b7905ba2a4c0958eb085bb1f4c5bd82c58f064eda160c98115da373c16087d316f6168c3c1916f16f255cc456881b2f5e5aa41ae81e70686049409583c1143a2a4c2bc857f0e2e159cb8696ad08d2128cb7f875d0a5232ac1d9945c85832bb43678dcf05824e145bd42c1969e) (ReplayFast.packedGroup 6 0x67403a8079039e150c6ec8ddf0d6e19546f341cf833a13bc03a80791bee1adc0e7454380ea195c32c8e1f0d6e37ba277c07b00ea4aec6f044eb8ba2173c48e413789d624ec53c8a510ec601cc09b95f902ee56a450085cf268621b40e2896505424b7c4838503009a501a09bca6109d624ec1e4807500f226e49cf882b101621ac94f896514a201cc9a18a010aca08a4463813711d613ba288c5cf2f2113ae52885d114f21d8c27589650a221db440784e28a231b2c4b244eb94a2174453c84eb10ce21ac8e09591273e26e427ec41514021b3453044eb94a201ec03a9295140201dc03c841513724d6c3638a6089c701d403c929f14c112ce33797a488f71c6c2b485650ace08f49e484910065112e3a082fc88931d0401f442f8796230cbcc908e88571b5401f42cb878a1594afc8177059656d4a03441b81b651fa1fdc6d30a12144404f80f687d7501c670401980324faa1f4c3e907d50f7e0408083019a033ca1943a1847a095a19dd4d304a10b76a508eac859f48a484d4295825e04b406f825101a10a36b1982e684a3489c177423d80621b54322823c81a70204069423d853e034a10bcb8118be314c6368e63178908060199407277507ae351945e82bf594412b415d84963f7a083d6c1042d03de041912881a71af4a0786c081a300ccb608130817735ac67c80f681671db489f881b068e0d741228afa8087015402384ae806b2dac9908c46804f08aca9240238f06009c05985770e2e1d6401a85670afe04bc21580d121d2108419d9157079203ac0ae80bb0086034c4ea848f13b64d246b98411034e49e4ae0896b0aba165c01182dd1836435460c40d381a6611413940d18f06533c01380b30afe04bc1e49431142a1e0c2bb833b22ae00d407580bb0cea29a4126818f01a25792059d157016610ac0838d570f06365c3a794cf08c255b41388273046e036cb8d93de820f10ac05984a30676009c8ab8035079203ac05d87830912275421095e512c6034648f94eb0b2e057a059c33b004e0f243c191570eb25ab438c87150e721dd42bc92130166463423d911323f6118406092e9267a19d4a618543076608f2059d157085600d40ae80bb004e0cec3c187590e725ab42bc812d024a0f243ba86c524261c8c075846101a2121408389df016609746cb86e3148a069c101896b05ca5bdc33d95c1106207ac10096a52a3108061a295e71022207476941eb848a247c08483d924b5041e01387832d5a484c1e487590eea1c5438c833b0176057421591570842080408394310ab64914a6182cf04790346013878307921d643ba87390e2a1c6419d842b22ae460c25a80db019243fc069823d28ea277a034cda50b0e386a024c67d1d62346a013c33b004e15fc0138295009200d48ab91e303d60924af280690496049405d815d157258dc68d82510b2e0b740cc96ea80d3120405d80350f06455c68683c70519012621584810f8200d48ab91e301761e0c2109835220a09b4a67848313a9009e05d815d085607ac1248ab9006a1e0c8ab80270092106c210840f0402010c234954b01a201a4092813125ea045408986c507725704af2824b21f2580a034d157085600d405d81eb0492009c02484210f060574100804308d2552c03480d1a742478c4a280d104772b0c2ed85e481a30944068859702b2369c2754201a99e55c2024c02708561e0c334804904021d3ca679157017624241398573306a32aa100c78322ae1d64b56873904e212042bc40d386c21ce43398758809319a4013803513be12244ea402783d6092405d815d006a1e0c8ab918d1a0e122c24e84a3009211eca6784612d5a43a406380c5019203fcbb5827309aa0ddc11d9497079a15e4092820101a6009ca87828519e9034e05d915705ba092c63080d318b908061bb81eb017600d48ab820105b60b74af3834510222074a1c423ba2ae09cc0f580bb006a1e0c1fd842f10621dcc1e3823b1566080416d81e705ba0f6409c8d7d165d0b6e30293f4858315fc14ac045002508067798ec10b163f520f5c0bb03d615942f941eb82d200d48ab8f6b01761e0c90985790f8204c424081eb14d24ce41008579299e073413889d522e6468a100ca69246e5bda0f5c0bb0be505a686898b082cf1d246ea814d1af902ee3c182c10c5e18cc21580bb04a60f1caf982db085e07ac921916d22ae55ac0ae861f08924d2467184fc817711241ef8783058218bc319803522ae0a548b680bb30be059c4ea8963246e4d2492141678f06455c0b3857e817711241d083df0f060b043198559006a455c215829522da05743ac928d0e2e15e4234816713aa02ec207820112a9059e33a848104e102ee6e080bb02ce05a464c82811b9505a6143816888931e0c16086332f2a12a4b1a43a188c2007c3c182c10c66156444883df096615fc1d087c087bf1e0c160863307be1214225944e858310ac21091570f0600d414a916d0892138c2a282c10bda09cc13880db046e456c37542c18f06112416045eda2ae10ac01a8783052a108427189d512c6094a2a2c031003e2a0c13890e913a9138e224928907bf45b43c183de88930834215842122ae1e0c01a829522da5e543e0848111c209c44ea89df039a123c9a943df839a120c2a8935286c309cc06d8900858334d42bf415d8f0610ac0ae865b2e7d0a569408f6b0c5d)))) (q (q (ReplayFast.packedGroup 6 0x37f41448495194505b60858071015e01a4183807500f6036c3e181891b42388caf58e0f02da14ec1868e1682db01ec03a8e23075a389a034c30700e2042c057807500d2036c06c85370a660fdc14a816d03124f34aa686b90e421cec39c845d033a42b428881e480d30c1c038810b015e01a414a83cb0a060b3403a80792ee637b41b48c7523fa0c021b4c07900ea140c0c48d991bea437c6f7830d8b16065a180d0bd005e044c8fb8f2909a90b36186923e852b02bc281807107960a54906923e852b01d405780791bf20c1c6fa807102160eb46f64069860e01c408580af00ea1adc034873b0e720fcc0ce8c93215a05b40f28189052901a6038810b0d6e01a49c4816d279a5534180416d860e01c408580af00ee01d46dd8dbf075a36d2034c30700e21adc05783cb00ee01d403497f102da36ec6df81bf1b6a1ddc09282cc82db0f2caa39517015e01cc0ec816d038200cc02890e4852b144422e4069860e01c408580af00ea437ca3884d52dba00bc1b481892f9e11740cb85111b4a386c70a80690b120e3414a89d0871b01ec68485bd1136183c1c68a07147e139c1314511832e01d41d68e1f0b1636a222ec0751c2238346ce858b1422289c2ec8a0a86d30c1c038810b015e01dc03a8dbb1b7e0eb46da83691b650eb63bb819714ae175c51f4307821617ca038c0af00e201dc03a807902de4eca038c0af00ee01d403c93b300e225dc057807500f20c1c1d98c751bd63bf48c587551b8a36640a88df2860f4f0c0388307054a31d418685e8860f01c403981731a2101c61d68307021602bc2b080710542140c22e85112dba470c39d97488a2302bc1e585108ac302bc08583ad112e17a435998028a2351ec0e043ad815e01d403d8079054237c2183c10b015e225c11e9334859b4d644df429594ae0f4410841979392289c1e889a0821702bc1e580730aca02e40b881750216170426984d1032e159408585c1276e1b541e580b902ea031c14a857d2d2a0eb412889b0852b15942e084d30daa0f2c0978561076a0a7c1768fa50e7245520cbc6d50796086406e81c1025e0a541da97d082171b541e580b902ea05c42b291732a92005429e82192a2e0704097968c817306f49bd81df2a0902de4359590816b4e7c4cb40af81460aac05780b5016e02e403b82cd060e042c1c689d113e628ac10886c90b96065a1c6c07700f601d403c8d090b7a219c94a85ed13890c1e52b838d140d042e1e58307059a566c04b809d014614444f986c9021517f62f18a108217028c4f98a2b0b96025c04e83cb00e601dc03c89070daa0a8438e834d06aa3c2c1dd952d12fe042c18c92fd1e2e5bac0a48e9e8a2301cc03b8079120e1b5493982a10e3a0d544cf8f0b1e560eec08592c51e2e181c79642cd860e028c2fe861f014601dc03c83e50a22194432d8f2b1e7a0b4c16683112fee230a32dc07700f2151c503899b273a20bc47f8d8513d9194605186510a8e281c1e8899a8ca30f2c03b807b00f23cfc79582d5059a1adc3ba8f331e861bc479b87531e81187e4cf8cf12fa9144603b8079138a14444cb45fd860e02741f28a571e062744039807700f208449ce83d1105e23fcbbc819d09a618f42fe98411e021754a77932b12fd17f636a807700f20a7c8318f272fee4dea2f6c99b13de44ec9ce45bd80ee01e48e085bd139628fc9ce89a48b7b470489c807700f601e49ca85b5272226fa228c3b504b50e3603b807b00ea28fc5139295269e4842183c1ad014601cc23d85a30af1082e04b809d01460f940b781730542550c074823d076a3e420d5ce97035507966f18e290cbe386a0d5c137035506de4b595cc83571e0403b807500f216942f681ab036e38dca9e820b03ca169471b820b0f0218ac2bf877300e601ec03a80792dfe50547518df10ee65bfc2d295b108d211841d98528836f06ac2f687810ab206dc1028621060e4234c519634860f01dc03a807903cb06141c68daf0d621f0a0dbc5590b4a45b43c0862f1e3e06dc0d681e509521274aba41e583ca16f44008451006216e4089807500f219c4358913d2c9a32746e6827104f237620f2c07b00ea38846e4815b194506de2d285591e3e1dcc0e092a9275e006c3c0862f03ca050465541ab8bda45b42d287812bc6187c2a881ab0c5e06dc0d781e52f2632ac25487590bfa1c542de8fb2836f1e042d2862f078a45b418381b725524ebc00d922b19550c1e0ce807700ea01e46d787c31a6e1adc6d68dbf0cbe195c6db848f1b7906ae2a880732bc61e0403b807500f21884a9381ab25a236ec6d787c306220c1c35b8db51b6236fc3bb8969065627a230fd5e3078a06743c0807700ea01e471b862b2a7a082ca9381ab1b5e1f0c63b8d371b7e36b432f8c931b6d17b636987810b4a5124a9386e08a87202c1f04137826e150c2f2c5a1004507de0fb85b48a8704dcbb085428ab754b42a2c6d505422a022a1c96514c201e4bdb41f78abe288a09bc4ef14f204dc0fb84ef147201dc03d93950bb22224447888d225e20bc47e939f137205ac4c8873130161de41e686d90bd25a844b241f7826e29445158a1100ee01ec2a181f703ce4e7c416888d0b6e295a2a1ca2b0a8a0f242a185cd12551516515897f00ea258427885cb13e6440c69d8956826f13bc09b454380ee01d44bf886f125513be2d18022839f) (q (ReplayFast.packedGroup 6 0x1d40b68a3f13d207e43e5855f144d05b603b807b02da4d043eb9139272a17443f0810b2b36563c517416d821604dc03b807b13964e5444787e106f5042e0cb810b009e04dc4f4816d0f02295c9a081f903131f7c42094f282db042c0b689bf078600240d5818914ad06ae0b6810b137e0f0c0cb804f2bc6409c27885d3140d065e0858009128106263ba90c509d613c20b6c00902162504085804f02da295c9df812526b105b6085816d26821f5c8e0939e82db04dc4f4410b801204dc085816d1232062420a899702ca27220c4c16d026e042c00489190ba21d8c4e293430d92442a0b6c07700f2042c0b693410fae47049ce87dd10d61f842e8876300f601d494a958f13f210544d6416d82161d8c004807b00ea05b420a84eb123a24c436693bc82db00240858915016a248c417905882171b540278009026e01dc03a810b123227443c0936f132e4e7c41687df277e06d409289c50ba6068a085c6d50ec6013c004810b07861054af189f3148e1b3449585d300ee01ec03a88710eda21ac3f084f32a42068a085c04f0012042c48a81e70ec601dc03a81b513361b242e988cf0fbe068c09293be821701dc03c939d104e3be205ac009026e01dc03c8915273a2462034c1370169013e0278009127601a42e98383140101a609b89e3001224ec03b807500f201a44b283e1101a1f7c0d04069809e04dc4f1806909fa26e49cf88271df229e2034c0690fc21db43b18a7880d304dc4f18009127601dc03a81a0809f002449d813713c601dc03a8a390b9a0684004893b0b9a01dc03d87d7227207da004c00900f601dc08588052272013c0348a38817b1d9405b404f8216202c41f8805238204dc00489e3017a2594027807700f229e49ce89b90656584c6a0410b801202f42718964817b04dc08583e5001202f451c41498b3e1a8205ec0bd227200240a48a010b961d94a4e4149821600240c5947d009e04dc4f180a314c2052451c80bd1112222c451879d112e08fc36393ef2e3a11bc0ce4149814601cc0bb912d2d161f0c2818205098a13d2085c009137200245118009273e20b444680bd147229e403b8079026e278c39783a70baa209c41d882f11fe1594be1920323a25de40f6831b13220674949842e817b002403b807b00d3288c2db8a78809f002452880bd1472042c447882f009e4e7c4dc404f8012294405e8a390b921d9403489650216223446784f1031651f4027899100ea01e41a68a790bb20a84a8e8a6105621b346fa80a31401042e03b9211144502f609b800900d2259405e83e5137102f609b800913c601a44b28a5100ee01e43b3939f26b256bc41391c1024a08fc41d958d0a4a2802034c00914a201a451c85c90eca04dc4f180b780ea01e405e4069801201dc03c80692f1a26e2034c009026e278c027899114a22af4a848a0114f20f3436885cf0ec64fa2027c00914a2013c0348964815f04b41004069801201a44dc813713c60f9451c807114f101a6004813713c601dc3b38225079e3fd450091c10a49013e004813713c601d403c96a10a86205a004c1370356002405b8069009e295c4ab983f12fd013e03480b703120024027959b015d013e4a88979009e0d14a1b40af80ea01e42e480af00e225a405ec6cb2afd02be2e4807700f626540b6894280e30f4c03b807b272a4774c05404f92f20f4c51f400982160024153834d0e7601cc02794c9005e348a027c07100121cec08583c5009e06fc05783b32c9a12b431e981e809f042c0388009069a1cec0c480b700d20f1403c809f009e15fcb66948107660e243aa877509e234244ab8a2b29d627cc19790ca815f042c03880090e760f140e081bf2c020ecc25680938e76607a038c10b00120a9c1a6873b00e6278409795ba8013042c1a6873b031201a41e2807500f20ef4b0583b700e20dbc1b88009017a26648498d991b8a05446f987550eae25dcb6e90df28f2073a004c06904a6042c1e2834d076e01a40c4807106de0ef40b9873b00e6002465394ba8013042c1e2834d076e01a40c4807106e20dbcb05965b077a01d403c80931b3237340048efd19ae37a41418c9c801301d4004807902923712049c73b00e601ec03c81a9231a027c04980dd2c5a06740578feb1a5a09e47d740af803e437c6b88537015e342427887750eaa1d4cb0640af80f253ac67f8f4702aa39aa038c34d078a0ef439d807b00ea01e48168deb28aa3ec40d49033032e3eb4038809f1ae202ba038c0791f5a01ec81680751bd601c4057c0af048a255a0cbc07900f640b403a8deb009a01c40578a570bfa28aa0c4c10b00e60b2a05bc0690216252c4e88189139656a44e286d10b9e27a405b934283132744034894b0b921d9403b807b13d205b60e2888d2729042e085806900ee01e40b68189273a0f44413883b08025f0c19381fd12ad062603b80792f1a25a20b6c06903ce251c03a807903fa0c9c12282bf240d042e034894b132e01dc03c978c815f3d9c817407189f64eba034c16d015e01a43e1807500f601e46f880710216383c9598416821701ec0348075015e0624713810b00e20c1c1d68e22831302bc03a807b00d201c43e197731c1e05b408581891b420c1c71181970b16161470b8e21090e384c14a81e51a350a5603a807b00f23eac6f841e580ea01ec03c8df10cda38943238dd327e6) (ReplayFast.packedGroup 6 0x438a27ac53b256d13ce34885dc89e350f40f341038206218a112c85b044913ae36d8b8289cf0364af744c985365f4491f445f8dae028c264845f0a1d139639783d91199138e363832f2ad246c434f883b118257ec37f44d587960a84a8e845d05d60f3418d877e898b0f4c40f9438895b1dac03b824b29d10b2e36d876b28021f1416588fa892b5de499f88fe8247048c7e8445d812e0274a8e834d2e1e241ca968173194d10bea1081ed085d115e15383b6885f0f444db44178d921fc21f3d625225e0c021f1c5450c7a54b2166c3391f6908a68dd82cd04510f860fa88d51026475cc3843cf86a656b21d6c89f0c210eae094823f102621a48eb93da874f54f422b4325a9d60c921c6d0c5109d0b363648b5e852f20c418382cd202508ee11d8ac3052e2b2a183c30718790e2631290e686d350649004307860e31143b18369186e46c42e485cf186245fc6054369988a0c345f083370f02600450d8baa86cf0f4c1a2884310361e842008ecb2c450cde1868be1163630f449c8127188a1d8c1b38781186e1a7c6c8833703550d9e61e8b1b049e0c345f0832b188a4d8c5d5876303262b1c1e28a1f0cee25dc6c881ab181620ec46097370b961dd461b87ff18610c3627781270fa630f2183c7d3024d0c063b292ea859b370c36f42cb8e5a1b6c3488637115622d4ae593ee85870f1429441ab849e06aa09dc34702750afe365824528790ac671a944b03c90a562eb854e83eb1a8c8ef934d0e5207d2114d1eb0e021c2c8de400980125ca2112c0090f7507fe00487b483ef0ca41978b0c83e7449c7b641e5a362092cb7241cfaad607fa0cacc3f163a1b2c3b68843240e07b4438880b0656064c1278ac9287a54641648bad024a0214a3140bd849618dc02d8e9b27de065405e41c5a8b2049a0dad00d04cd06ae3678d8c834707cc0f88be683431a74a63419d818e03249d3419b8d324eaa0cbcc5122da31220c4c329065e2c0a09bc197164e04dc62d8c550d8e06240118bef02da2dd4be39441102e0f341e7879d17722904b8e4197826e316c0c4802317de065c6278c5502da2dd41959625102620ecb744197826e316c8b68c5918aa05b41b38b74831304dc2d18c5a82db04dc62d816d26aa2fba0b6c13718b605b462c8c550c6e168c02d869f0d8e38d41978e9b115a229c092884311825a1c20386ff182e060e0f685411c6d05b662a813718b645b462786a503fa0ff419794f30d3e1b1c125883b0b62494ca0e84e50a822b74aed8c16826f1f4c62a411d846e3e7a085d0850cb241ba05ec73f115902de297989c816b0f241f3816f023a06ec0de89771f0e354203dc785302901e6150863d01d2156cbb140778d2a583a03ac125017d01a62ba815102b6336a027d33d300d0026004804f11aa01d2027c04f00ea0022027c04f104e01a402780790496209c9cf8009110e204c453807700f60d5c38787110e0e1a8c034864d219e11543b582290b6a269203cc04f104e4e7c004899b00f21a8ca7f806880f3209c027824b00d101ce09694072b5a00ca027c073009e00241fe844880e7013c46f8843102601cc15080791486179c1e18415009e0a8411f835d06ae04941a18907120a61941e6840303da3ca40c140799026013c00488d321720ff4039807907ca04a411f965306ae1c3c1a18707120e24140bf83cd248e1b64bcd86a314ce54d45034079809e237c421881300f208fc7dd871f06861c741ac83e32b1501e64098009110e0d5c38787110e0e22a403b807b13f228bc2e585b4809f00240278075a69a00243928729144d01a69cf89ac809f01a402788d5016a00243e988d321722174413807300f601d44c28a670e5601e44d682a1017a02dc1e68c852ec2028c523929513f102de3bd95a1016d01e603b8079075502f646a88871026002403b807b2c4608fcbb08129148e10549ca8a2e816f1b64a53819c816b00243e9895d0d96235440380b4809f01a402780b711a902d612280b4816f209c9cf816b135902d603a8079058501a64eb804f8fa60026004812b016a04dc004804f00ee01d405b89d10f021684034880d0fbe066c0d181ed0ba651244e240b7801201dc03a85d103461f744058069826e02d4034894b00ea01e4365935c816b002403b807503e204ac0c4819a80e320949014009801225040048071124e01d409b891900d2243403c83e1100a44e40b64071801201d4034890d00f201c402793bf024a4a7449840718012250403889271256013c05a917f09d502d63b18009026e246403480b7121901c609b8009123224ac034890d0b9202f2034c0690012250409b89e9021628fc03b807b00ea289c2af819680d301c4085807700f601a451580b50fae44e42db8a10816b01c403480b5026e274403b8075021628ac2e681a080d3042c09b807700f201a44e58a2f03560f0c4d2939d105244bc66e406980d202d20cbc1f10f9501a636a804f026e01dc03d81972bc60f0c03489c9105a22342db41978b9a01dc03a8197111e1f840d0419780ee01ec03c85b70356065c77a8a1683573a2c02741978786268205ac00900e224ac0858009124e05b444680b482db01dc03d85b7124502d602786d50f0220b49b780b480e3042c004813700ee01ec0b689191282249c9ca8071111e2444421882f016a0d349b4890482db04dc085807700f6))) (q (ReplayFast.packedGroup 6 0x47e04c816b0132002c51d80bd007e117423d88972ca20e8204cc00b013202f42488a3b2cea167c11e86a081332edc1a3800b182a173cb3a8c53147602f40c58b25049e04dc2cf83571022204c85c881d238220ec04c8b73095a5f340938bed0f0a083496391351c8e003c2ac83e881331cc41ec932b09ca22f43bd889306c9002e0058c5280af1534a9f400b8b121a7c46086c7026e02f402b800b0dae5a7490494f70a821be436c813f2a2e0a6c4b98051025a03da005c00b176e23dc46086c7026e1d8c05e8b25049e02648eb81ab102e1b4c455813f0c961be497f870317da1de430090d71899026659282912f6d015e22a800b09b62eda005c8c1147602f41e2811f0ede026402b800b010a027c05184ff164a059452192f3280e47541da416588aa0a44950400b80ae002c08f876f017a0f1451d850d02ca367c0c182a501ba05bc0cf9862830704dc08f876f00ae002c6cf850d02ca225c59284cb147604fc97f8bed08ce5a4a0b2c897164a132c08f876f026e28ec05e8165054e04fc9b94165878a05943c385571e2a44b20b2c3c5225608240b994530381002e22a86c7026e150427b86f91f321b64005812680af02f4363813724122c940b282a703061b6436d9547024e00343b48056833f0f1410195dc80af047c3b78a3b017a5d048b480572e1e0f3496a8b7325722fb20c1c11f0ede28ec05e86f925fe15045f6974122d2142404f84cb098e4b541614165823e1dbc09b8a3b017a290c09f86f925fe15045f6974122d2142404f84c72d2504fe36c86db0389026608f876f017a0f1446086c7026e04fc00e801b23e25e6404f8c9100aa150404c816f0a1e1be48cf86d90db60a940e2413f823e1dbc05e83c5118228ec09f8b25242e290ca0383bd02e63c2c36c9372827f047c3b786c7147602f405182a12386290c18d94070df6241c36c8b52823f25dc05e40e18d8e1b2c59040bd82ca02f408f80e1025208fc567963903e9047e3e980bc81c3067c07340bd8306068c070811f030604ac05e8b0302ca04fc8b68beb049e3ac20c1c2110596060c16586c701c207c405e8165027e047c39d91230496062434784071b1e20ea165c211026e03840f880bd027e05942ff819322461cec5b8421181c259dc09b41938d1e065c50c8b208307038409580bd026e1d8c0b28aeb0d9e093ca8c80e716b5038605e813f14fe04dc0b2916d15a2047c55686db13062b3a05ec165027e45b42d28137023e02f45678aad15a21b1c348872d0db6038455083d10692060c8c240e1832604fa05ec11f02ca1e0409b85ff017a065c0708be9092a1b245d99027182503860b280bd025604dc3c08763034607c4b3b808716e22ecc1e1838d01c1068e08f8be8817b0594095916d026e064c0d181f1010e02f45da41a3823e32945f5419382ca1e0450d413f82ca04fc0c9819f9162167c9b040e183e2474c070819e832704fc0738164827f04dc08f8bed15a604ac0f88087176e59dc5b9876330ee305420b86c9108620dc0cf9207079a04fc592416da45639220b2c1370346064c08f816d171e2ab40b28bda832705b40d18193154204dc2608ac08327084409b8193176508462e895c12361068e0b6811f17ce08446249801026d064e1e891f882db05b40d18193023e2f9c62497252881064e09b8763032617440d1811f2cee46c45f441a3832605b408f8b4d16de4a1c41d858916e1064e08f8aad02da2a4409b83d328822b3a0b6c1370ec605b456681932a3a29fc08f8aad048a138c5674193879a05b4566811f155a04dc0c98a7f0656100441c90b90efa2b020c9c3ef07da0f3408f8aad125204dc1a689072eea42d4567801b005e1b1cb518ad10e5a1a4436d8447117e182c8bc416d826e1d8c08f834d02da064c4e68aaf160654741e683ed07de241cbba90b517d2006c017928b2d4623dcad08bea832705b40c98b1f2a3a064c62486c702da2c7c516811f026e0d341e683ed07de241cbba90b5003600bcb518c4b0e5a1a4436d82cb22f1064e0b685d1026e1d8c0c991b11641064e4d783c303f2174409b8763069a047ca8e890705421b541e683ed07de101496e8447216a563c00d802f2d4631420b6c1370ec6047c0b68aaf0ba2064c624416d8ec646c436588691076047c0d1920717d1047e2b0816d026e150c2da811f163e28cc624411f8b6a15840b681370ec614a40fa88d70d4616dc094823f1cae05ac5cc8aa1023e2bda2dbc0e70b6b5d842a1856102da07d446a8c490b13092cab445438ac205b42a1876b0ba24d7c56745438ac205b409b876303ea23549458543159d15869aa852882db15843c2896302d915866268561176e2b4c09b8165186515860b688490a5105b6294816d0b12158407398768ac32c943658d83225e15842944589964a1b2c29496671b0644bc2b0d7af02d62eda294c4ef0a522dcc62986c7026e158459285892cce592c6c145898a5213bc2b081370ec6314c07398772361158629484ef18662dcc09b873118a61b1c5699761189a599cbe5873302ca59f4093846f176d14a63e9852916e1150e21c8c2e8a531a8c567812b285d0e9e3c283a681cf039c80e45258ec6568a281c5030fa6490455845118c8a00b41538353079e0954b0345038d461cac3e9874511aa204c281944715c1140e351872b0e8a0d9c46f44fd8d2e) (q (ReplayFast.packedGroup 6 0x463400782a3056615f438d93d101da12c41298c930cfe54ec9eb89de830f243c13140ed801e1194159857d0e364f442b4855d0afe164c36997d3231a0a8c01f901d02d6601c28484cb042612e400584d70d1e124c163962f0cca094c2f9948727ae10241fd9529030e0a640a081db047603b41928ab33122055419042c7801e1b4cbe9918d058d0ace36997d3231a003c15184650a120acca2c87511c010ace36997d3231a1194c0385090996012c15996bb09625a8c00782c785461a9a076c0ed2e0e0424a7585d907590ace27a8c93096e15c4b5142a388ca1b4c28484cb2d0e473c2d1871b2d760acc9e840ed9e8e3d3c7a98f5719d63d347898f4905e610dc0768788801f003c16384650afa1c5cb43857f0da6142435c86b72fa646340b58d371ce60a8a163d687007d003e23286d30a12601cbe984cb231a012c007915f239e5a8c151c1d11c01003e36997d32312012c09284650a121ae435b8291300e131c25c918d010a002c2ae85690ae242c46389819054608b411992b12a760b2c1ce83a70812003c17f832529d6079cc378817047656bc40585ab058e3b147f142ff8016172417f82471a350bfe2e485af1112235c0fa970727ea3f8a165c04b00250ace27a84b68533599cb0e98168477002c408881b2272237c2d781f5121d084e38f8d55293508460958ac883a311942469822809f01f402741a3a18205042b4857c83431b544d7951d05420c14962983c8337002c11d85cd23d506264099623104e318459481e7233a22f481182b30b56508a09bd38b216503be54a8b8316ee10e45b340bd8e761d6a006c4571a4d002e0c480ef00161694011800d22da2fac09b80bd116e3a5c5814189801613bc0c481370be6003400580bd17b62f9c5a685db0b2e44cc09c8b8f078a168c0758f08831303bc09b800d033606840c485db17cd0686006800b26aa2f6a0cdc137001a002c0cd8bdb0722252442b830c833704dc2f9800d001606245f385970b461a7c42b90a70d4a2faa0c4d355001503be006800b09de2fa2033c69f0b120cbc792400d83360034077818903fa019c00580bd049e1b3c1fe8327240e20ec41e88071026193c164835d010a0494b0097d922dd03be09b818900ce03bc0c481fd00ce0aac09b800d068a0f4c52c8903107242e4ad0833683130624006819b826e60fc03341898336019c12782ab07fa0684129818906720e4c7da41a180161684033824f05560ff439d91230d1e094c0c483391b223efc41d840703da056c71b84a91a01066e033824f026e02f43fa832b16de4d8c10f83c5069a5edc2c4829110765f6c1db400d801a2dc20cbc45d112d019e0cb8067034231240d1824b03361a7c2c4835d042620ec0aa94f28337204c41d88170f3a019c624824b033604dc363920f23b65c74573821e838b1a7c10941a380ce068461680bd03360f2c09b83fd16de5c941a281392872207c3d0882101d6204c47f883d288a57842008403024a1bcc0f681570afe32ac24e8f04834304dc03385f307fa02f40cd83cb2d821d8c0fe81a103462d94617834507a65c548a68815024a20ec11f8615180a028cb4a909a834702f40fe83cb0ec60ff42cb85db1242253c7c78b3f16e25fbc83d96b908d60d4c14e98668343003409b8763033f092c271419b80ce04dc5908b1f0be62c5493a8597032e092c1298fe2832f168c005406780ce2c5409b8067032e2bac1e9834500161e042d08988832f019c590800b026e0ff439d819716461a44891824b04a6062419c8eb11496084cab3812529b9065e8b6800a832711548db41838b4a4f72033c067001505261e897c081df093c3b184e281c30f4428540679d2e02f2006c067001602f40068e971641019e05e800d16420f2c518800b0e760ff409b963700ce0384362868101460a645d990e523860a84a8e956f055248f48fe830b067e4b6ca1994f723e24ddc2b7943f0ae65d6a070c32f001a2c8486e81c3079a54745d94067865e04dc05e800d16420f2c3b596630dae0a645d98c2f1a361cbc0708c512a3a25c41e6806681c302f451886db0d321352006c137001a314436d869906b6066a006c0e10d960cac09b876305560ff405e833904a609149078bb3078a0d3404c9663001a4e3c68d8fc081c30cac00585ff026e0aac39d83fd067216940cb912304a61b6c34c8193048a3efc0ab86e88133091419390c880bb477c46f884311a642e446a88272fce44dca1094e3240601740e882ff01de149c6ca400b81c205245b8800b2222237c5b8809917d20d9c09b414981320524070800b03ea237c4218be9065e10041e6951d17660f4409b4149813200fa070c099007e026407080bd047e439436a823d311a436423d8787023f4e0c0a440e18342002a05fd0cd03e9026600587d301325d8405e8099041a1e1400581370e4a0f2459080e10d460d8c19486d90db6293c628925f0a8218f4055958322f65e6451b92170d85026604c8bb3017e05ac5b88b21001604dc392934d11aa204cb5040bf81322ecc0b58b71001604dc392934d11aa204c05e961125bd0266005813701322c8412286a31cad026600581370d46002c05e91df22c6395c46a8125047e209c05f96630d02508a005c13718a601bc00580bd023e2dcc04c967518a6167c0b28bed2ce251020b2c785041a4b1c89a80b52485) (ReplayFast.packedGroup 6 0x27e1f9809e81ab119406a86d301ed0356097812d00ae01f405188e6813f0e6c587906080af035407381eb08ca1b4c8089807078a003c2be91750e3615a404f908b00ae0b0c1e78c7125aa5f9204fc4650afa1c7c3699011078a569404f97230a9a06fc0b78dab043203ee15280fa83d7119406a86d3300e04b4097818f08d6278401984cb08c6329c69740f7825e04b407b850e831f04bc23286d32022601c1e2800f0062015c16182a7079e4b542a540e781aa0f14232901d0aa6615c09683fb01be0f3a06ac38308ca03542cf901d01ce513caab97fb0ad204d206ac6d3070617cc00780d5121e063c1cd945f042a3dfa0c7c00f01aa0e0c487804f2bee119407893570be60e64777869f210a063c25284ab2e821a4c744804b01be103493c418f921e17cc160983902a6352a076c00f0d4e1f941cc908481ab003c3e984650706469c00598171a365cf409b88d501a3204c443973d15ae446c2a08509097216bcb3d87111ff22b12027cb8118be30fc3e48ade80932d1c9c996ea80570e646bb400f805603b4007917f007d003e015800f01da0ce42a984650016013c10a803f04a6168c16080d100921a942f981eb2bca0dd44ef404988ca013c00780ed005600fc2d191cf2d0e1204092855305821c6c129821500160ce436985f50be607ac02440d181da00ac01f91cf0e36013cb4384810e76168c232957d0ebe550435285f4809f002c3b2802b001e03b419c85530aaa150401f82532d0e473c2d18125025a04bc38d85671122013c0f680d50366488c10c97ef01a20774bd9952904664c2cb21818f021253ac93a85c9228d063e2f9825304a2343c7f181531d85013e015800f0aa603b42328555007e5a1c8e785a30be604bc448812504a6002c0c781eb2bca520402790b104760944687815b1fc50946129803f0672346c758867d0d4a09ac4ef423b9eae3c4c2d68f5083d70ce408494eb2e4e17647c78f6f0b2e2c020c7c02b001e154c0768555007e5a1c8e7812f11221c6c2ae812504a6002c19c8541097213e44cf818f021253acb938c832b7a43aa0c7c5f30b465794a4081bd0ee245bc7cf80498092343c7e0827d1f4d03b6015800f0aa615542a0846526aa07ac2bb8a1d22c203b40b583c9031e002c09282530be608ecb83890f1a1e3f8c0a9815b1d86488c7ab423b8d4607d446a8813064a44742cd96df192e2eba076c00b024a5a1414c823b0d4607d446a888701da0424a7595450bb24882076c00b0aee157407685af09724f3a11dc29900161d9465997072a3107ae1c1800b001e12942c993550056154c2a0816b03d632ccc3783e12dbe04220f5c00b0eca07ac2e491e9001617243b2890f234107ae2f98253064a53ac0f3881b287a237c0fa890f2cda1a7c7f341d186d6257a015c465001e154c01581d10b26129c2d1848d094a446436b9807073a5d9411d847304a20a8c05084fb2162422c9e981ea85471cf41ce932529120b9447093a303d70a640f542519b0e4c0211dc215073a1f946a68f8129fa0554652879283d7002c3b282150be6066c7bf81eb2109074601584650dae601c0078a1d22c239f4128950b08ca1b5c0079161143a00ac12893610aee1c6ca28804b00a20bbc3b893cf0972154c10a800b024a15742a081d1073a45bc11d82a30ed617245519817293e2b62151c5af1112221c897889d0bd6183c53b86128477346c652867c83a328749b0804b08ca4f3c25c8577058245840058765024a1c5c2ae800f0aa61d7414c823b0be60742128c5770e361b5cc0380a3079611aca2882508057119436b9807078e05ac0158577218a0a8c051846b04a2108c861983685470f1c232816b005615dc86286d722c24c1c00785530be62874092855d26aa0b049b088e10532012c17793cf08464c2425c823b03a317ac05c890f0b36066a05cd07f1a96056c7bf402b801e129c2c983c70dae4d542a985410056028c05c849103a2243c68d86a30d8e559418d82ce8173028c1e386d708ca601c2a9854d2746117cacb80b9025a05c419d803283a3028c1e386d70be6124486282cf08464c24c1b94810d2500ae007859326aa154c0e8838305324c1c0cd96d70055066e151890e80571194007855326aa129c25283c70dae431401584d700160a642f982b3264a0bbc25c84232612066c70395631a9641a42b190fa856707442b8848108ca003c9aa84a7094a0f1c36b98072bee431405093ff02220accb5187e4856742146b78f0f084a053c7ca41d188ca003c2a993550b26129c24684a5078e1b5cc03854d218a00ac2a093a30afa002c14c93070aba1c6c2b481d1121e066c25c850f01424ffc2398fb283a317cc35181f511ba22840e882a3aba2346a0e8cfe71d3235bc307814b0e86465a015c23f11c24e8c2be85f30aba1c6c01586a301da42146b78e99084a05547ca402b8532002c36b890f033612e428782d325e5003e232800f0dae5f4c8c6802b303207442d18e0084272b248988bac805700ac005800f0dae5f4c04d80a108ca20cc25c980729ee57dc00982130b46167c14c84c70c7a5a8c18297190aba09aca34823f0336243c35180ec83371d942d788892272235c0fa89b315be317c8988bc481db002c3b2890f1a361b1c0cd402b88ca4482007c4652242003a00fc01f005e00ac2299506801f119436997d30a12))))) (q (q (q (ReplayFast.packedGroup 6 0xf2496c88f72656013c05f8bfb00e660ca05fc093178a2b7c0959153225e02fc04f8c6d2cf2360a05fc163013f024c5e2809f0362024c5e28c5f009e2fec039800b187e59b46368763017d027e09e8ade8127027c0498cb2813f027c073800a813f027c56f85cd18da024c599804f17f605ac4d18b80813f30fc0278bfb00e6002c2af983302d62e046368a630272027c62f966d0b2e153c8ec8541079a4bbc2a38c22813f013c5fd80733066002c0b58b81187e1e144bb81651846164c0c785cb02c2436a049cc3f009e2fec0b58b81068a039cbb0800b0daa0a84636872f18be59b404986d90d7e12e4772863513f9024e2af92fb27c223dc0b08887048649ca027c3fd007e024c636804f15be0344005809f30a1024e09a8c6d01e20344005804f15be1734049404f809e060e1fe803e809f062c068800b18da060c0c3804e830731b461f872f01a260cc8a288f711fe204c4218401063604d45319543238608fc22e9623170104d606883fd18da2f14a5a8347187e60cc3979101228a0c6c47b88ff1026209c99f91d72f1e2b7c11f8291055a2ccc1e5928e81ef452ca1c40bf826a02fa073c0f701ce617462f80d117f631b43b18adf03d604acb75967f17025a3cb4140e798da03445fd80e701ee2b7c0f587632cf2167cb75824902d25cca068c0d118d9039e07380f798da01cc0688bfa80e701cc1fe80f7034901ce03980f787065d8462f8c2330a2060c07b8bc480e70f245318565035e2f1455e81772b6a5b9cafc8072835f317c1c181ae834b2fec1e48b3303121e141068b81068a0e64b50842d10220f3440e9439187d061e2cf8adf034a15e40018186834b2b7c0018c230b9604943b29851227e04d4a8c8343178a08fc729416395be04ac3b586c50426002c0b18bc51aea2fec0f881c716660aec0d287db0fbe0ae20e3c6c51aea2fec0e3985082c7002c095876b22a6058c4089139187e60cc4ec421395be04ac3628c6d03d62f148a988131076434c5fd9107196507ae659841530a1071e04f8c6c827b0d1c0958359103222843ef8c5f22620dec005816118be30fc2cb813d26f506c6001985083132fecbb081b10bfe167c0c441b197f61e141e4925f1666002c61185cb02d60afc5e241afa94a308c2e796412879013e62f83fd079a52d41e98b81069a54240f7800b02c2013c61f9211111e210cb74404f809e0ff407894b483371d8c2e485d9297e239438291391171063e61f83c5041a435cb0f9015037632dc9b38b81024a597c1a283cd287234fc40f418998be31b42b2915b242604940c4881122a62f141e281772e220f3c9fc4189987e456c85c872f03120f141e481af296a537a0c4c56524264d2453186a103122f140bb83ce8313207485c834709ca2e0494981272ef252acbd48bfa830f298c23d41838b9e1d9c2b281830b2628142ea937f097213b422a81350af9060e2b28579026b049481840f794c603560bb82a107ca35449a5847125a902fe2eb85972e06254c1e48bfa813f0ff42d3818b013e2f141e186d70542144409f80f12e2602fcb5540d181a20ff401f80d501e30f341e9951d1701035606a8adf0ec6476c4218417082a308a06ac3fd07c903461fe8bc51796034406a40e782562b7a06ac3fd1796476a068c83b1072209c85c9779024e18f42b288bb17021cf4b8d8343187e0e943978161075e451205fc72f187d027e005839f15be17343204093abfa30fa038c0712fcd013e1938b32801f0f0cb2d926e800b003c027809317ba45b400240938b9e2f7c04987090561024e8d88bde809f013c5f14075a3ae454c11f8074809f2f7c3a087d317c500165ef824b060e001405f8be2800b1e041838bdf0496013c2d08005024a15fc2bc84550aba1c5ca3b90d50eba22944568b4b2172206c8eb8b8d02562aac1e28093079a56845f2400597be0014125830700062f3c3668a6c809f1d8c5f2400f979e000e02780030b46008c8e78717001e060a027c0030b46008c00783930006168c011800f009e027c1f9846501e25a1c09791cf0e2e55f43af90110d4a2244c0c848f08625fa4bf78cc5126e2cf45a282730b2e24ba04fc0032d0e04bc2d18023239e159c0c78eff2991013e00185a30046003c232804f072655f2027c0032d0e473c38b871b216e01442b485a3090204d423282c10046003cbe9804f0d4a0e4c87640578e6e3b4a027c0230bea0e4ca2894948007003c073804f0fa65fac04f8383302e5cf4005876508ca000c3a3934511aa1b14068404f801e039c04f804f0d8e1b4c1c1800b00ae027c07396670eca003c07b85930336233c06a888104263ae4b7d8a9881ef027c1c180e72cce11942bb8a1d00261574025850f0972061c00540f5aa325bac07a40ed868e2f32073c6d3203a1b84025859f26c2027e02b800f08ca03c404f859f203a154c89a9857073606c41f98b0f1eea3b9c0a8905e81ab079c5bd8c390696319a04fc38300ae119406a857d0ad2003c2f98003013e0f2414980a30aba15fc2c9800b01ce1f4c09b88d511ba235c44388a101da0c04362891681db06245bb40e7801632cc10b80e703ce0d1c0e38b7b295a319a073c76512a60c045d693651639035602b8383001e17cc001809f0706000c2f980d50da6003c23280f107323bbc097901101da22446a5814f1efe06c41019063084d) (q (ReplayFast.packedGroup 6 0xe44b3422980722dea10fc0391805084e01c8c2a83eb00e45e641d58072311a0e1c03918cd067601c8b88832f00e45d0419180722bea0c7c039168d062601c89ba82fb00e4579417b80722ad20b2c039154d04de01c8ae4825300e458e40ef80722b2206ac039153102ae1d995ec80eb5dc400540738aca002a032c34d0e4101761978b5680b3151c0018c20807303543e9805d05620f2c36a80390e821a8cb3088d51026209c032807300ea002c3ba878700b22f1c8a981251a25016606a80390fa602ac5e193db17260cbc02c40ab80ba1a8c15883cb00721f4c8eb842f047e2fe4c3d95d900b2175418d88c280eb00e4351966111a642e446b80d50fa6084cb648c2518425de45e940738796028c87280e72ade095c02a805103120a4a032c0390d46598446990b911b61e7446a88130562035402e87d32ec20194039807504862f0c0f39701175101d641388130562035402e87d300ea2f1a039c0d50fa602ac11f807323ae2f1a039c05d05625d8435180d500721f4c121817a80cb0174158976100721a8cb3088db0f3a03543e98003015608fc0398243178601940f340e78daa1914a8b829f099201b206ac0d501ce059419c40e78072017407780e70e821a9c06a82530732414a073cd9704e248bc98b40d585421b5402e818b00721d043f286a707be0354b3088db0fee039c96f812918ea023c1d04129847e0a84155831b06660b64145828f127e103c704903481cf1d0401c87e50fa6598446f86a70daa03bc02e83c5039e0e54073896d09d62d448448a6b1c3103be02e83c5007205ac1a689b5026e04a407741378e8205ac215412987ca0a840cb845d120e596c8e181731f4a29ac91e9301076a47c475440ef82d6112202ec0390fa605f402e8c3d16ce1a6c0c891ba80bb05f402e82b10daa00e43e99107000604a411f80ef0b2a2ddcc148c5c81df1f4c0be813711aa204c0018129047e0ac436a805d220e588c077417d80ba0ac436a87d303ea05ac46a915d220e000cb2b83aa80bb07d446a88130d461f4c0be915d031e01745c991d7032308fc001812880bb07d43e980390e4e01748c88003173a6094ad1405d83ea235440986a305620aac3e9892d154a475c120805c831f1f4c5708bc71f1a31020bec17d03ea237c42187d3056254741e6818f23b62ff20c7c17d056254741e683c3054207d446f88430fa600e436a83f50db2545cb70831b080213f45fc417d8fa6140c01c8b7f0d36000c09497ed047e08a20bdc21f00ca2f0a07dc0db01f5027e194832f161101969ba8b9c8073000c156800300ca25c437280390c7a0f0c150809f2b021f4cbf58a7515064f2406a817b0a062e0c5af97ed0a4905ee53a863d15064f2406a82a112e254b41e186d502f6470cb709329009a08bca6b8251081219ac767417b87860cd4a6992d502fa0eea04fc0ab03210196001803900ca0f1c36a80ab0bee027c35187d3047e01cc36a83c70bee08fc3e9817b0bb646ec5bb417b847e1f4c8dd8b66813f1f4c01c97eb013e05ec0c786a30e8a2374450819d07b22d7c2d98b66833b1f4c5ce85b31751063e351950c82f700e43e986a31442543204fc7d3184a310463096550a8e1eb2032c7d300724ccc032800b0006027c427850317062d7c5b386c92bf9027e00180650fa600e411e817b2666027c225823d14ea1b5431e86bb21be1a3438b811e82f718f46cb826d0dca030a032ca750c7a019412a84bb031e05ea032c0390fa64ccc032809f8db20fd43e98bfd0d464fec6504065807218f40618d970daa29d414d82990d7613440ce87170e46019434387d303aa140c04f8b4317062d7cbf686c90385075631e86d50d76134ca8b8a752c8901963e993330e821a3c3a288d511be204c42180650eea1e1c96888f301ba50fc0929602833b18f401c80c31b2e1a143468e7303a901968ed809e8073000c156803904920d3453a800306a20d0c0fa88d5104e204c46b863d00ca002c109835706b208fc09280ab02520f2c0c8829305220a6c04e83a929360584273819c84271f4c5ce93db1ded067653a819d0daa18f49d39649099d019601c824914ea1b540018351069e0d0c38f81f511aa204c8838357047e04a49db88f308b60f2c1ab8359047e0494032403980060ab41248351069e1c7c39e8213015600e48f78256842709241a687d303ea2354109915d08960eaa109c249069e1c7c3e987412cae084c17e82ac84930924158c003055b1d043dc803e8493000c12442a38e4254b412d8251089d09261248a750c7a1cf439085692e36159c069823d006604a49e5805121190a6616883cb02510926001824884a30f0c12d82a1229d092631e873d0e4207d446a87d32e36159c069800b2792598c3b283aa8487477c46a88271026395c03a9820842f5b1c00540d38aca159c38d86d501a611ea0c8c6d505ce0644176421382be02aa0f8d3c72d4507ae09293a4838f4e8c00541b1a2861c820d7d18d05dd0676062819c8313062476b80a104ad0696c03908a831f117c14f88c70065062614f88e2830f1bcc821416580061ee20b1c5c1001504f69bd800a826b18e421d8a0e81e3115477b95770015039e5bf8bf906ce31aa068c6d51f6502fe3628fb2813f1f4c95540939f0a427a039d1bb1705013e04f80bf009e2fec1068093178a31b40c48b8107b2) (ReplayFast.packedGroup 6 0x66a04bced511c901e619b80790f0e0f143ba809700e60f84005853504ce20d41dd82d5037901e604b82f305a24d2c1e28078866f1d9404b80390146084c366833b05e60f1436a82a1120e0eec1a183cd07421f4410f823f2c2e437204bc0a305e605bc0bb82a10c7a1b54074952d0d82025cb0a8a83112d0bce01c80a304261b3436a812703860b4416f863f05e6230445393ef047e436496f878685e70a841ab86d50df2628436c831b011f023c92340a385421b54051897718ea1e1c20582f285bf151c0e142c582ee0f8a131c3c330ca44240898cc284a3070c15f831f0451081e274931923ea23b20f1c0d90192033c6394139aec201ec01c812706963ac2056c1391ed61e144ad859f2f2a02b209cc139007a1e14318862f094e0e646bb83c903c64c9cb86800a83c7395449a813c827348dc10383a9073210a40f1813c807b05ac131825100f61e141cc82530696399c3f78ebd027208344bb81770f8e00f407f83948273035409c80ee84a30f0403d878502d6497c12842638f0a081c1624251831600341cc82530696399c9cb8dd10113098c1939445225e094404496eb0ec608f2131c17d01120aea128cd83042508461288191156e04a2107c36506b100de1e4820d0f0a0e6401b4167819248c201bc4330eea03e416f8036815b15fc319862f093a33a4655407b80f65d84056407b824a4e9438d8717211a167c234807b041e081c01288910ccd01ee9d285690b3e42343c2807b0c6612749158e54815b04949d285690b3e42343c280ad00f618cc91585e0815b000c092908d0b3e0e4423480ad0bca4e940398765001a1c6c38b803908aa0c943c2841d0842081c1088775004a0cdc3568167047e1162108c5e5041a00341038411024a1e1410884250b2605342bf8579000611a423084550aba1c5c38d80732b3e0c9401c876524f2103439785e31366573c131887d024e12e42118590884b08342f281250422003410384110f0a000c846846908c24e9419284550072157438b871b00e6567c3b29279081a1cbc2f189b32b9e098c43e812709721634211c6c308da258cc04440d825604da003c40d08d2001c21180212d61108e242840d0c7a105c23480070d1e103439c868328da1a22003c40d082e1ce4010868f0e365ab403990b10ede121400384730d061a246cb8531062e4b3a20dc6c70071105e34f8038882b092c01c440d8fca1a7c2d1840d00061a6420996cb004615046108c5d18d62fe436485cf0ec64c04b85832f03fa3dcc36e90dc881f04940a7c0730af101a603485751e1a053c6b6440d893210343f2869f0d1e58d409285e50f021a645fc940b18d5103634787e522461cec34c869f16fd10163108105030a04f2200c1df26190ff6295961485ff0bfc0e185d703a90fee2e485cb055906ae15c82130ec606aa189c3d906260f840b1802d1fad0fd6039816287d30f641f143e58b4e42f2005c5c300150f8e2e2800a87c3171c00543d9899a002a1e3c4d1001505c60b8800a875f16fc00543ad89a6002a1d5c5ef00150ea62f8800a82ff05fc005417782ee002a1d3c56b00150e962b6800a874329d41f142db83da0b6a157c34d055d0e7e03e845c816b080c05a40e994ea03a21cec6d308350e56bb0974a87235d8431d40fb818e03ea05bc07f016d0d8e36a83de86af0f141b143338b92571a157d7dd055d0bce6ac8c8481ef036ca9840578a8e225488f89fb11810036001800d00ae1cf4199925905e5015e00180f70ba60e5419982bb00ae0e4445d8811288d015e00180f70ba60aec1a282b3072a0cccc2d8399288e59dc095813910220ac471c881d07821f04240943900ae0f346658d271d7a011413c8cce81ef000c14983330aca0bcc3b5835701aa03dc0bd80390d3e092cbe3864f102e5d8407888ab124a09421abc00306ae0e4401c800305260ccc2b282f30ed6092c26d864f01e10d5e00183330aca003439e863d00c903de1a2800301de0ccc1ca83d3098a204c1ab8359047e04949d191d101ee0594195989f04a10036093803900060e5419982f3073e15941ce83cd286a167ca27921308aa1184a0391b71f3217542a0862b0ee200321cfc00300720ccc2b28395024e0bcc2cf93a5289e11548db8f990baa150421f937a873b604c72e4395826e174c1094391832e174c0b2438da65a049a179c00305e50e0e8258f310b5a41321bdc24515f10d9e87b815e86cb0d1c1a2818e834b586c67740118786144404180a109fe00cc0d2811300210d8e1aa91d486b7164cb81417582ea002a027d37d001500e601c804e81eb00e407a40ed807203b2024c039009104fe01c813e842300e4108434f80725ed20cac039032900d601c8034816700e405941c980720722093c039024d0d2e01c9706869300e44de433b8072531219bc0392c090cd601c9878866700e4c3b432780725292192c03930a10c8601c8cb2861b00e4a8d430b807251f2182c0390f290c0601c8ce485ff00e4b3442f380725962173c03914050b6601c8a5285a700e44f242d1807229ea167c0390b390b2e01c8bac858f00e461c42c380722e5a15fc03917e90aee01c8b62857300e458842b380723032158c03917ad0ab601c8c1c853300e44ff429380722afa12ac03915b5094601c8a84849300e45aa424380722cb2120c039161508f601c8b3a845f))) (q (ReplayFast.packedGroup 6 0x7d40b5809c82330464006812180de00e208cc13900ca049c01c86371c6a105442b88ad13ee0d3a077c20300e643da050c13701420952074c0d7229102a60e180a9045103960f38547032d0356a58817c81430354077913302c9026e1ec86d307d20f8438d918e80f301e40f340958ace42c40b78773079d01e60fc816480ab340c75e814b1ccd01462d68f34809b5b8411597fe80370c1c2f19768802301e4008834d120e006c44b80550226014402640558036470c15083c30022596c44b951d069a241cb0586d500f201541b9923d286603941b340558036470c15083c30022596caad805523ee395202ac01b112e08fc8e18011069a241c1e182a12c16547436a803900f2003408c83811986013402a82a9040a0c94151863d0d4e1f946468d8c803701e400d80a1012a069200dc0790022006c1a6890705420f0cb2d86d507be0134090811903e211fc7d2404d869a241c15083c32cb6582c36a83df194e11447d280e503e1006e008834d120e547415086d507be01e41b9801b0226098c0258ce1075e114200dc011069a241c15083c32cb61b541ef8079009a006c017817f0136029c064817281371b541ef8011009a00bc1a689070242006ca8e82a10786596cb05807901365c3c0d084c70d7e14c429d86d507be5a8c9da88330f0e0dc401c80e90c4e472c353988a81d318b4250849f09e62632026c2a100f20f0c0268511148632fa026c34d054254741b986d50546329c026800e802301e400840c385424c8c1aa85e91cca14dc1e183bb0daa03a466190e107b25db2008c2a10daa0f7c1e1820b0e3a0d5436080c3077608bc00880c5012a330c1d69406845f0d4c38f815f112d030e150820b0e3a030ca9686d50d825d3c95380e9002247f48e140118daa00440d2420b85421b541e182e1120a327c063974906325db48e186bf0023132c008420587b21422024c00d20620c340244203805a0d4c88b822d30ca330a0decd5f0b5a358a0dbcf8b1f0616b478d418386020b9a09fc9f12062062207dc21529fa236205ad79d2dde53ac0fe82bd06f502a68ce8501052204fa04bc197010b1054a1e4065812e000c054803900ca05ac0c180fb016a1b3c1e28d3b048e0f9c042812502ee06fa07dc0fb0b1223020c1c06502d608a401c80a9049e588c03282ad05b200e403c912f1216060a052c2290d9e34ec2c4869f0652230405284e90dfd065604183e081f70aec34f83fe816b01e41fd89f10305027628e819c80cb01e401f81b70da602741e2876f041a02d40b5813902fa18f4032871906a6343407d95830f6e48c207dc20d00f20f1430c97ab076232dc0ca406580f206dc36981bd02d604e431e876f013a02d4106806501f6080cac1930f073256fa101d231232614f492286c30766597a0bec17d0c5d06f601c80a9049e06dc36982130d9e02743b285cb08b21efca8c41b7a1ae025a0b7c033054e3c2c0b3c6c10a6e5852032c06521ae02740b7803880cb01e404e803900ca059c0b78195841a40549d7958282df0f141dc83cd01521b3c03c824f032a05bc15841958ec6172cbbb81950009059e1e28079037901961e283bd07720c44bee809d00f237fc0b3861d25a2188429c80652b5646a42574065878a5f741dc83bd062201e404e83cf0ede37fc0b3820d07f20cf430e94f12dce06dc4f086af0d5a0f14bee80a903e2019409383730db60ada0b3c1671df5027603c83c5013a5f740c1409d878a05dc1e7809d00f21c7c1aa83e1010600cc0deccb7041a00fa0bece47246105ceb0a9432815301e401f8037815200e403c816b21ae1b4c34f82b902fa1b1403d8399006e094c1a5834504421f1c6e8868b063613a479240a980f208bc0b980a90da6060a0b9c00300f2090c2e4817302d605f418281290abe0a520c1c3c502ee01ccada83c502ee02741e7969b2dcd05ce03c824100f2060a0b7c32b077a0ee414883cd2151030636c86db09720e32054c1770152020c06080cb019a033c77f82c521ae17e2054c3c50eea05bc86b8173079e0274054871f074a0ee41de80330622609a054c3c5033602741e7807900160f8430d862307b206f40dd8cb7255202a495a80332e9e0444a66843083371c6c38e8d6907c105ce1d5804e82df0f143ba817302de0f1c16283e10a7a60720b9c3c5054a0ef41dd871d2a6505be04e83c5079e05bc65b92b5280e00cc1de807522e64e020b7c787015f080c1bf409d874e0eb41f0409780f200fa047c3c52d8205dc03983e1079e56d41d694c880f30f1403c97611dfe025c0b78173015e02ac1d886d5013a023c1f6839f238647dc19f81c12f32329c9238fa50b7607c42b8955c811f1b5477f97492372023a057c0792ec2025c1e282a1076e4c5c38f815f013b1b5477f820b112d025e1e2969100f25d8477f83c5012e0274ada80a31dfe0a84923831925b5028e016811e813b025c03c97611dfe0f141029555196e02bc01880792ec23bfc08f40978e3e01e4bb08eff078a442414e82f1013a42c203cc07902ee0f141509273276e0eec04183c70a8a1e1a03cc0a307f601e401c86c7012e1d8c1e286d50542241c1ef83bb027e1c741a683cd0ab6141c1284097814601e40b0809700720fec17f82c710ae4f842378126812f172403c81610ec6028c192819b0bd21b6404b419b81460c9403c8161079a) (q (ReplayFast.packedGroup 6 0x172c89f943d024a00ac06993a481130194001807b038603b42cf807103ea0c3401c82130d9a07541688073081e047c89f915310222074902819d252612b4093407b80ca0c34001821303aa01ec2cb861680f707f40384075ae5e01c600a807100220b0c03a817b001a00e400182b10d9a087c3b18ea080eb00540388011058601d400183470072034c9d2944f024a11541104075802a087c15f80030562173c0388011058600e43b1947280e300e400a80030562087c3b1824100e201941618075057e173c692881b26d501d600a807100ca0b0c0018005043e00e412082d3049e475c408881d301e092489783470562167c73e890b1f8a01cc093938303e101c600a82410072000c158821f074605ea01bc1d507a20b2a01ac01500220c340068071006a00dc0fa95fd059501c600a800502f6087c20f82c280af005417e4049802a012400f82fd0079012603893a500ae012401c812522a644bc00182130d9a03c426d4071800600f4069801e80af007c01e800301a6000c1928049003e00f40328039002a4e949c1944f024a115423091532062205c4088183115642e408f84172a02192409386d5053e5a8c5878d8a809300f400f83cb00ca0c3401c81f50596015c02480710b3e01d42ea85e307ea04f4039814f035a039c9344075807200f4032830d003e07d402b804900e2049c00180d30326513a038c2cb024e000c0cb86cd002a0b0c0f3834f01060d6c20c8655297a034c9cc4057807a019400a801f0796015658783f3002a0e6c0e48340809300e4125803d00ca01240018196809300f4032801f061a00e426b86cd0092034c32740498d9a135c0c488471216085c041403fa20201c42ea85e302c204f201ec015003e00441868048806f1db44178847225e06348e94035802a0044186800d026e0c2c0b286d501c100ae11e824f0071007e01f8015802a00ac00f8d750daa00f200fc09d0c7a007c0158073002a01ec01b8313064e003401a4037813a007c0158073002a083471680ad2526047a01ac30d016500ae00a97610eca00d40158037009300348d88038805700d400a802b047a178c0c8878500f608448a992f1225e5b2415c40358092019400a80490f0a4bc400a8049031600d4015855f0eca01ec19382130692065c397832906460d741a38817102200e4405879d0f2e1a7c26d82c90c72086cc5e86fe80931d9400a807b001a01240b58003064e02ca024c003001a00d400a807b05260aec0448d3a806b005403d86d10b961d94828402b8eca005403d801f0252000c15985cb0645007ebb0801580060c9400a83fb006a0c343b680391036079200ac00300920f24039938300ea00ac01a801f056a027431e801500ae00ca015c175025a5b9a00ac00300ea007c01a8327061a0054092802b01ea083c19d80a5010500ae024801500aa0f2401a801f0ede0284062802a81431dbc024801500aa000c03a8035003e0f2478f81710055015603981a7041204f404b83e0802b027401a801f00ea0ad40398049079203ac9c180032dce15f42bc89a902e2121c250801501420704104984704560d2c1cc805481431dbca0a93671ab90056039857d0af212840249383079201d400196e702e226a41818035003e0ad4075809d0eea005483183c7015e037416e97d9131a03e437b839680eb01241e4801f00e603ac9c1809d01420494207857d2886128423086d5002a0f1c03a803320c602bc1cc8e5480eb0f240ba80752696025c0dd40a1806a007c1b280030daa028419d808306b2029640890b9238202a42e782b3265e0aea050c03500060c9400f8365061a44fa024c003006a007c19280a10256012204bc0e90f15020e0f385cf032d00560398014806b000c041801f006a01946778363013a18f412d89710db20c9409c8065001a59f48bc82ff079a01cc1d689052ca2501a041c3210006019400f800d00720d2c34f941d118206ac041806f0479020e01c83ff0149007e0b5801f0da60274041800d03060fec03993832d4618f402bc46100ad020e01c830d2361015e1d682d6803f000c192801f00ad00561fa8fa90029015e04e8003012e015c04180732526057c20a8fc8810701cc949873d281a104c67887d906060fd409e8113010614ac8cf8935263649a4a299409247610a424681b106f25fd202bc00300ad025e001809d012e0304a068cf100ae01cc1fa813d06061f649498083126a49a4089812f091a0744a83409780060c9400fc01f07f6025c09082de803f000c192830d013a1cf40398135038e049409f863d0e420d0c00f96cf001a44fa00fc3ad003d04d604e846902690306001809d00ae01cc20492f50182164c2bb9213026b118431e817281831054039809d2526057c7de8fd3000601cc04e929302be0c9401c873d01820b6415681e709b650f422a800d09c206c47ec83ad2d9d03060018325018204d4a1e85cf056504d617b8003013a0c9401c86530182475ca1e816f102e204419d85cf11f222ac43e869f06621cbc2ed83dd0532177c325813503fe337c38640c180060c9401c830d032e0cd42824057864a00e417f83fb012e1054a1e81e7059607d419a855f0b2e015c060938c82e701cca77807f138204f20b7c0730c9d04e60ea81c3026e1f240ce41198ace15da04ec127007218dc08c8e35082a1b1c456881b23ae) (ReplayFast.packedGroup 6 0x24c035800d06d604c409ac5a3096d04c6038942700a615cc0f84127a0ae0a1c97c8fbc8243003408180fd01261d5c352812701da04841ba813100e201ac91e83092ece09bc2b98031309104c682a81531dbd048600680930eae0482095c3612d762422094ca830905049e13c81032ede1a3c9d480710d1e049c37f800330f5049e006868f0dfa1b6435290af0dfe0d74409883b23b60f340938c6b16624d8c2f48bc2824f1b6c00193fa820709f407e8103001a4be42d18120820703f414482831fbe3e8c093803108c2040a093c00d0d4a024c3a9874f0b463f6c093890906ea054c75f4127801a01c4049956d0b4601ac2b996bb2e42120c1b080c901b20dd410c95e4824340640ad81531ebe488c766411f80e20e4a08ac48301b609ba081c00d00d6024c14482831fbe3e8c3ab874f0d4a09bcab684af01b6113207ec00d0b46053c07e8e952c6a0e1474981030d3e31042ec8c348207178c2eb869f18c103f600685a30afe128c65c800d0b4615e42b48e9102a603949128e3e81eb01c408140ed80e203b2078c07103690016038800481db0e4c04940eb84fe3e8a073c0e720360a1c1428d1f222615ea073c27b04f209dc6b2911320ad03960ad81591cb1038667991a31cb1037603883688017002c1f0853504cd0316006807106a200b439d826f07165e84bc340bd8a761b9a049c00d0126351c05e8f7b02b6037205ec00d00e203840ed80931a8e520491181411d0a056483c85a5042a5fbcb8f903f001a01c40498d471d0a056483c85a5018a039497380bc81cb003401680930d4a09bcb3240e1801a024c6a38eeb02a603762d190788127024c7bd80ad20f205440ab8eeb22a23a12049c00d01ba024c038800d23f6463410a97ef19ae390cb6981dd017a1a9413a40dd801a01c407e91fb22ee49844488e851dd63f2400e814d20f2169425597ef20fa09b413d8000818b01c40708f7b018a5fbcb8f80dd207d038603581552dea478c74240dd80d6599414195811f91031600680938b42003483c96d501263a148f18eeb02a2054c6a391fb1ef5024e0ab8159029a3dec6a391771dd501ee0498007018900ce0189407053a4c8a003c00d00e602b49098577029e001c8c6849d23f6224488a91e51c6e45cc005811323860602003c071001a01cc056857708c2000c909814f002201ec0038489090a38dc53880dd0ede1dc405387392a2a23840198dc1022a19e2053d2c3014d037600680730aee1184a6781cd014f324c1fa407b801a01c403985770006484c0a78011042a4974b138d7900f645b49ea88e1026212040b493f705ca0f84a4a86b92ebe5e12003c071001a01cc0568577000e29c43c0985f0711001e0068073015a15dc0a780a70f0210d471b985f000e02ea053c073015a15dc909814f00e2003400188e10262044c09e917301d25034053833f28760b9446c86a52831031604980c180e202b40a7807324260424129910f0aee03040fb833929ea020a060c00d00e212748fd8e37222629c40fb8f48816701c40fb82cc815b168c0064093801a024c2d1814e812700340568092815f0034056c5a30153003403880a50a4201cc00880a5013a0f2c09786a1001a01c43b780a10e721cecbaf81cf2f46624c11698891d9e5c7c21840a18ede01cc1b380a0814b00349db876f0e960292050c23901410296039809d079604bc0088367014208e435040a180e249bc17680e901be002a04ece970019024e038800d024a01cc04987810b4215dc1c49795086a122422a868f01420ca404e40a180e200342d080730aee0e24347845522da2ce43f58b34813b01c4a88824506ba205c3fb97b104ba094c6208339198e020a049c089011f00340388125011e168c084825303ee0ce4041815102b63aec8a88d00811f000c08480711c96024c0478bf717b2173ca8c409395fa5ee4818408fa40e1a2c41d408980e2023a042c07104a604240fb833918f9020e0388253021207dc19c8fbe80ff01c4b1381df246101ee00680710f0218ac202862e80f31cb4397830680eb0d1c1a28b4880e313bc006406582ee07ba02bc393069a2414a75405598f227ac5f84049800224bca5785851dd100f6836815b1eed00e66678d45011600de2c38306806b0ce44188b01070500ae1ed8fb680470034b1e802316020034011830f001a008c194832f2de22bfc2a38332803f1d94a158199049608ec16d80931fc616b47904015a18254a2008c07f0329003600180710056007c006803d00ca00442e582b90292065a008c12100550036024841b003e00d401c80150022012420d802b0ec601c400688711156239489c90b9003e00dc2f195792cf61b6425c86d5265a01dc0934049803e000c02b86d507be034ca27811f08c21914a8b829f02cd007e0018325003e00540088075001a0f2c024802b00e2600401c404980e6003400181830056012401c8083289e047c22a80552526049c279863713cd015600a805480eb021403a8071005600e43b18015002201cc0c481e70b3e513c909845508c2573c09396a3063e063a03ac015002201c40158763000617fc3c38075069e03948a393b700f101d6038802b0ec60f4403a402b805604dc00a800d0072000c10986cd00f608f4008830d1d4207d203dc2ab003d00ae0448065000601ec0e180ed03ea0c3401c82130d9a)))) (q (q (ReplayFast.packedGroup 6 0x14d48b980970bf63da40f481511db1040e01e806101ba026c2918583060e03f4643903d0012024c209852b2d9660bc8238f690c0a1b6c61d4009800a180c6038c3b0d92152434c8c790db60f540eb88c50b96002207ec03d0136160c197800480a350641399411031e5ffc0a9403da076014404980dd08265b2c839803d0de241c201ec4a91a8a09b401e4051a076026c07986f70de641c4839816501da5dac01a800120de146430180e7065203f483584d900a241947bb84a302b6351207ec6b72a2640ac82e81d705f5014625c84df09b2381483293370352014483584df1c0a25ac0a740e7865e05fa070c5830399026e04d80dd82ca06aa04dc0dd20fe45cc074803502d6026cbab40b78d7e1b0c3b7871502a5026e8b980e9070a503405b809a81bb038407380dd01fa024c001822e81fb0c1c2ea8c8901fa062462e8c650b125ef417c40fd8bb618048d88c6a81bb039c2ea810301fa3524ab59181031e5efc0a9876f01b903f607080e702065064820809f06fa5ffc07e81a482074104000975104fe420407ec4a92ead039e07083070416410407e802b20da0184291858b1dda039c00082f504fe5d4484084a90946081404990671efa097c07981cb0449039e52d811d2f490386070908101ce03b4bb5820b2ea24a6ca0940fd8baa1dbc36a86ab02a6020c0e687170bc6058a076d4191aae12cc18b818f046e01b43b7815281cf420c073892f0db6020c36a80dda83203740a987150d7903763b8941901060374a0b804c81cf038484085d501ce063c0a9876f0ee203b424180eb00622a0cbe480dd2f7e020a073c0e12102039c07580ed84a214b4bab40eb8906125c54191fe81cf09c413980312ef503863478155031e038407390830caa195c83680012e76120a073c68f02aa063c0d2876f14b600ac48d40e18d1e05540c781a50ede036c1288273208200043788659210600ac836408f832a18ba038c3cd0ee2078414483b7215a043a01ac0e92781004e0168029003a329c15386bc801b040c07e800d015a000c0098d1f1ac2023c66980350bfe072410a81f900e2356c29c804480e3161c16783071106197c3de8d6704ca519c673976b030900d6001808f19a600d40388cf2811f024c8f1811106da4304a40922b04f60364673813d037a5154b0a4071815a05446b0404589064a8c08c40359a3e02b40498f11020e074408f827b04c639f40908d3902ca09dc2268d0b2d764272009c00301fa024c13d801311c2094c069909c8027003404980fd04f6047c8a880ad04b239f41c791a323f6011488980350026023c0f24013815a07e4009807109460dda047c0ad049a1a82038c0ad00260884251815c806b1a3c2bd80e701d5003604980fd001a468c8c680c9018e479488991fb25f202b4001915103f203b40c7836b06de01c4a0c826f21e21134172802d006212040399317261a0f94b0a933d036e4b3c01a808f053a3f72047c765053a023c3bb8fe080e303f40568259008a09ac35090b10f825a8a006c0fd0206024c97c8d0b00e234e41428d650326065c0b2812b012655b4a0c81031a7202b46b0800301fa0dd4669800d019a031c06d8269089a356c257858700a60734350866105c90036049836f06ea55b4a0c80ad020603f413790f10062120498b80730ae65aecb90800d0906324c06480d903a206f407097f3195901c60568d6101264be4184807106ea334c0e1815119e501c618495711b2e06d43b7877102c2096c176405780e2015a02ac07100a90176038805c806b01c401a429f80e25bca05ac071016903ee03880fa801f01c4007409f80e2027a14ec0712e4d05b6038816c853301c43c9429580e2208a149c07105d107360388b00815701c4055400d839a0032083c071020d0a46038864283ef01c40fb41e183c20032144c07106390a1e0389748850701c4b684281801a01c4b00427b80e25d7a13ac0712f3909b6038970a84c701c4b8f425b80e249b212ac0710b610946038923c849f01c4662424980e247f2123d6d50019090e13a800c848301c477e423d80e25a5a11dc071285108e6038977c845f01c476d422b80e24032114c071126d088603894fc830b01c40c2421f80e25e0210dd63500190866038920a842f01c45444215a49a0032109c0711af108460389332841f01c45a2420d80e25bba105c07114d5082603891c8840b01c4721420380e2335a0fcce37001907d6891800c83df01c477f41e580e24aca0eac0712e9d0746038947a839345b400641c780e25b020e1c07123ed06ee038927e836b45bc00641b180e245620d6d10d001906ae876800c834b1d84006419d8eb200320cbc753001906563c0800c83271d3c00641918e9a00320c7c73b0019063639c800c831701c45ec418980e22fca0c1c0711715060603889d282ff01c45e8417b80e22f520bac07117a505c603883f682df01c45f8416b80e20cfa0b4c0710431059e038821482cb1a94006416180e20ce20afc757001905563af800c82a71d74006414980e22d5a09fc07117f904e60388c00826b01c45fb41318eaa0032090cd651a3e09fc69c410381fa01ac0908103026201c400680932ebe04d484e41378ae612da098c0e71f460a047ef412780e24b5a081c00d0242040c03580fd0126049c0989767026b15cc09a4131824203f4081812701da) (q (ReplayFast.packedGroup 6 0x14b429c8093030e421a023c033019200bc0238295009206848434049808e00cc14a8003005e00cc12880c9048e026c01380010172024c0d08186808f00bc0c78153006609443b78247004e04cc35d80398972131c0304033805e091c02380330072000ca044039805e063c0aa80470066123c12380390077000c01e4039805e009c0008247013603740c78155008e00cc247803b007201242c18119060d0126843806d208500ee06e820b0075011e017818f02aa009c02392512329011e017818f02aa128c8a8857e807300bc12380272f1100ce0198039007700bc0c780dd02a61dc43b78027254e3eac5ca828c807300cc01c84af005e063c06e81530ede1dc411d95172dc20a8414d80c50075010e02182568077063c23484612936348a01cc0dd008900ce017818f01ba054c3b7803307b6120a019c02f048e063c0a982490bf6037410580930ede1dc411d809b004e00040188033295e022c301810d04f22a0c021949b070e0f3402a4033805e0374123803300b23172019c02f01ba091c12485fb006201bc08081890006600460d81e70b96013cb2e402f807200bc06c8144805f00ec01c93a10066009c06e8143028a00bc08d80d70492120ca4186e70002045c08c820e8077493c01cc03301ba009c01d822b254e049c00097510092120c08c8039060e09f4aa7403b8066037401d8047049e10c2023c03b01ba082c0198027013a199c47094948077037401d8047008901265419494808f00ec01980c901b2011c0b48430808f14e429682148077009c06e85e9006d00ce06e802700660924128820b01fe0a1c925918d0076011c01b93230e320d4c0a98eaf0505011e019825101ba4a8c24b8046806f000401880370452083c02485d510ae084201bcee703f6417401b905e8077463401980ff04a209249258287004e00041559151274245dc0a381b9197605e410b90291eea3a0c70180e3007648e2019c04d094600cc11e80270aee15fc38b871b0e3e159ca3493ec809b00cc0d2876f0ee206ba019c03302aa1c5c30680dd00660694023848b035a026c0aa8719004e5d74683976b03aa45cc14b810f00ba01c2023d75902a900ce0238257045a00cc3b78771311100ce251975902a5009e019804d1b2e014403a818d02a6009cbff4075809a09c452d9516809b00cc026805184920944924404d80a2063c0a987710ede0132028c18f00ea0552019c033031e054c0aa876f0ee2014403ac1652831014617682eb02ca505a019cd97097a06340a9876f0ee209840264031806600c406e820b04a201440aa81ad031e55c403a8045021d01d6632805d8b2e0c1a028c0330062094412480dd00a217ec02e813918d63194363819f00ce180c645405d80a21a3c0198031063601740288c610006040c2a38c2480bb092c36393ef115a229c42187f911820a3c37f811d02b653ca028c03101ba082c0b08249032a091c0a982872ae21c5c000805104ca2e0c12581eb1d61014609c8c6b170e0144a204033813600cc34781ac8067420401880dd04160584124809b048e0a1c82f803300a317a410740338062037404d82472ae2082c12880eb125d00c606e8031027231ac19786c70b12321c033883b033e15042038c6503da07e2018c03102aa063c0d287710ede02cc0e780011d9e099403580bc806302cc018800104ca0144063803300d602f40c781530ede1dc42cc403380ba02cc018800104ca014406b80c7292a046411f8319006601d4001810280eb091c04e8b83018601d4a4c403381661b54ab78265019a15040218257076a00cc07b84b90212091c5c1813b16910426001806080bb00c402880db092e04a4a4a403180a20c5406d805d021240dc8208271046a00c4a0c80b32646120c6a9954f04510426028805d04e20c5c046d51703ed0176a0c818f02a61dc43b7804d0165014602e8051282207dc0848fb480bb0004132808d02aa063c02e821c811b0004132808d00d602f412384a901261a3c08e832f190e0cbc0e28c611b8e000c612411d826a151c001818a817b2e0c0e28148811b525404696cb017a010c12b80b3045a08c436a8fa4811b5d44a4a8ecf0002023408c811d1a62123c2448a83012640e428d848301660aac090405b80b63182090c5390a66410c81e86031f72081c2d681591bf63cbc06f8e7e823b1bcc24780928233000408c808c8207024c117841301ba5b2c05980510002040c24784a9011a044408cc08b0cbe524a088cc2918d604e4364806681730374117803d00c2197c25c80b90b060c1a081c22f01ba104c05980512d963b3c82980472a2e095a059c253021202ca080c609013502e606e940d0826410cb659087012e01b40004097a83202da036c6f1210a12a4bcf406182060184a06841319e241d48cf8101020a02e2030c09b01ba00f40818111012603cc28b811d00c201b48b9803520ee025c29a81190bf605440f48ef080db421c83a86ab0d661adc036406181360374088812100020bd403080d701d2421c83a86b30d6e544c8199061044618a479d812b27423bbc0e983291b2904ae0c79628824304840748317210d048606e941904de09cc00e802d031e054c0aa876f01da3c2a08ec0930136040c37981108233026c7bf8f7901d214d4aa482670bf63c647ba81e904863aac139858711d20002088d03d2086) (ReplayFast.packedGroup 6 0x13c436c897104a50116027804300e6053c09e92130226014201dc0550086165c2ed90a68073001c0008055032a010c34f8039026a062c2cb85472146323ca06807b0bae429a01cc32f0d3e1b1c3b88055032a013c021824b038a019c2c4806b0a821fcc41d84b70516476c22a825d079a136ca6596c31745001e0008007000a1b1c0ca8c3b181e151c03340078ec6001400086c700aa06540278043000e465c5098c07038a019c037803900d615042e58e7d088a11a425a807303e2029a003c0050ec6067c000c195000200146048c41186a52cc2e7876303fa47ca000c195000e165c0b7819918c20cbc3b1803f03ce0114b4f90dd02ae0f340009518800f0654021803b184a318409f808327f6151c0fe8333029e02bc003403b832a1d8c01d816f02ea176c502403b8ec61dc40ca803b03320cbc01f81e7069a011404c90dd30222ca2022cc192cae172c044403b8ec606540fe84c10bb6185c5ce834d065e34cc2e4965700e605dc005806480671dc402a8195008600ccc178167008a00ec25a400f8daa0a8400740398afe15dc09280730b965462016c02d029e000c234846108aa00cc02f806103a223bc12785790e2e1c7c38d8033007207740ed802b00da0e3a01cc579029e074420081670472530c001826d0ad200cc0a08203048212d43478069007201c403a80e700b6034c0fb405b8e36016c06986c30b2e027c119909880e3090410185790ad205040a781d1080201c404680759a7a3a040a58ee280e3053c0e882410af215a40a0840102ce00cc02d8cf500ea01c4a8b809e80eb034c13a4071a982053a02dc6db060d00e600d80390db6172c02d8c3b1882001428f86c9134e574a02dc5d700b501a60a781d10802059c2bc803303da163c034801b1c7a16a42d6803900e201d4524805a80eb30ec23c8c4080e3178c2ec8c350a2a034c58b40398072307a030c02d0af21c5c38d814f000600cc0ca81f53146077c2dc92310a7a0184036d4190d8501a66608cdb029a35b2030c02d0af21c5c0fa8003029e0654c51807f0056077c918853d01b6033c2dc856924561c7c38d846908c20e3c10f806107661b0a030c3c504025b9a02fc4610066120c244821b03a100b62308033005a120c24292c3042a0742016d1fb0059015e2e590308003015c000405d87e2000202cc375000101560cb800080a7064c000404f83220002024c15f0001011e1b88000808704c4000402d8ae6014c021802d287604141048185027900b602383e100020f1c0c9909d0022000c4b59223006607b4023811f027a39f402885d5106a1c8401680a30d72084c07a82e504de03041c78079079a451447f884313b6331c201800480870124000857300a6064c0cb849b023e010c0d9812d00a2032c067804f038d014673e8ce0809f48c4ac24049a876000c024804d831e00aa024c1f504d9011e0d395f08087059c03f821480670594019403da09e33d46668ee0807746348fd820303b206fa019c0ad006500e62ec94d4806f46c45d440358b96039a019c001023e00cc0c6819d0ee21dbc11d819502ce5bf40018e7d01a61c82019c18d033a06543b8810702ce5bf401580031cfa09b4019872123f604da019c57f0af25bfc0d4828080633e240728cf2805f07cc37980688057047c00040278ec60212009c001095e057c2584009a76e58f2000c0ad002600040ca81ad02a6126c38b944e8003000406e800901da004c24d8577000601cc2b383fd012d0026004800104a6004c25480272929000604d80dd002606940aa87710e32063c015802f08da160c0188001006614bc078867b006a47840f480368067009c06e80090216027c82140318056026c01785830b0e05540c780dd04e6354c0748eee805f009c01d80dd002614b4022402b82aa063c38a81a50ede009c06e8009060e0734822802f2076324c01586ba805f009c06e86590caa000452d9046804f00240b0401381ba004c0138031032a175431540278126004c0178027006300241298161006200cc13a8fb5123e52a41064033801205840188857013e092c7da402f808a14ec29c822b0136002401882530246247c10694eb07a6180c8304013831e054c0aa876f0026122402285770e36078a009c00904a6091c0b080930026009c01790431f9a0cbc106402f848e03a42fd826703d2090a013c00904a6026c0b0860329d63f1c0708fb4802700240c7815502c2009c1a6802f002603b49f2834d031e0554076838b02a61dc435a94810779004e1a680db031e054c3b8876f048e004c13783870a7e1aec05b83850156066a017c2470071009e06d818f02a61dbc123800902c2009cba1839d09720182013c295031e054c3b78155001203b429b8b9502665652004c0310ec6009c017835f031e091c00081550136017c34780dd00f200cc06c851304a2011c36c85310a7614f4049800300c200f421e80090ef2410c47b88f905ea229c0248581008606ec1c38343110a1974113809108ed010ea9695430c8a010a024c0f305ea10f403c805f000a0c1c23a865d10a6215442f81ff25a612fc261827707ae193426e94bf186900262c18009060d011e00180470baa00bc0198251048e026c01380010092018407e84b9208e02e429f4049806600bc23e80dd031e054c3b780272e62078c15082950265011e0198251008e))) (q (q (ReplayFast.packedGroup 5 0x7c000802b000602b400a8009002e008400d857708aa04940c7819d0d1e06d442395190032368c05280b4803344fc388801880431d940548026803f27c4028401b802a005c0928003000206d42ae80730036006600f801903cd007e2e490310eca00dc2eb85972e0659cc0c1401b8002002200cd153225e0d1c3b281991dee301c60d87131831005e000802b031e02b40ce80030afe15e40168469094615a4655948102821fb4bfe4015805600040c780ad033a1a3c00181b502ce005c00a814f0afe15e43b28abb08aa11a4251871b0ad232ac02c81410196035c06c824921621b9c4778019003652f436286ba80370e140b3801b05323e5c7b786f30061006607d951704a5005600b802b02ce00040c780ad033a1a3c00181b5024a0064470800d1cfa005422a857308d2128caf8910f00420e3c14a81b100164a9c55d88ef0066092439080fb0c6a007a019c167043200ba010c02b002e0054234910f2be200040c780ad033a128c470848102ce000c0da826f2832031c18480e9266e0b9409e802303e5005601584810f8202b400081b50aee0b040098483022a036414a8014802f0004015818f015a067400181b50fb2126c2098cf10e3e15fc0208171071e120413740079ec60006015800300aa06540218033000203a41c2917300be053c8d1816b245a07cc37b80ba8003001c019803b007200043b88055032a010c01e80470b2e008402d8035063609241289409007e5c5c0f39115055e12d425b80f90882225c3b8804f04ae4f8c07780172fb100d60008007007200f4023859700b601140ca80330e5e1b1c3b88055009e1dbc021806506ce570c12b822d00e6018cc4486d900c200d4b3e40658002001c01c803d008e165c02d803b00661dc43b782ef231a0cbc030cf6f02b634f202dc19502c2094c14f824b1f8100863b88055032a1dbc040807d004208eca12941f01622562022c195000e00e401e80470b2e000402d80730022011202dc76310ae306c2e591b0807b1dc40ca804f0086176c2f1897500e6053c09e83f50aee484ca408113088649a4a4d93d90142029c0b0829f0079011e000805500861a7c8534033832a0744019403b8072001c0008055032a010c34f805b0a82011c2cb982d0a8e00ec1258fe502f60e14b8b8a8327c605ca023c05b0a82000434f877100aa1dbc021824b2e2e011c8c6911500c248a4177406180aa065414f8254808f065434f877100aa013c02184b708aa00b426d80bb03ce011c02c96c280b7016c02fc195008650341c2840f0019016e000869f000e00e439786c700aa065401d818102fe092c02285e3065a172c88f8fe70312) (ReplayFast.packedGroup 4 0x42dc24082c1009612bc00680d707de33c4137816d071d003602482c1095e15dc03980070006000400281a302fa08bc0f988970045002602485770ace04940038001036a125c247848309ea003406c8251034600ba003c001036a0124029802d0aee15fc38f856723f6001c009972103a2120a003c049005a15dc03985690e3615fc0018005020a0614003801d00520252003c00304da1544024802d0afe04140c285770ace01cc1fe871f0e3600040da8005000e0a4c1dc87731f65001e00281ef13c1001600a802b000206d40018009015a001c016944f0e361c7c0c7857f2f2a5c842a880730ace0ff405f8125000a092c5e38057184900160158001036a000c0c780ad033a001c004802d289e01cc38f857f2f2a5c842a0871b0aa2159c1fe80bf002a0014125824501a22cc2002c68f230a45942f1800500ce0a4200ac02b000206d40018009015a001c016944f0e361c7c0c7857f2f2a5c842a880730ace0ff409281ed017e150400a943d0eca4f6ca8c40158ed6172c1ae8817115600545cf80771739005600a8077181230940ba85e31afd0056088808702f5001e00480010056063c056819d000606d40038e47011e617c3ec85b90afe1c6c38f8073086a48c406a80d7071e5b2c03640098056000c05680150036005c0c7812f025a)) (q (ReplayFast.packedGroup 3 0xac25184690af2001485880091956016412640098012014c00280ef0786094a004c02b0092001c00080030afe617c2348579036a0014a3583c50472070402e800d05c6094a001c0090ae600140298469002632d439080070002617c2308003002257c400583e10d720efa001c0130092001c000800930be000c00280530ae6427425184690056443c007802302c207ca009c00500a600242b9800708c211a41e2812d28620faa004c007000206d402480050aee0024a3583c5025e00aca18805d216200343fd911704a6037c8e1400da16209340024009809215dc2b4923300121c7c38d8053000600040da80050056) (ReplayFast.packedGroup 1 0x180ad000201340ce40038092014c00380030afe15e4251871b000a032c0128caa800b012400180070afe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41219 : (runProg 6 (evenMask 217) (s41219,get4 s41219 0) p41219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h56 h64 h76 h84 h90 h100 h106 h107 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨Z782,Z4547,Z782,Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5646 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2456,Z6990,Z2456,Z2456⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3722,(R Z7764 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z980 20),Z4930,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1797 100),Z6395,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2659,Z7125,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),Z3915,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5238 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6795,Z1960,Z1960⟩,⟨(R u57 Z2938 57),Z7278,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z646,Z4344,Z646,Z646⟩,⟨Z1386,(R Z5497 u114 114),Z1386,Z1386⟩,⟨Z2191,(R Z6891 u28 28),Z2191,Z2191⟩,⟨(R u126 Z3302 126),(R Z7451 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,Z7630,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4614 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,(R Z5738 u114 114),Z1649,Z1649⟩,⟨Z2489,Z7023,Z2489,Z2489⟩⟩,⟨⟨Z292,Z3762,Z7837,Z292⟩,⟨(R u117 Z1058 117),Z4971,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1859 100),Z6723,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u20 Z2681 20),(R Z7178 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4086 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1187 20),(R Z5286 u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1993 7),Z6814,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7316,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4387 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1461,Z5540,Z1461,Z1461⟩,⟨(R u106 Z2280 106),Z6911,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7693 u28 28),(R u1 Z45 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R Z4648 u127 127),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u65 Z1689 65),(R (R (R Z5806 u107 107) u114 114) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7049,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3827,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1098 u30 30),(R Z5021 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1895 u53 53),Z6747,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7211,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4119 u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5424,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2030,Z6838,Z2030,Z2030⟩,⟨Z3071,Z7390,Z3071,Z3071⟩⟩,⟨⟨(R Z704 u110 110),(R Z4420 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5571 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6932,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,Z7519,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R Z7738 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z921 20),(R Z4687 u114 114),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R (R Z5842 u114 114) u127 127),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2634,Z7082,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R (R Z5046 u114 114) u127 127),Z1119,Z1119⟩,⟨Z1929,Z6766,Z1929,Z1929⟩,⟨(R Z2851 u53 53),Z7244,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨(R u57 Z2097 57),Z6874,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3123 u122 122),Z7419,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4462,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,(R Z5620 u107 107),Z1579,Z1579⟩,⟨Z2412,Z6965,Z2412,Z2412⟩,⟨Z3458,Z7560,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R Z7595 u28 28),(R u1 Z12 1)⟩,⟨Z798,(R Z4590 u107 107),Z798,Z798⟩,⟨Z1633,(R (R Z5719 u107 107) u114 114),Z1633,Z1633⟩,⟨Z2465,(R Z6999 u28 28),Z2465,Z2465⟩⟩,⟨⟨Z267,Z3737,(R Z7768 u28 28),Z267⟩,⟨(R u20 Z989 20),Z4952,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z1847 100),(R Z6555 u28 28),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2663,(R Z7134 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z387,Z3967,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5242,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u110 110),Z6800,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2942 57),Z7287,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z651,Z4350,Z651,Z651⟩,⟨Z1390,(R Z5508 u127 127),Z1390,Z1390⟩,⟨Z2204,Z6895,Z2204,Z2204⟩,⟨Z3318,Z7479,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R Z7643 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),(R (R Z4620 u107 107) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1653,(R Z5746 u127 127),Z1653,Z1653⟩,⟨Z2500,Z7035,Z2500,Z2500⟩⟩,⟨⟨Z296,Z3778,Z296,Z296⟩,⟨Z1070,(R Z4978 u127 127),Z1070,Z1070⟩,⟨(R u100 Z1863 100),Z6729,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u117 Z2746 117),Z7191,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u26 Z446 26),Z4092,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5292 u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1998,Z6818,Z1998,Z1998⟩,⟨(R u57 Z3021 57),Z7337,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,Z4394,Z680,Z680⟩,⟨(R Z1472 u30 30),(R (R Z5553 u107 107) u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2297,Z6916,Z2297,Z2297⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7698,(R u65 Z65 65)⟩,⟨(R u26 (R u20 Z878 20) 26),Z4654,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u65 Z1698 65),(R Z5817 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u58 58),Z7055,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3832,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u30 30),(R Z5027 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1902,Z6751,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7217 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u12 Z547 12),Z4200,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5430 u127 127),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u56 Z2046 56),(R Z6844 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7400,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4435 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),Z5579,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2351 62),Z6940,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,(R Z7526 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3672,(R Z7745 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,(R (R Z4692 u114 114) u127 127),Z954,Z954⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5855 u114 114),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2643,Z7086,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,(R Z5213 u107 107),Z1125,Z1125⟩,⟨Z1937,Z6775,Z1937,Z1937⟩,⟨(R u56 Z2879 56),(R Z7250 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z623,(R Z4251 u127 127),Z623,Z623⟩,⟨Z1368,(R Z5476 u107 107),Z1368,Z1368⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6878,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u62 Z3181 62),(R Z7434 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4467 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,(R Z5626 u114 114),Z1584,Z1584⟩,⟨Z2420,Z6971,Z2420,Z2420⟩,⟨Z3475,(R Z7568 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,Z7603,(R u1 Z16 1)⟩,⟨(R Z805 u76 76),(R Z4595 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1638,Z5725,Z1638,Z1638⟩,⟨(R Z2477 u64 64),Z7006,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z271,Z3750,Z7781,Z271⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R u100 Z1851 100),Z6713,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2667 56),Z7163,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4063,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u110 110),Z6804,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),Z7291,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4363,Z657,Z657⟩,⟨Z1427,Z5514,Z1427,Z1427⟩,⟨Z2215,Z6899,Z2215,Z2215⟩,⟨Z3322,Z7484,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,(R Z7648 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4628 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R Z5791 u107 107),Z1657,Z1657⟩,⟨(R Z2504 u110 110),Z7039,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z304 7),Z3786,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z4985 u114 114),Z1082,Z1082⟩,⟨(R u100 Z1867 100),Z6734,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u117 Z2755 117),Z7199,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4099 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5298 u114 114),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2013 71),(R Z6829 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z7344,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,Z4402,Z689,Z689⟩,⟨Z1485,Z5559,Z1485,Z1485⟩,⟨Z2318,Z6921,Z2318,Z2318⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7715,(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4667,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1704 65),(R Z5823 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u58 58),Z7069,(R Z2586 u58 58),(R Z2586 u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3854,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,Z5031,Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z6755,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2792 62),Z7224,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u12 Z553 12),Z4223,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1277 121),(R Z5437 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2061 100),Z6849,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3107,Z7405,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1557,Z5601,Z1557,Z1557⟩,⟨(R u62 Z2364 62),(R Z6949 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,(R Z7530 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3684,(R Z7752 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z967 u84 84),(R Z4706 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1779,Z6047,Z1779,Z1779⟩,⟨Z2647,Z7093,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z343 7),Z3879,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5217,Z1129,Z1129⟩,⟨Z1948,(R Z6783 u28 28),Z1948,Z1948⟩,⟨(R u56 Z2885 56),(R Z7256 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z629,Z4328,Z629,Z629⟩,⟨Z1373,(R Z5482 u114 114),Z1373,Z1373⟩,⟨(R u106 Z2166 106),Z6882,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3203 126),Z7442,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z770 12),Z4524,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1600,(R Z5632 u114 114),Z1600,Z1600⟩,⟨Z2431,Z6976,Z2431,Z2431⟩,⟨Z3505,Z7583,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,Z7623,(R u65 Z20 65)⟩,⟨(R Z809 u76 76),(R (R Z4600 u107 107) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1642,(R Z5732 u114 114),Z1642,Z1642⟩,⟨Z2485,Z7017,Z2485,Z2485⟩⟩,⟨⟨Z288,Z3757,Z7827,Z288⟩,⟨Z1051,Z4964,Z1051,Z1051⟩,⟨(R u100 Z1855 100),Z6717,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7170,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5279 u107 107) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7297 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z670,Z4372,Z670,Z670⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5534,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2252 12),Z6905,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,Z7490,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7689 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4643,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z5800 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z7043 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1089,Z5004,Z1089,Z1089⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,⟨(R u117 Z2764 117),Z7203,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z503 12),Z4114,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5306 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6834,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7358 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4415,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1496 u125 125),(R Z5565 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6926,Z2332,Z2332⟩,⟨Z3388,Z7515,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7727,Z88⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4672 u127 127),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1735 u36 36),(R Z5831 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2623,Z7077,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5037,Z1114,Z1114⟩,⟨Z1925,Z6762,Z1925,Z1925⟩,⟨Z2825,(R Z7238 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z561 12),Z4228,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5455 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2074 100),Z6863,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3118 u122 122),Z7409,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4448 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,(R Z5607 u127 127),Z1566,Z1566⟩,⟨Z2404,Z6959,Z2404,Z2404⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3692,(R Z7759 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),(R Z4731 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1790 u36 36),(R Z6255 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2655,Z7103,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5229 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1953,Z6791,Z1953,Z1953⟩,⟨(R (R u56 Z2899 56) u64 64),Z7266,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z637,Z4339,Z637,Z637⟩,⟨Z1378,Z5489,Z1378,Z1378⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6887,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R Z7447 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z774,(R Z4531 u114 114),Z774,Z774⟩,⟨(R Z1604 u127 127),(R Z5638 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2451 u127 127),Z6981,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,Z7587,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨Z787,Z4548,Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5652 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z6992 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3725,(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z982 20),(R Z4931 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1817 u107 107),(R Z6455 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2660,(R Z7128 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z368 71),(R Z3939 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,(R Z6796 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z7279,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,(R Z4345 u114 114),Z647,Z647⟩,⟨Z1387,(R (R Z5498 u114 114) u127 127),Z1387,Z1387⟩,⟨Z2194,Z6892,Z2194,Z2194⟩,⟨(R u126 Z3303 126),Z7474,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z7631,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4615 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,(R Z5741 u114 114),Z1650,Z1650⟩,⟨Z2490,Z7024,Z2490,Z2490⟩⟩,⟨⟨Z293,Z3763,Z7844,Z293⟩,⟨(R u117 Z1062 117),Z4972,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z1860 100),Z6725,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7184,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z436,(R Z4087 u107 107),Z436,Z436⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5287,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1995 7),Z6815,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z677 u30 30),(R Z4388 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1469 u30 30),(R Z5541 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6912,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3341,Z7496,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7694 u28 28),(R u65 Z62 65)⟩,⟨(R u26 Z869 26),(R Z4649 u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u65 Z1692 65),(R Z5809 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1099,(R Z5022 u107 107),Z1099,Z1099⟩,⟨(R Z1897 u53 53),Z6748,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7212,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4195,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1235,(R Z5425 u114 114),Z1235,Z1235⟩,⟨(R u56 Z2033 56),(R Z6839 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7391,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4425,Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5572 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6933,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,Z7520,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3666,(R Z7740 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z924 20),(R Z4688 u114 114),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u106 Z1743 106),Z5845,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z7083,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z336 7),Z3868,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨Z1931,Z6768,Z1931,Z1931⟩,⟨(R u117 Z2863 117),Z7245,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z609,Z4236,Z609,Z609⟩,⟨(R Z1363 u28 28),Z5462,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),Z6875,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7420,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4463,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,(R Z5623 u107 107),Z1580,Z1580⟩,⟨Z2413,Z6968,Z2413,Z2413⟩,⟨Z3469,Z7561,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨Z799,(R Z4591 u107 107),Z799,Z799⟩,⟨Z1634,(R Z5720 u107 107),Z1634,Z1634⟩,⟨Z2469,(R Z7000 u28 28),Z2469,Z2469⟩⟩,⟨⟨Z268,Z3738,Z7778,Z268⟩,⟨(R (R u20 Z992 20) u28 28),Z4953,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u100 Z1848 100),(R Z6559 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2664,Z7155,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5245,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u110 110),Z6801,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2944 57),Z7288,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z652,Z4351,Z652,Z652⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2207,Z6896,Z2207,Z2207⟩,⟨Z3319,Z7480,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7645 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4623,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,(R Z5752 u127 127),Z1654,Z1654⟩,⟨(R Z2501 u110 110),Z7036,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z297,Z3780,Z297,Z297⟩,⟨Z1076,(R Z4982 u107 107),Z1076,Z1076⟩,⟨(R u100 Z1864 100),Z6731,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u117 Z2748 117),(R Z7192 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4095,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u56 Z1197 56),Z5293,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z7338,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z681,Z4396,Z681,Z681⟩,⟨Z1473,(R Z5554 u107 107),Z1473,Z1473⟩,⟨Z2299,Z6918,Z2299,Z2299⟩,⟨Z3376,Z7501,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7699,(R u65 Z66 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z4655,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u58 58),(R Z7058 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z5028 u107 107) u127 127),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z6752,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7220,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u12 Z548 12),Z4203,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u57 Z1248 57),(R Z5434 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u36 36),(R Z6845 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3102,(R Z7401 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z714 7),Z4439,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5580 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2356 62),Z6946,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3437,(R Z7527 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z7748 u28 28),Z141⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R u106 Z1756 106),(R (R Z5856 u114 114) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2644,Z7088,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5214,Z1126,Z1126⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨(R u56 Z2881 56),(R Z7252 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z625,Z4314,Z625,Z625⟩,⟨Z1369,(R Z5479 u107 107),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6879,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),Z7437,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4518 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5627,Z1585,Z1585⟩,⟨Z2423,(R Z6972 u28 28),Z2423,Z2423⟩,⟨Z3500,Z7572,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,Z7604,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R Z4596 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1639,(R Z5726 u114 114),Z1639,Z1639⟩,⟨(R Z2478 u64 64),Z7010,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z284,Z3752,Z7791,Z284⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨(R u100 Z1852 100),Z6714,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2668,Z7164,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),Z4064,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z5267 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6806,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),Z7293,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z663,(R Z4366 u127 127),Z663,Z663⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5515 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3324,Z7485,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3610,(R Z7649 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4630,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,(R Z5794 u107 107),Z1658,Z1658⟩,⟨(R Z2506 u110 110),Z7040,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z306 7),Z3787,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1083,Z4986,Z1083,Z1083⟩,⟨(R u100 Z1868 100),Z6735,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u117 Z2757 117),Z7200,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z493,(R Z4100 u114 114),Z493,Z493⟩,⟨Z1210,(R Z5301 u114 114),Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z6830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z7348,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z690,Z4403,Z690,Z690⟩,⟨Z1487,(R Z5560 u114 114),Z1487,Z1487⟩,⟨Z2319,(R Z6922 u28 28),Z2319,Z2319⟩,⟨Z3384,Z7510,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7717,(R u65 Z70 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4668,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1706,(R Z5826 u114 114),Z1706,Z1706⟩,⟨Z2613,Z7071,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3858,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5034,Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z6759,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7227,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4224,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1279 121),Z5438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2067 100),Z6853,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3115,Z7406,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z722 7),Z4444,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R Z5602 u114 114),Z1560,Z1560⟩,⟨(R u62 Z2368 62),Z6953,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7534,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z194,Z3689,(R Z7753 u28 28),Z194⟩,⟨(R Z968 u84 84),(R Z4707 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1782,Z6079,Z1782,Z1782⟩,⟨Z2649,Z7094,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1949,Z6788,Z1949,Z1949⟩,⟨(R u56 Z2888 56),Z7258,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z631,(R Z4334 u107 107),Z631,Z631⟩,⟨Z1374,Z5486,Z1374,Z1374⟩,⟨(R u106 Z2171 106),Z6884,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3208 126),Z7443,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z771 12),Z4527,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1601 u127 127),Z5633,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6978,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3509,Z7584,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7625,(R u65 Z21 65)⟩,⟨(R Z810 u76 76),(R Z4602 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1643,Z5733,Z1643,Z1643⟩,⟨Z2486,Z7019,Z2486,Z2486⟩⟩,⟨⟨Z289,Z3758,Z7829,Z289⟩,⟨(R u117 Z1053 117),(R Z4965 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1856 100),Z6718,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u20 Z2675 20),Z7171,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u65 Z427 65),Z4078,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6811,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7302,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z673 u30 30),Z4379,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5535,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),Z6906,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7690 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4644,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1668 1),(R (R Z5801 u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z7044,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1092,Z5005,Z1092,Z1092⟩,⟨Z1872,Z6744,Z1872,Z1872⟩,⟨(R (R u117 Z2766 117) u125 125),Z7204,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5312 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7359 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z701 u110 110),Z4416,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1497 u125 125),(R Z5566 u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,Z6929,Z2334,Z2334⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,Z7730,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4674 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5837 u127 127),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2625,Z7078,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,Z5040,Z1115,Z1115⟩,⟨Z1926,Z6763,Z1926,Z1926⟩,⟨(R u56 Z2830 56),Z7239,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4230 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5456,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2080 u120 120),Z6864,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3119 u122 122),Z7412,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4450,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1568,(R Z5617 u107 107),Z1568,Z1568⟩,⟨Z2407,Z6960,Z2407,Z2407⟩,⟨Z3454,Z7557,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3696,(R Z7760 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z974 20),(R Z4732 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1791,Z6271,Z1791,Z1791⟩,⟨Z2656,Z7104,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,Z6792,Z1954,Z1954⟩,⟨(R (R u56 Z2900 56) u64 64),Z7267,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z638,Z4340,Z638,Z638⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R (R u106 Z2186 106) u122 122),Z6888,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3233 u64 64),(R Z7448 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z776 12),Z4535,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1605 u127 127),(R Z5641 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6982 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R Z7593 u28 28),(R u1 Z7 1)⟩,⟨Z788,(R Z4550 u127 127),Z788,Z788⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5717 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2461,(R Z6994 u28 28),Z2461,Z2461⟩⟩,⟨⟨Z247,Z3733,(R Z7766 u28 28),Z247⟩,⟨(R u20 Z983 20),Z4935,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z1845 100),Z6471,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2661,(R Z7132 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),Z3947,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5240,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1966,Z6797,Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z7283,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z649,(R Z4347 u114 114),Z649,Z649⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨(R u126 Z3306 126),Z7475,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7639,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R (R Z4618 u107 107) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1651,(R (R Z5742 u114 114) u127 127),Z1651,Z1651⟩,⟨Z2498,Z7025,Z2498,Z2498⟩⟩,⟨⟨Z294,Z3775,Z7846,Z294⟩,⟨(R u117 Z1064 117),(R Z4973 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1861 100),Z6726,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2700 100),Z7188,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z440,(R Z4088 u107 107),Z440,Z440⟩,⟨(R u56 Z1191 56),Z5290,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1996 7),Z6816,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z7333 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z678 u30 30),Z4391,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1470 u30 30),(R Z5551 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u100 Z2285 100),Z6914,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3372,Z7497,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R Z7695 u28 28),(R u65 Z63 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4650 u114 114),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u65 Z1694 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7051,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1100 u30 30),(R (R Z5023 u107 107) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1899,Z6749,Z1899,Z1899⟩,⟨Z2772,Z7213,Z2772,Z2772⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4196,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5426,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u56 Z2038 56),(R Z6841 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7398,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4427,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),(R Z5575 u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6934,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R Z7741 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),(R (R Z4690 u114 114) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5846 u127 127),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2640,Z7084,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3873,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R Z5056 u127 127),Z1123,Z1123⟩,⟨Z1935,Z6772,Z1935,Z1935⟩,⟨(R u117 Z2864 117),Z7247,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z620,Z4247,Z620,Z620⟩,⟨(R Z1364 u28 28),(R Z5473 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6876,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7421,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4464,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,(R (R Z5624 u107 107) u127 127),Z1581,Z1581⟩,⟨Z2415,Z6969,Z2415,Z2415⟩,⟨Z3470,Z7562,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,Z7598,(R u1 Z14 1)⟩,⟨Z800,(R Z4592 u107 107),Z800,Z800⟩,⟨Z1635,(R Z5723 u107 107),Z1635,Z1635⟩,⟨Z2472,Z7002,Z2472,Z2472⟩⟩,⟨⟨Z269,Z3739,Z7779,Z269⟩,⟨(R (R u20 Z994 20) u28 28),Z4955,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u100 Z1849 100),(R Z6563 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2665,Z7158,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),Z4055,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5246 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u110 110),Z6802,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,Z4352,Z653,Z653⟩,⟨Z1392,(R Z5512 u107 107),Z1392,Z1392⟩,⟨Z2210,Z6897,Z2210,Z2210⟩,⟨Z3320,Z7481,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7646 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4624,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,(R Z5789 u107 107),Z1655,Z1655⟩,⟨(R Z2502 u110 110),Z7037,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z298,Z3783,Z298,Z298⟩,⟨Z1077,Z4983,Z1077,Z1077⟩,⟨(R u100 Z1865 100),Z6732,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u117 Z2749 117),Z7197,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4097 u114 114),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u20 Z1199 20),Z5296,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z7340,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z683,(R Z4399 u114 114),Z683,Z683⟩,⟨Z1479,(R Z5557 u107 107),Z1479,Z1479⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,⟨Z3378,(R Z7502 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7702,(R u65 Z67 65)⟩,⟨(R u26 Z881 26),Z4665,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2584 u58 58),Z7064,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z5029,Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z6753,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 Z2789 62),Z7222,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u12 Z550 12),Z4211,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u121 Z1274 121),Z5435,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2057 100),(R Z6846 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3104,Z7403,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),Z4440,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5586 u127 127),Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6947,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,(R Z7528 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3677,(R Z7750 u28 28),(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z964 u84 84),Z4703,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,(R (R Z5862 u114 114) u127 127),Z1765,Z1765⟩,⟨Z2645,Z7091,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z341 7),Z3877,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨Z1945,Z6780,Z1945,Z1945⟩,⟨(R u56 Z2882 56),(R Z7253 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z626,Z4316,Z626,Z626⟩,⟨Z1370,(R (R Z5480 u107 107) u127 127),Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6880,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7440,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z758,(R Z4519 u107 107),Z758,Z758⟩,⟨Z1590,Z5630,Z1590,Z1590⟩,⟨Z2425,Z6973,Z2425,Z2425⟩,⟨Z3501,(R Z7578 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7614,(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R (R Z4598 u107 107) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨(R Z2479 u64 64),Z7013,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z285,Z3754,Z7792,Z285⟩,⟨(R Z1046 u53 53),(R Z4960 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1853 100),Z6715,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u20 Z2670 20),Z7165,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4067,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5277 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6807,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7294,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z665,(R Z4367 u127 127),Z665,Z665⟩,⟨(R (R Z1442 u84 84) u90 90),Z5516,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2248,Z6903,Z2248,Z2248⟩,⟨Z3326,Z7486,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3611,(R Z7650 u28 28),Z35⟩,⟨(R u65 Z851 65),Z4631,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5796 u107 107) u114 114),Z1659,Z1659⟩,⟨Z2507,Z7041,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z307 7),Z3789,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1086,Z4989,Z1086,Z1086⟩,⟨(R u100 Z1869 100),Z6737,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u117 Z2758 117),Z7201,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z497 12),Z4103,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1222,(R (R Z5302 u114 114) u127 127),Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7355 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z692,Z4404,Z692,Z692⟩,⟨Z1490,Z5561,Z1490,Z1490⟩,⟨Z2320,Z6923,Z2320,Z2320⟩,⟨Z3385,(R Z7512 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7723,(R u65 Z71 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4670 u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1712,(R (R Z5827 u114 114) u127 127),Z1712,Z1712⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3859,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z5035 u127 127),Z1112,Z1112⟩,⟨Z1919,Z6760,Z1919,Z1919⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7234,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 Z557 12),Z4226,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2069 100),Z6857,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3116,Z7407,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z723 7),(R Z4446 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1562,Z5603,Z1562,Z1562⟩,⟨Z2401,Z6955,Z2401,Z2401⟩,⟨Z3449,Z7548,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,(R Z7756 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z4708 u127 127),Z969,Z969⟩,⟨(R Z1787 u36 36),(R Z6195 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z7096,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5221 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1950,Z6789,Z1950,Z1950⟩,⟨(R u56 Z2890 56),Z7261,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z632,(R Z4336 u107 107),Z632,Z632⟩,⟨Z1375,(R Z5487 u127 127),Z1375,Z1375⟩,⟨(R u106 Z2177 106),Z6885,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7444 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z772,Z4528,Z772,Z772⟩,⟨(R Z1602 u127 127),Z5636,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2449 u107 107),Z6979,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3510,Z7585,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7627,(R u65 Z22 65)⟩,⟨Z811,(R Z4603 u107 107),Z811,Z811⟩,⟨Z1644,Z5736,Z1644,Z1644⟩,⟨Z2487,Z7020,Z2487,Z2487⟩⟩,⟨⟨Z290,Z3759,Z7831,Z290⟩,⟨Z1054,Z4966,Z1054,Z1054⟩,⟨(R u100 Z1857 100),Z6719,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2677 56),Z7175,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4079,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1183 20),(R Z5283 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1990 7),Z6812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7309,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z674,Z4380,Z674,Z674⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5536 u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6908,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3335,Z7492,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7691 u28 28),(R u1 Z41 1)⟩,⟨Z859,(R Z4646 u127 127),Z859,Z859⟩,⟨(R u1 Z1672 1),(R (R Z5802 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7047,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1095,(R Z5006 u114 114),Z1095,Z1095⟩,⟨Z1893,Z6745,Z1893,Z1893⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7205 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,⟨(R Z1232 u120 120),(R Z5422 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z6836,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z7365,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4418 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1498 u125 125),Z5567,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z6930,Z2336,Z2336⟩,⟨Z3422,Z7517,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R Z7734 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4675 u114 114),Z917,Z917⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z5838 u114 114),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2629,Z7079,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z333 71),Z3863,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,(R Z5041 u127 127),Z1116,Z1116⟩,⟨Z1927,Z6764,Z1927,Z1927⟩,⟨(R u56 Z2833 56),Z7241,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4231 u114 114),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5457,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6866,Z2083,Z2083⟩,⟨(R Z3120 u122 122),(R Z7413 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),Z4451,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1569,(R Z5618 u107 107),Z1569,Z1569⟩,⟨Z2408,(R Z6961 u28 28),Z2408,Z2408⟩,⟨Z3455,Z7558,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3716,(R Z7761 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z976 20),Z4924,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1792 100),Z6359,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2657,Z7107,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),Z3885,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z5234 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,⟨(R (R u56 Z2903 56) u64 64),Z7275,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z641,Z4342,Z641,Z641⟩,⟨Z1384,(R Z5493 u127 127),Z1384,Z1384⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6889,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7449 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z777 12),Z4536,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1606,(R (R Z5642 u114 114) u127 127),Z1606,Z1606⟩,⟨(R (R Z2453 u107 107) u127 127),Z6986,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R Z7594 u28 28),(R u1 Z11 1)⟩,⟨Z794,(R Z4551 u127 127),Z794,Z794⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5718 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6998 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z263,Z3735,(R Z7767 u28 28),Z263⟩,⟨(R u20 Z986 20),(R Z4936 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1846 100),(R Z6495 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2662,(R Z7133 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5241 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,Z6799,Z1969,Z1969⟩,⟨(R u57 Z2941 57),Z7284,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z650,(R Z4348 u114 114),Z650,Z650⟩,⟨Z1389,(R Z5502 u127 127),Z1389,Z1389⟩,⟨Z2198,Z6894,Z2198,Z2198⟩,⟨(R (R Z3315 u120 120) u127 127),Z7476,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7641,(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R (R Z4619 u107 107) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1652,Z5745,Z1652,Z1652⟩,⟨Z2499,Z7026,Z2499,Z2499⟩⟩,⟨⟨Z295,Z3776,Z7849,Z295⟩,⟨(R u117 Z1067 117),Z4977,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1862 100),Z6727,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7189,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4091,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u20 Z1193 20),(R Z5291 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7334,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨(R Z1471 u30 30),(R Z5552 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z6915,Z2295,Z2295⟩,⟨Z3373,Z7498,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3623,(R Z7696 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z877 20),(R Z4651 u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1695 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z7054,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),(R Z5024 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1900 117),Z6750,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7216,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4199,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5429,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u56 Z2044 56),(R Z6843 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7399,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4434 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R Z5576 u114 114) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6936 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3671,(R Z7744 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R Z4691 u114 114) u127 127),Z943,Z943⟩,⟨(R u100 Z1751 100),(R Z5852 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2642,(R Z7085 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z338 7),Z3874,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,Z5211,Z1124,Z1124⟩,⟨Z1936,Z6774,Z1936,Z1936⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7248 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨(R Z1365 u28 28),(R (R Z5475 u107 107) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6877,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7424 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4466 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,Z5625,Z1582,Z1582⟩,⟨Z2418,Z6970,Z2418,Z2418⟩,⟨Z3472,Z7564,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,Z7601,(R u1 Z15 1)⟩,⟨Z804,(R Z4594 u107 107),Z804,Z804⟩,⟨Z1637,(R (R Z5724 u107 107) u127 127),Z1637,Z1637⟩,⟨(R Z2475 u64 64),Z7003,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z270,Z3741,Z7780,Z270⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4957 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u100 Z1850 100),Z6695,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2666,Z7159,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5262 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1975 u110 110),Z6803,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z7290,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z654,Z4362,Z654,Z654⟩,⟨Z1393,Z5513,Z1393,Z1393⟩,⟨Z2212,Z6898,Z2212,Z2212⟩,⟨Z3321,Z7483,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7647 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4627 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,(R (R Z5790 u107 107) u114 114),Z1656,Z1656⟩,⟨(R Z2503 u110 110),Z7038,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z302 7),Z3784,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1079,Z4984,Z1079,Z1079⟩,⟨(R u100 Z1866 100),Z6733,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u117 Z2752 117),Z7198,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4098 u114 114),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5297 u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2012 71),Z6825,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),(R Z7343 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z684,(R Z4400 u114 114),Z684,Z684⟩,⟨Z1481,(R (R Z5558 u107 107) u127 127),Z1481,Z1481⟩,⟨Z2316,Z6920,Z2316,Z2316⟩,⟨Z3380,Z7506,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7714,(R u65 Z68 65)⟩,⟨(R u26 Z882 26),Z4666,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u65 Z1703 65),(R Z5822 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u58 58),Z7068,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3841,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,(R Z5030 u114 114),Z1106,Z1106⟩,⟨(R u117 Z1909 117),(R Z6754 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 Z2790 62),Z7223,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4220 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6847 u28 28),Z2058,Z2058⟩,⟨Z3106,Z7404,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z719 7),Z4442,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5599 u107 107),Z1554,Z1554⟩,⟨(R u62 Z2362 62),Z6948,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7529 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3679,(R Z7751 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z966 u84 84),Z4704,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1776,(R Z5868 u127 127),Z1776,Z1776⟩,⟨Z2646,Z7092,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z342 7),Z3878,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5216 u114 114),Z1128,Z1128⟩,⟨Z1946,Z6782,Z1946,Z1946⟩,⟨(R u56 Z2884 56),(R Z7254 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z628,Z4318,Z628,Z628⟩,⟨Z1372,Z5481,Z1372,Z1372⟩,⟨(R u106 Z2164 106),Z6881,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3201 126),Z7441,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z765 12),Z4523,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1591,(R Z5631 u127 127),Z1591,Z1591⟩,⟨Z2429,Z6975,Z2429,Z2429⟩,⟨Z3503,Z7581,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,Z7615,(R u65 Z19 65)⟩,⟨Z808,(R (R Z4599 u107 107) u114 114),Z808,Z808⟩,⟨Z1641,(R Z5731 u127 127),Z1641,Z1641⟩,⟨(R Z2480 u64 64),Z7016,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z287,Z3756,Z7796,Z287⟩,⟨(R Z1049 u53 53),Z4961,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1854 100),Z6716,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2671 56),Z7167,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4068,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5278 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z6808 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7295,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z667,Z4371,Z667,Z667⟩,⟨(R (R Z1443 u76 76) u90 90),Z5519,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2249 12),Z6904,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3327,Z7487,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7688 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4642,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z5797 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z7042,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3822,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,(R Z4990 u127 127),Z1088,Z1088⟩,⟨(R u100 Z1870 100),(R Z6738 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u117 Z2761 117),Z7202,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z500 12),Z4104,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1229 u84 84),Z5305,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2019 71),Z6833,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z7357 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z695,Z4414,Z695,Z695⟩,⟨(R Z1495 u125 125),Z5564,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2321,Z6925,Z2321,Z2321⟩,⟨Z3386,Z7513,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z87,Z3647,Z7725,Z87⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4671 u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5830,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2620,Z7073,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z3860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,(R Z5036 u114 114),Z1113,Z1113⟩,⟨Z1924,Z6761,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z7235,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z559 12),Z4227,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5442 u127 127),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2071,Z6858,Z2071,Z2071⟩,⟨Z3117,Z7408,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z725 7),(R Z4447 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1563,Z5606,Z1563,Z1563⟩,⟨Z2402,Z6957,Z2402,Z2402⟩,⟨Z3451,Z7550,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,(R Z7758 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),(R Z4730 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1788 u36 36),Z6247,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z7097 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,Z6790,Z1951,Z1951⟩,⟨(R u56 Z2897 56),Z7262,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z635,Z4338,Z635,Z635⟩,⟨Z1376,(R Z5488 u114 114),Z1376,Z1376⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6886,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z773,(R Z4530 u114 114),Z773,Z773⟩,⟨(R Z1603 u127 127),(R Z5637 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6980,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3512,Z7586,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7629,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4604 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,(R Z5737 u127 127),Z1646,Z1646⟩,⟨Z2488,Z7021,Z2488,Z2488⟩⟩,⟨⟨Z291,Z3760,Z7833,Z291⟩,⟨(R u117 Z1056 117),(R Z4970 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1858 100),Z6720,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7176,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4080,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,Z5285,Z1184,Z1184⟩,⟨(R u7 Z1992 7),Z6813,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7310 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4386 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1447,Z5537,Z1447,Z1447⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6909,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7692 u28 28),(R u1 Z42 1)⟩,⟨Z864,(R Z4647 u127 127),Z864,Z864⟩,⟨Z1680,(R (R Z5805 u107 107) u114 114),Z1680,Z1680⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3826,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),Z5010,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u53 53),Z6746,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7210,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4118 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5423,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2024,Z6837,Z2024,Z2024⟩,⟨(R (R Z3069 u107 107) u127 127),Z7383,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4419 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1499 u125 125),Z5570,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,Z6931,Z2339,Z2339⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R Z7737 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z919 20),(R Z4676 u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1739 100),(R Z5841 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2632,Z7080,Z2632,Z2632⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨Z1118,(R Z5045 u114 114),Z1118,Z1118⟩,⟨Z1928,Z6765,Z1928,Z1928⟩,⟨(R u56 Z2834 56),Z7243,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4232 u114 114),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1341,(R Z5458 u114 114),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6869,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3121 u122 122),Z7418,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),Z4452,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1574,(R (R Z5619 u107 107) u114 114),Z1574,Z1574⟩,⟨Z2409,Z6964,Z2409,Z2409⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3719,(R Z7763 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z977 20),Z4929,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z1794 100),(R Z6363 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,(R Z7118 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5236,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z6794,Z1957,Z1957⟩,⟨(R (R u56 Z2904 56) u64 64),Z7277,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z644,Z4343,Z644,Z644⟩,⟨Z1385,(R Z5494 u114 114),Z1385,Z1385⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6890,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7450 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z778,Z4545,Z778,Z778⟩,⟨Z1614,Z5645,Z1614,Z1614⟩,⟨Z2454,Z6988,Z2454,Z2454⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41219 ok41219)
