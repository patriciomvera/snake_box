import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293467) (lf 91269531746326) (lf 57349)) (node (lf 14966579355) (lf 1080989263955099748) (lf 14966579355) (lf 14966579355)) (node (lf 17248559281) (lf 8265042170506912530496) (lf 17248559281) (lf 17248559281)) (node (lf 123710025162959) (lf 1130511270421233712) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 9740205138888510980100) (lf 3244369) (lf 96767761055776) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 1035953265466703896) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029808365607) (lf 5903624711100845686792) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14026940557) (lf 3473791) (lf 7969885249331675054128) (lf 14026940557)) (node (lf 846773498580123788) (lf 9150611967044938924060) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714439) (lf 1130517864806744072) (lf 16040714439) (lf 16040714439)) (node (lf 202317723467824) (lf 8781559980984648679432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 18143619768329) (lf 1053941278180196404) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 1130512368456482842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105589) (lf 6493947549655459119124) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597573) (lf 3195179) (lf 8191237156723686408214) (lf 1597573)) (node (lf 53330676293657) (lf 1035913683047514136) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 8412697187890150195264) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 138003609010270) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 8191291205416773091360) (lf 9887580933094851559428)) (node (lf 88859811120685952352403462) (lf 8855211860285916020764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 8855464093750886432854) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071983720075411622) (lf 7674521149379438624776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10134659219) (lf 1105944) (lf 936859785918808138) (lf 10134659219)) (node (lf 16040452267) (lf 8633895976193365557292) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595529) (lf 1130500272888872972) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023669) (lf 6272568601973985820684) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 12886040640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1396180759362289686) (lf 8265105214304626065460) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 66526426767385) (lf 1103489671583268896) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 7453223277486374420500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 122055857782806) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 1008906378532012056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369543813) (lf 9150639008433912496192) (lf 15369543813) (lf 15369543813)) (node (lf 1153045214564909216) (lf 1130525565549002822) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 647175) (lf 3391851) (lf 7453376408669798318116) (lf 647175)) (node (lf 96768164659336) (lf 8855256896282189807644) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772377291) (lf 8855491117547673960538) (lf 15772377291) (lf 15772377291)) (node (lf 1126029114627145898) (lf 7674584199774221926408) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 29139004465157) (lf 810733704162213916) (lf 111063828348996) (lf 29139004465157)) (node (lf 11216124835161333661712) (lf 126455380754476) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107586627) (lf 1103489670777962516) (lf 6107586627) (lf 6107586627)) (node (lf 2040053) (lf 7969732107153134878732) (lf 2040053) (lf 2040053))) (node (node (lf 1946378253) (lf 1117002667811340360) (lf 1946378253) (lf 1946378253)) (node (lf 3422904347) (lf 8633941017687197483062) (lf 3422904347) (lf 3422904347)) (node (lf 6107586587) (lf 138001461313572) (lf 6107586587) (lf 6107586587)) (node (lf 3178761) (lf 1071961174851829780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 12751945754) (lf 13221798021)) (node (lf 15235080355) (lf 15301640216) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 119861129461846) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 1103503968992739416) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 3539315) (lf 108862791794726) (lf 1695919)) (node (lf 26941055131685) (lf 126454307012636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1103464381204840456) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 972881982244192264) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447049751) (lf 900814488306286599) (lf 114362765934666) (lf 47832447049751)) (node (lf 132504104607889) (lf 8634112148975479734316) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 1103490770423824406) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 7969903243938975268876) (lf 16712130743) (lf 16712130743))) (node (node (lf 846764701413228684) (lf 16107044871) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 1103503965637296166) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 6051225692985136201750) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3277089) (lf 8781415873493153955862) (lf 548869)) (node (lf 8191210140627843104918) (lf 1117019160485757030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 125357211287616) (lf 1597507) (lf 1597507)) (node (lf 1008928926708973774) (lf 1103496269726875696) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 13490069641) (lf 3342675) (lf 12751994912) (lf 13490069641)) (node (lf 15369412773) (lf 1053968763756265496) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 131956697071716) (lf 48933703852041) (lf 48933703852041)) (node (lf 13208400242012121219142) (lf 7305577260705321746440) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879587985) (lf 1105931) (lf 118759067680816) (lf 11879587985)) (node (lf 3288719403) (lf 6715425585324827770924) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 16442785800) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419117745) (lf 118756383326216) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 48930482233365) (lf 12214919222) (lf 48930482233365) (lf 48930482233365)) (node (lf 169328347742228) (lf 109963242962996) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798002144061472918) (lf 1130525562596212762) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652382) (lf 84672327663636) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597575) (lf 3391789) (lf 7969885235038023893014) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 864785690750451736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 1103490773510832196) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9731940485) (lf 3514795) (lf 130852622024736) (lf 9731940485)) (node (lf 15503581351) (lf 7379508363183486566428) (lf 15503581351) (lf 15503581351)) (node (lf 972888033719779464) (lf 9150639020528540401750) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 5903651732698609958920) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 123154362794008) (lf 1071967774740168778) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 8043645201829859950636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16175079633) (lf 1130512367516958732) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 5903651734897633214476) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 1116998269764829248) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292311) (lf 8486484157588052852788) (lf 12819292311) (lf 12819292311)) (node (lf 136903762043081) (lf 1130514567882424352) (lf 136903762043081) (lf 136903762043081)) (node (lf 3252619) (lf 855777397621211156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 6493974574551758274586) (lf 2483200005)) (node (lf 2617548835) (lf 1116992771199516696) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 125357748158536) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913040483) (lf 1103496271471706186) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187975) (lf 3244399) (lf 108862657576996) (lf 1187975)) (node (lf 7181000739) (lf 8043645193033766928412) (lf 7181000739) (lf 7181000739)) (node (lf 14027415749) (lf 9150621011627589025888) (lf 14027415749) (lf 14027415749)) (node (lf 7584211051) (lf 91268592222216) (lf 7584211051) (lf 7584211051))) (node (node (lf 99516339626117) (lf 10470088732) (lf 122058944790596) (lf 99516339626117)) (node (lf 12953460911) (lf 8043744281021662281772) (lf 12953460911) (lf 12953460911)) (node (lf 14430134467) (lf 16442884116) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 7969759128750899150860) (lf 991351) (lf 991351))) (node (node (lf 1946329101) (lf 14630838362) (lf 1946329101) (lf 1946329101)) (node (lf 172626681348122) (lf 8043681236124437119030) (lf 172626681348122) (lf 172626681348122)) (node (lf 122610245066955) (lf 16443015204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3162439) (lf 7969885237237047148570) (lf 188423)) (node (lf 1351717) (lf 16643981336) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 128657222615126) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 16443490398) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3424633) (lf 855780697632538666) (lf 2214731789)) (node (lf 1351106279510458404) (lf 8043744272225569259548) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 1130491476527284232) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 7453367386077380771848) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615985488019) (lf 981879282806915079) (lf 118761215164496) (lf 100615985488019)) (node (lf 434227) (lf 9150666019036560490540) (lf 434227) (lf 434227)) (node (lf 122610110882003) (lf 1103500666028621846) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 118756651761676) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 16643981323) (lf 2214846491) (lf 2214846491)) (node (lf 21475368992) (lf 8412724203990356328502) (lf 21475368992) (lf 21475368992)) (node (lf 6510338135) (lf 1103512761730449446) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 7969687076654419230742) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 909831588400414742) (lf 286739)) (node (lf 53328528793629) (lf 1117024658312331376) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 136352327729216) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 16443113520) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 352267) (lf 3178841) (lf 8191237162221244547104) (lf 352267)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 136354877866086) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526567) (lf 8191020976244990836744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675923) (lf 85770966892568) (lf 936856487383924804) (lf 1543675923)) (node (lf 7449468971) (lf 8043591158634331406380) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 1130491476795719692) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153054011731607728) (lf 5682263784414951669772) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10330573011789929414664) (lf 1008906378532012039) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058213) (lf 119858847760436) (lf 12685058213) (lf 12685058213)) (node (lf 66526963769431) (lf 1103472079396962336) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 7305631310497920057364) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3211569) (lf 7674755344256643710998) (lf 1335443)) (node (lf 123708011454623) (lf 1035922479140667416) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459205866317692932) (lf 9150593972437638709312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 141302345490641) (lf 1130525565414785092) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95118293049477) (lf 3424613) (lf 93469494558756) (lf 95118293049477)) (node (lf 11879637157) (lf 8486313007608072929308) (lf 11879637157) (lf 11879637157)) (node (lf 12175256455500754599946) (lf 8855446081551400173658) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545429098538) (lf 7305631303900850290696) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161240211) (lf 128651921014808) (lf 999917877283504216) (lf 14161240211)) (node (lf 35737416605713) (lf 8855301941074556616748) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 16442818572) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 981870491076804746) (lf 13422911560) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1499317) (lf 9150639001836842729524) (lf 1499317) (lf 1499317)) (node (lf 136354476007638) (lf 16442982432) (lf 136354476007638) (lf 136354476007638)) (node (lf 3318163) (lf 855780696156143636) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 7453223280784909303834) (lf 10000343173)) (node (lf 3422871587) (lf 1035933474257109016) (lf 3422871587) (lf 3422871587)) (node (lf 56630687883331) (lf 136352864600136) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024067) (lf 16845979722) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302667) (lf 3408241) (lf 111061680865316) (lf 1302667)) (node (lf 129204227498147) (lf 8855301932278463594524) (lf 129204227498147) (lf 129204227498147)) (node (lf 13960298692) (lf 8855491124144743727206) (lf 13960298692) (lf 13960298692)) (node (lf 7584210991) (lf 855780695350837256) (lf 7584210991) (lf 7584210991))) (node (node (lf 98966046916740) (lf 981870490002604060) (lf 8191291226307494019142) (lf 98966046916740)) (node (lf 11879686289) (lf 9150548925446248644652) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 1130493676490096662) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974951) (lf 96766418878476) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 15033524320) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058221) (lf 125356540198966) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868874) (lf 1130500274633703462) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244301) (lf 8191264177221939052564) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3342663) (lf 114359544709146) (lf 1237127)) (node (lf 55528357404677) (lf 1053959967663112216) (lf 55528357404677) (lf 55528357404677)) (node (lf 8486466157489772093574) (lf 125358956118106) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 5682227753418909384712) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 3288473609) (lf 3539321) (lf 12752076842) (lf 3288473609)) (node (lf 95119232770189) (lf 8855419025868775440412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1130500272620437512) (lf 14027448523) (lf 14027448523)) (node (lf 8855513644349823500462) (lf 7674737322161552801800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 819742003734659206) (lf 1116987274648551468) (lf 130856380121176) (lf 819742003734659206)) (node (lf 417827) (lf 7896026217641687826484) (lf 417827) (lf 417827)) (node (lf 135804653084887) (lf 16845553686) (lf 135804653084887) (lf 135804653084887)) (node (lf 25233924184) (lf 6493929535256949604372) (lf 25233924184) (lf 25233924184))) (node (node (lf 6375596059) (lf 1035945571099918422) (lf 6375596059) (lf 6375596059)) (node (lf 12953575585) (lf 9150611981338590085174) (lf 12953575585) (lf 12953575585)) (node (lf 6376087631) (lf 1130512369530224682) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 7969714098252183502870) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1071961174986047510) (lf 1106053)) (node (lf 53328528777241) (lf 10469212184) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8634040102376557953088) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 134703731949642) (lf 6510338129) (lf 6510338129))) (node (node (lf 1400971) (lf 3342685) (lf 8191246169420499304480) (lf 1400971)) (node (lf 10846928735012479320070) (lf 8043555121041219354652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 8855419057754612645974) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 855766401699463176) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3422740499) (lf 98965375057944) (lf 909835989131280454) (lf 3422740499)) (node (lf 12819243183) (lf 7084369473998944649260) (lf 12819243183) (lf 12819243183)) (node (lf 14027448521) (lf 1130494775330652172) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 7969660049559096819724) (lf 811091) (lf 811091))) (node (node (lf 2080612379) (lf 1080963973643681803) (lf 2080612379) (lf 2080612379)) (node (lf 9002857884217955877012) (lf 128654940913716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 1130496975696117792) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952513) (lf 87970862596116) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3375413) (lf 114359276273686) (lf 1089541)) (node (lf 123708011454609) (lf 12080021528) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 9150611986836148224064) (lf 15369543875) (lf 15369543875)) (node (lf 141302345441441) (lf 1130514570432561222) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 909831589339938852) (lf 6346382602072256233604)) (node (lf 1450149) (lf 100066027552796) (lf 1450149) (lf 1450149)) (node (lf 14698537163) (lf 9150612001129799385178) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 87970057289736) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29138736029715) (lf 774704900767711243) (lf 15973466222) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 117659287601196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1103469879568367636) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 1026930675263766600) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581237) (lf 8043645207327418089526) (lf 1581237) (lf 1581237)) (node (lf 1794139) (lf 1130494776941264932) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 909831588266197012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 7969786158045244817434) (lf 11074117765)) (node (lf 12013838499) (lf 1008916274136809496) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 9150593976835685220424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 1130525566220091472) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 3539313) (lf 972881984257458214) (lf 1433735)) (node (lf 1053937981860438154) (lf 117658213859356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13960249484) (lf 1103458883646619656) (lf 13960249484) (lf 13960249484)) (node (lf 7449960495) (lf 882809989696618504) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238247673875) (lf 1053928084040663068) (lf 122059079008326) (lf 30238247673875)) (node (lf 132503030833297) (lf 8855419034664868462636) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1130500273559961622) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638221) (lf 15435874311) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144030826654) (lf 136351656640566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794715) (lf 1130512369261789222) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 118757188632596) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 91270202834976) (lf 13745036271621)) (node (lf 11611185315) (lf 1117012562409111576) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 136354072559706) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788370084) (lf 6493884492663606050824) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5436219409) (lf 3359103) (lf 118758665027626) (lf 5436219409)) (node (lf 103915728511117) (lf 8634085118581622439964) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1103490769484300296) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 7674755336560062316552) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 12080021515) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388643) (lf 9150404814656219037748) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1130494776270176282) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056427) (lf 7969669061156398088212) (lf 2056427) (lf 2056427))) (node (node (lf 12819112095) (lf 1053965467436007520) (lf 12819112095) (lf 12819112095)) (node (lf 12953559217) (lf 9150666024534118629430) (lf 12953559217) (lf 12953559217)) (node (lf 105784551419033653416149022) (lf 16443064362) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 6493992586751244533782) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 6494019608349008805910) (lf 90117)) (node (lf 12819095703) (lf 1117018060974129252) (lf 12819095703) (lf 12819095703)) (node (lf 17248559265) (lf 117660629778496) (lf 17248559265) (lf 17248559265)) (node (lf 123710025162911) (lf 1103490772168654896) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9740205143286557491204) (lf 3342673) (lf 909831589071503392) (lf 9740205143286557491204)) (node (lf 11611185285) (lf 1053967664244621336) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 56631493189671) (lf 6272559592575707807752) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715081) (lf 3506559) (lf 108863462883376) (lf 10805715081)) (node (lf 846771849111306380) (lf 8855473069064303984668) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 1103500665089097736) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363537) (lf 7969930263337716285448) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48930482233367) (lf 1116991672695062580) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347856932) (lf 8486367063997741006900) (lf 169328347856932) (lf 169328347856932)) (node (lf 8191327264458147414166) (lf 1103492969715548186) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105533) (lf 855768601528057876) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1138823) (lf 3244331) (lf 107762206408726) (lf 1138823)) (node (lf 53330676293649) (lf 1053928081825431576) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 8486484164185122619456) (lf 15235342531) (lf 15235342531)) (node (lf 6510288929) (lf 2007230) (lf 6510288929) (lf 6510288929))) (node (node (lf 9887652990688889487364) (lf 3342687) (lf 8191327234213792120864) (lf 9887652990688889487364)) (node (lf 12282290339) (lf 9150359765465805717532) (lf 12282290339) (lf 12282290339)) (node (lf 119311039013001) (lf 9150611998930776129622) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108012517094375590) (lf 7969669054559328321544) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 196619) (lf 972888582937837642) (lf 10403094675)) (node (lf 12819226791) (lf 9150404810258172526636) (lf 12819226791) (lf 12819226791)) (node (lf 15101206729) (lf 134702926233612) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 6493929530858903093260) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 963875882433953856) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396180759362191382) (lf 8855401024664405458996) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12691900407449987498056) (lf 1130511269347491872) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195139) (lf 7969732111551181389844) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 130851950936086) (lf 1409392645)) (node (lf 1008911880453079184) (lf 1026920777309929496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026930679425286276) (lf 117661166649416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564843680) (lf 16443293766) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647215) (lf 3441003) (lf 7674737337554715590692) (lf 647215)) (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 9150639022727563657306) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444022773874507946) (lf 7969732104954111623176) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 83417800140907063963435012) (lf 819740897712504839) (lf 8191291225207982391364) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 128654404042796) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 1103492969312894996) (lf 6107586579) (lf 6107586579)) (node (lf 2007269) (lf 90169349013516) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 14362001415) (lf 18143888187405) (lf 18143888187405)) (node (lf 21072592938) (lf 8855301946572114755638) (lf 21072592938) (lf 21072592938)) (node (lf 6107521051) (lf 1103492970386636836) (lf 6107521051) (lf 6107521051)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7453367395972985421850) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 15435874328) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 123159664394326) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442819) (lf 16443441240) (lf 15772442819) (lf 15772442819))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 111061815083046) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 128653330300956) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1130485978969063432) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090831) (lf 999903580008464392) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 900814492534374444) (lf 8191327257303536304202) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 8855473077860397006892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 8191264172823892541452) (lf 16577781975) (lf 16577781975))) (node (node (lf 846763051944411276) (lf 16107044875) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015575691422) (lf 8486484158687564480566) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 6272586621870053474326) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3178789) (lf 7305703369191469744150) (lf 286727)) (node (lf 1318945) (lf 1080992560946429959) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 126456722931776) (lf 4765294659) (lf 4765294659)) (node (lf 8265145767599913156766) (lf 1130517867491098672) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 900799099506311300) (lf 3359063) (lf 1071961175657136160) (lf 900799099506311300)) (node (lf 15369281669) (lf 1080992560946429976) (lf 15369281669) (lf 15369281669)) (node (lf 12101460469257547055112) (lf 136354743648356) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13208400242012121219110) (lf 7453151213295266594824) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14027071633) (lf 117656804573195) (lf 122057602613296) (lf 14027071633)) (node (lf 3288719399) (lf 7084360466799689891884) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 16845438984) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541456) (lf 8781623031379431981064) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 48929945329673) (lf 12214255627) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058227) (lf 8265042163909842763828) (lf 12685058227) (lf 12685058227)) (node (lf 9076798001593970114710) (lf 16442933274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25636552814) (lf 6125039689778361270292) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1204363) (lf 3440941) (lf 8191246163922941165590) (lf 1204363)) (node (lf 87046201075363972919787536) (lf 11543085080) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1130517868833275972) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293082253) (lf 3539297) (lf 91270471270436) (lf 95118293082253)) (node (lf 15503646887) (lf 98966515908636) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211819656) (lf 8412724223781565628506) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030076801067) (lf 7453178234893030866952) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12013723795) (lf 125351036649479) (lf 972891881472720976) (lf 12013723795)) (node (lf 1450033) (lf 8412580083304722071596) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1130514566540247052) (lf 15101206673) (lf 15101206673)) (node (lf 2056439) (lf 6051225687487578062860) (lf 2056439) (lf 2056439))) (node (node (lf 711654513434574986) (lf 13422362631) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16577454263) (lf 8855419039062914973748) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930377) (lf 1130517866417356832) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 855771900465643546) (lf 4630683653)) (node (lf 2885984291) (lf 12885426200) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 126457259802696) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181475939) (lf 1130517869235929162) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302673) (lf 3285391) (lf 7674755351953225105444) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8265006121918684200988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027415693) (lf 9150639026026098540640) (lf 14027415693) (lf 14027415693)) (node (lf 7584211047) (lf 6494019600652427411464) (lf 7584211047) (lf 7584211047))) (node (node (lf 810733704834072708) (lf 10470121500) (lf 130855037943876) (lf 810733704834072708)) (node (lf 16174686383) (lf 8412679162496524402732) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 16845537300) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 93467883945996) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 15033171975) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 117659958689846) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 16845668388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 108861583835156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3211591) (lf 7674755346455666966554) (lf 319495)) (node (lf 55528357404707) (lf 981902372551442456) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 131955757547606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 55531981545509) (lf 16846143582) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288473613) (lf 3449251) (lf 7969786166841337839658) (lf 3288473613)) (node (lf 1351106279510409228) (lf 9150548916650155622428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1130493675550572552) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 7674728314962298044424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118208171532435) (lf 1026915279751708679) (lf 122059750096976) (lf 118208171532435)) (node (lf 3557187619) (lf 7084369478396991160372) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 1130522263792844822) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161176) (lf 5903633724897170210836) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 16644137080) (lf 2214846487) (lf 2214846487)) (node (lf 175926222913568) (lf 8855446061760190873654) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338127) (lf 1103478677137915946) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 855771900197208086) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 972881983183716374) (lf 548883)) (node (lf 35736342749209) (lf 774704900767711256) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570617411) (lf 8265105220901695832128) (lf 5570617411) (lf 5570617411)) (node (lf 1004422578034032798) (lf 16845766704) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 614411) (lf 3211609) (lf 107762877497376) (lf 614411)) (node (lf 1368103) (lf 6715389547731715719196) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 131957099724906) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 81372987424776) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 85771235328024) (lf 972885284402954308) (lf 1812111379)) (node (lf 7449468967) (lf 8486313016404165951532) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 1103472078054785036) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663295664) (lf 6272559594774731063308) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10330573015638421454856) (lf 1035927976698888199) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12685058197) (lf 123157382692916) (lf 12685058197) (lf 12685058197)) (node (lf 53332287348761) (lf 1130493677161185312) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018081) (lf 7453205263087864905748) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7969903249436533407766) (lf 1597587)) (node (lf 106113677893777) (lf 1053936877918584856) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953940559313576148996) (lf 8486529200181396406336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025113761) (lf 16443277380) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10537246853) (lf 3457381) (lf 855780697229885476) (lf 10537246853)) (node (lf 1368229) (lf 8855247889082935050268) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 9150593986731289870426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630363545428901930) (lf 7453205256490795139080) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7748434236364146507923) (lf 128652189450264) (lf 14497071192) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 16845471756) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056419) (lf 7969687071156861091852) (lf 2056419) (lf 2056419))) (node (node (lf 981871590588432522) (lf 963880280480464968) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581239) (lf 7379562420672666271798) (lf 1581239) (lf 1581239)) (node (lf 136354006221000) (lf 16845635616) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326211) (lf 7969786154746709934100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 7969732114849716273178) (lf 11074084997)) (node (lf 6644097059) (lf 1053947873035026456) (lf 6644097059) (lf 6644097059)) (node (lf 56630687948871) (lf 8265105225299742343240) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913024035) (lf 1130534361910591562) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433739) (lf 3441009) (lf 8781559996377811468324) (lf 1433739)) (node (lf 129204361715875) (lf 9150449837458353291292) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362766885004) (lf 9150639029324633423974) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449960551) (lf 7674638242969750470664) (lf 7449960551) (lf 7449960551))) (node (node (lf 810733704834072708) (lf 1008892087766876188) (lf 114362497499206) (lf 810733704834072708)) (node (lf 16174686381) (lf 8265123224305089069100) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 1103473178237517846) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 909831587729326092) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 15301640199) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 126456051843126) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967331868826) (lf 134702926446630) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 111060607123476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3424585) (lf 118757591285786) (lf 1368199)) (node (lf 55528894275589) (lf 1117010363385823256) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466157489704943750) (lf 126458467762266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 195719848296484) (lf 5903588682303826657288) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 5435957257) (lf 3187075) (lf 1071961176328224810) (lf 5435957257)) (node (lf 103915460059277) (lf 9150566931048665137180) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448519) (lf 134702926200840) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913600174) (lf 7969885227341442498568) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 963857191810515078) (lf 1116987274916986924) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417811) (lf 8043600170231632674868) (lf 417811) (lf 417811)) (node (lf 122610110881943) (lf 1130534358420930582) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130777) (lf 855766402504769556) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 8634112154473037873206) (lf 17248559295) (lf 17248559295)) (node (lf 6376087583) (lf 1130514568553513002) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 8191075027137100775446) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7305793441184017317910) (lf 1138821)) (node (lf 53330676293661) (lf 981870486713761816) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 8855401031261475225664) (lf 14161584323) (lf 14161584323)) (node (lf 6510338081) (lf 138002266832970) (lf 6510338081) (lf 6510338081))) (node (node (lf 1663115) (lf 3211615) (lf 108862389141536) (lf 1663115)) (node (lf 10847144907794593103878) (lf 8264916049926136627228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 9150566962934502342742) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805189808295) (lf 7231799291609604079624) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570224147) (lf 100064618266648) (lf 936857586895552582) (lf 5570224147)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 15101206735) (lf 1103475376589717516) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 81373255860236) (lf 811059) (lf 811059))) (node (node (lf 1946378259) (lf 1116992772206690358) (lf 1946378259) (lf 1946378259)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 1130500274231050272) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 6272631656766815633428) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3391797) (lf 8191327228716233981974) (lf 872488965)) (node (lf 864779649745649808) (lf 1116991671687872536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15369576645) (lf 8634112159970596012096) (lf 15369576645) (lf 15369576645)) (node (lf 141302345375905) (lf 1130517868967493702) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 139271) (lf 3424615) (lf 972881984123240484) (lf 139271)) (node (lf 11879620745) (lf 8043600157037493141532) (lf 11879620745) (lf 11879620745)) (node (lf 15772278987) (lf 8634112174264247173210) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498763978) (lf 6272631650169745866760) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 29139004465171) (lf 774704907143184412) (lf 7969885260326791331908) (lf 29139004465171)) (node (lf 11216124835161333678124) (lf 119858310889516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7969714092754625363980) (lf 1859763) (lf 1859763))) (node (node (lf 2214830107) (lf 1035937874518523976) (lf 2214830107) (lf 2214830107)) (node (lf 2039989) (lf 8265006136212335362102) (lf 2039989) (lf 2039989)) (node (lf 6376087635) (lf 1103475378200330276) (lf 6376087635) (lf 6376087635)) (node (lf 3514795) (lf 936853186030469140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 96767358402586) (lf 13221601413)) (node (lf 15235063971) (lf 14362001432) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 8634112164368642523208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 16443375696) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 3359091) (lf 12752044070) (lf 1695879)) (node (lf 1053936882281627786) (lf 119857237147676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 891817188951375880) (lf 7449927759) (lf 7449927759))) (node (node (lf 47830433718291) (lf 1116978477548142599) (lf 130855172161606) (lf 47830433718291)) (node (lf 12953460881) (lf 8486511174787770613804) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 134702926315542) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386137229) (lf 15436144742) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550638) (lf 8486466144289054965814) (lf 105565935550638) (lf 105565935550638)) (node (lf 745501) (lf 1130514568285077542) (lf 745501) (lf 745501)) (node (lf 3260687) (lf 8781623037976501747732) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 7969759139746015428640) (lf 40133852274697)) (node (lf 12148056227) (lf 1035951066443415576) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 125359358771296) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099004218327990436) (lf 7453115184498247565320) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9731940489) (lf 3383707) (lf 972881984928546864) (lf 9731940489)) (node (lf 103915460010125) (lf 8855446047466539712540) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972619) (lf 1130512367248523272) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 7969903241739952013320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 12080734260) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 7379562419573154644020) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 1130496975293464602) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056411) (lf 82473304375316) (lf 2056411) (lf 2056411))) (node (node (lf 14966595743) (lf 1117015860944044039) (lf 14966595743) (lf 14966595743)) (node (lf 12953559201) (lf 109964048269376) (lf 12953559201) (lf 12953559201)) (node (lf 123710025195735) (lf 16845717546) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 7305649325995941199894) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 7305676347593705472022) (lf 155653)) (node (lf 14966579351) (lf 1053968763756265483) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 119859653066816) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245099727) (lf 1130512369932877872) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9740205143287027277830) (lf 3227987) (lf 936853186835775520) (lf 9740205143287027277830)) (node (lf 15369347237) (lf 1080989262411497496) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 855765302187819016) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456905) (lf 3539327) (lf 111062486171696) (lf 11879456905)) (node (lf 846773498580074636) (lf 9150638988642703196188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297862) (lf 1130522262853320712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363505) (lf 114358336749576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945346057) (lf 900819990092513334) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347856916) (lf 8855301945472603127860) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798002144061571222) (lf 1130514567479771162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007229) (lf 7453178241490100633620) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1204359) (lf 3260715) (lf 7453376400973216923670) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 1116978477548142616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 8634058116775067467840) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 2056382) (lf 6510223393) (lf 6510223393))) (node (node (lf 9887652997286160605194) (lf 3375457) (lf 118757993938976) (lf 9887652997286160605194)) (node (lf 15503515811) (lf 6715425576528734748700) (lf 15503515811) (lf 15503515811)) (node (lf 972891882211819716) (lf 8634112172065223917654) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720617126) (lf 8191029983444245594120) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013707411) (lf 1138712) (lf 999910180702109770) (lf 12013707411)) (node (lf 16040452263) (lf 7379562415175108132908) (lf 16040452263) (lf 16040452263)) (node (lf 16174948553) (lf 138001461116940) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 7453160222693544607756) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 963875882702389312) (lf 120407194837147) (lf 120407194837147)) (node (lf 12282388631) (lf 8265123228703135580212) (lf 12282388631) (lf 12282388631)) (node (lf 123709622509769) (lf 1103490771094913056) (lf 123709622509769) (lf 123709622509769)) (node (lf 3219847) (lf 91269397528596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 6051252716781923729434) (lf 2483134469)) (node (lf 1008911880453062800) (lf 1053942375476805656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 119860189937736) (lf 1630279) (lf 1630279)) (node (lf 1153045214162190496) (lf 16845946950) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 81605370723245044590002182) (lf 3457387) (lf 7969885242734605287460) (lf 81605370723245044590002182)) (node (lf 3154485291) (lf 105563585773596) (lf 3154485291) (lf 3154485291)) (node (lf 129207314768067) (lf 9150666044325327929434) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 819740903416971292) (lf 114362363281476) (lf 10182728842672787832836)) (node (lf 106114751783085) (lf 131952938975276) (lf 106114751783085) (lf 106114751783085)) (node (lf 12470404365078690807826) (lf 1103496267847827476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2007221) (lf 855777397084340236) (lf 2007221) (lf 2007221))) (node (node (lf 2214830101) (lf 14362402902) (lf 2214830101) (lf 2214830101)) (node (lf 21072592922) (lf 9150449851752004452406) (lf 21072592922) (lf 21072592922)) (node (lf 52232909905947) (lf 1130514568150859812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3178821) (lf 107762474844186) (lf 1105927)) (node (lf 15235113123) (lf 15704342552) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 125358687682646) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772442787) (lf 16846094424) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 3375481) (lf 8191327237512327004198) (lf 1187857)) (node (lf 24741897609229) (lf 131951865233436) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1130488177992351752) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 12751798280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 11543085063) (lf 118760812511306) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8855491092258906521644) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1103492969447112726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 111060070252556) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701413179532) (lf 16643981319) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 8855419040162426601526) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 16443031590) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 7305604289999667413014) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 7969786155846221561878) (lf 548871)) (node (lf 18144022470681) (lf 1117021359777448042) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033730115) (lf 128655746220096) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973726) (lf 1103500667773452336) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 106507) (lf 3424599) (lf 7305793446681575456800) (lf 106507)) (node (lf 125906229502117) (lf 1117021358502264856) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095304) (lf 128658296356966) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 13208400238163494748198) (lf 7674512142180183867400) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14027202705) (lf 123154362793995) (lf 891820491110137924) (lf 14027202705)) (node (lf 7449485359) (lf 7379508371979579588652) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 1130485979237498892) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541424) (lf 122054918258696) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 48930482233353) (lf 12214951990) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170917) (lf 8486403092794760036404) (lf 12148170917) (lf 12148170917)) (node (lf 1777753) (lf 16845586458) (lf 1777753) (lf 1777753)) (node (lf 25636552798) (lf 6272613642368306118676) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1335435) (lf 3457325) (lf 108861718052886) (lf 1335435)) (node (lf 106113677910173) (lf 963864884028997656) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530236715075) (lf 8486511185782886891584) (lf 55530236715075) (lf 55530236715075)) (node (lf 141302345490649) (lf 1103500669115629636) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10537279629) (lf 3375461) (lf 855777398694952996) (lf 10537279629)) (node (lf 127005875298467) (lf 8043591149838238384156) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211803272) (lf 8486511200076538052698) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 84671522357256) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 125353654517784) (lf 13960200272) (lf 14161207443)) (node (lf 35737416622125) (lf 8486367059599694495788) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948497) (lf 1130517865075179532) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 6272586616372495335436) (lf 2023651) (lf 2023651))) (node (node (lf 8043492070650799079562) (lf 13422878792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16577388695) (lf 9150566944242804670516) (lf 16577388695) (lf 16577388695)) (node (lf 1117015867454570696) (lf 1130522264463933472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3285391) (lf 7969759133148945661972) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 7453205266386399789082) (lf 4630814725)) (node (lf 6644080675) (lf 1008911876090232856) (lf 6644080675) (lf 6644080675)) (node (lf 47834057990211) (lf 128656283091016) (lf 47834057990211) (lf 47834057990211)) (node (lf 6778806339) (lf 1130525565817438282) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433745) (lf 3309935) (lf 7969903257133114802212) (lf 1433745)) (node (lf 96218878664867) (lf 8486367050803601473564) (lf 96218878664867) (lf 96218878664867)) (node (lf 13624713357) (lf 9150639028225121796196) (lf 13624713357) (lf 13624713357)) (node (lf 62129856897103) (lf 93467615510536) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 85771907383428) (lf 963856091224653852) (lf 7969903275824812474438) (lf 85771907383428)) (node (lf 132504104607919) (lf 8634040091381441675308) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 855780695619272716) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638235) (lf 15033491552) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 119858981978166) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1130534359360454692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7674755343157132083220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3227975) (lf 7969903251635556663322) (lf 581639)) (node (lf 55528894275619) (lf 1008923970718318616) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 136353804124246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 195719848542276) (lf 16443621486) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5435957261) (lf 3473785) (lf 96768432144426) (lf 5435957261)) (node (lf 97318390292645) (lf 8412697168098940895260) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1130494775062216712) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796814) (lf 107761266884616) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118209782145171) (lf 1026915282369413164) (lf 130855843250256) (lf 118209782145171)) (node (lf 450611) (lf 7379517383576880857140) (lf 450611) (lf 450611)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 25233924214) (lf 6051207677487115059220) (lf 25233924214) (lf 25233924214))) (node (node (lf 6375612447) (lf 981902375571374166) (lf 6375612447) (lf 6375612447)) (node (lf 12953575613) (lf 9150593966940080570422) (lf 12953575613) (lf 12953575613)) (node (lf 6510338079) (lf 1130500274902138922) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 7305631311597431685142) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 999903580947988502) (lf 548899)) (node (lf 18143888220177) (lf 810733698323546136) (lf 18143888220177) (lf 18143888220177)) (node (lf 5570650179) (lf 8412679173491640680512) (lf 5570650179) (lf 5570650179)) (node (lf 1843297) (lf 138001864179780) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3195229) (lf 7674737335355692335136) (lf 1155211)) (node (lf 56628540137507) (lf 94568469331996) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514274869385) (lf 136355146301546) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 5903633718300100444168) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570207763) (lf 94567060045848) (lf 13154893892) (lf 5570207763)) (node (lf 11879702699) (lf 8855247897879028072492) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1130493675819008012) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 855765302456254476) (lf 974947) (lf 974947))) (node (node (lf 10330573015638421438472) (lf 1053942377691824182) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12148056213) (lf 125356405981236) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882121) (lf 1103473178908606496) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 7969714097152671875092) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3260721) (lf 111060741341206) (lf 1597603)) (node (lf 123705863938193) (lf 1080958476085461016) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495683) (lf 8634103152771341254720) (lf 13490495683) (lf 13490495683)) (node (lf 141302345441489) (lf 16845930564) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11610988677) (lf 3539301) (lf 7969786163542802956324) (lf 11610988677)) (node (lf 1450151) (lf 9150395794262824747036) (lf 1450151) (lf 1450151)) (node (lf 12175328519692063694858) (lf 8634103167064992415834) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1630361895557480490) (lf 7969714090555602108424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220629) (lf 131950455947288) (lf 1071975471321563224) (lf 1220629)) (node (lf 62125695672337) (lf 109962706092076) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 1130534357749841932) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 6272613637970259607564) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 981894678989979720) (lf 1286173) (lf 1286173)) (node (lf 16711688375) (lf 105565330604086) (lf 16711688375) (lf 16711688375)) (node (lf 1117015867454570696) (lf 1130534359092019232) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 96766955749396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 7453250302382673575962) (lf 13221568645)) (node (lf 3422904355) (lf 1116998268757737496) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 8486466154184659615816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 1103500669920936016) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695883) (lf 3457393) (lf 8191327236412815376420) (lf 1695883)) (node (lf 783720904639398026) (lf 109961632350236) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13960298636) (lf 9150666050922397696102) (lf 13960298636) (lf 13960298636)) (node (lf 61030076833839) (lf 7969786148149640167432) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 98966516703364) (lf 1026906486276390940) (lf 8191327255104513048646) (lf 98966516703364)) (node (lf 106114751766673) (lf 8486484153190006341676) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721043) (lf 1130494776001740822) (lf 52232775721043) (lf 52232775721043)) (node (lf 974903) (lf 972881982512627724) (lf 974903) (lf 974903))) (node (node (lf 88521223348365) (lf 15301927012) (lf 88521223348365) (lf 88521223348365)) (node (lf 12684992669) (lf 128655075131446) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967331803290) (lf 138001461329958) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 114359142055956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3539273) (lf 8781623041275036631066) (lf 1630343)) (node (lf 10773132750418740527108) (lf 1008926169741606936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 128657491050586) (lf 1646665) (lf 1646665)) (node (lf 125909316706469) (lf 6051162634893771505672) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 3219847) (lf 108863060230186) (lf 3288604689)) (node (lf 103915728511141) (lf 8412724189696705167388) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 138001461084168) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 8191246156226359771144) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 963870385950048390) (lf 900818890580885556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148170915) (lf 8486322028001467220020) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1130491477735243802) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018073) (lf 7305586274501646270484) (lf 17249018073) (lf 17249018073))) (node (node (lf 10805829787) (lf 1053962166686400519) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 8855473083357955145782) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376054863) (lf 1130517867088445482) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 87970996813846) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 7453367393773962166294) (lf 1204357)) (node (lf 35736342700049) (lf 1008892084880637976) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 9150548936441364922432) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 138002669486160) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3244383) (lf 7969903254934091546656) (lf 1155085)) (node (lf 10847144912192639614982) (lf 8486276978811053899804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 8855446079352376918102) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108016365720846534) (lf 7305586267904576503816) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3422773267) (lf 109960223064088) (lf 972886383914582086) (lf 3422773267)) (node (lf 11745452199) (lf 100067101294636) (lf 11745452199) (lf 11745452199)) (node (lf 16174948559) (lf 1130496974353940492) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987))) (node (node (lf 6107144219) (lf 900825487650652224) (lf 6107144219) (lf 6107144219)) (node (lf 1396146124410372118) (lf 136351522422836) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332287234073) (lf 134702926397472) (lf 53332287234073) (lf 53332287234073)) (node (lf 1157561459784024256) (lf 6493992585651732906004) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 118757322850326) (lf 1409359877)) (node (lf 1008894837821505680) (lf 12214255640) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490495621) (lf 8855473088855513284672) (lf 13490495621) (lf 13490495621)) (node (lf 1153045214564909264) (lf 1103500669249847366) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 385041) (lf 3457383) (lf 12752027684) (lf 385041)) (node (lf 1351817) (lf 8264961085922410414108) (lf 1351817) (lf 1351817)) (node (lf 14698504387) (lf 8855473103149164445786) (lf 14698504387) (lf 14698504387)) (node (lf 1126030764498763946) (lf 6493992579054663139336) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 29139004497941) (lf 810733698323546119) (lf 8191246189211708604484) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 123156845821996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839151171) (lf 1103473178103300116) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 855774098549407756) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1053952273028038728) (lf 15944730714125) (lf 15944730714125)) (node (lf 2040001) (lf 8412580088802280210486) (lf 2040001) (lf 2040001)) (node (lf 6376087627) (lf 1103478676735262756) (lf 6376087627) (lf 6376087627)) (node (lf 3547567) (lf 972881983049498644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 909831588668850202) (lf 11074183301)) (node (lf 11476983971) (lf 14630469656) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 8855473093253559795784) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 16846028880) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 3391859) (lf 107763280150566) (lf 1433759)) (node (lf 1053937981793255562) (lf 123155772080156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 1103463281693196296) (lf 5436465227) (lf 5436465227)) (node (lf 7449927727) (lf 909831587460890632) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650343447) (lf 1116978478555529244) (lf 7969930299621600002122) (lf 30238650343447)) (node (lf 16174817457) (lf 9150593961442522431532) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470535) (lf 138001461198870) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 108861046964236) (lf 16712130791) (lf 16712130791))) (node (node (lf 720662262378037388) (lf 15435874315) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935550622) (lf 9150548930943806783542) (lf 105565935550622) (lf 105565935550622)) (node (lf 794653) (lf 1103496269055787046) (lf 794653) (lf 794653)) (node (lf 3293455) (lf 122055723565076) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 8781415878990712094752) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 1053965465221333016) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 126458870415456) (lf 48933703852103) (lf 48933703852103)) (node (lf 134155788124324) (lf 76974940848136) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10805715085) (lf 3408255) (lf 12752126000) (lf 10805715085)) (node (lf 846773498580123812) (lf 9150593952646429409308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714443) (lf 1103492968507588616) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713616) (lf 8191264170624869285896) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 13745439023113) (lf 963869285364187188) (lf 13745439023113) (lf 13745439023113)) (node (lf 819754100241744018) (lf 105565196386356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135804653068487) (lf 1130500273828397082) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105595) (lf 6051225691885624573972) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 1117015860944044043) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 7896107289032050409536) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195727) (lf 1130534359763107882) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 7453223278585886048278) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7453250300183650320406) (lf 286725)) (node (lf 14966841503) (lf 1080990361923141643) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 123158187999296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 122610245099679) (lf 1130514568956166192) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13490004101) (lf 3277139) (lf 972881983854805024) (lf 13490004101)) (node (lf 12148056197) (lf 1117018059967332376) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 128658162139236) (lf 48933166948361) (lf 48933166948361)) (node (lf 65427854647335) (lf 7231790284410349322248) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14026940553) (lf 9059893259) (lf 8191327243009885143088) (lf 14026940553)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130525561388253192) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 8191327221019652587528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143619751945) (lf 12214255623) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 9150449850652492824628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 1130517866014703642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754267570364) (lf 7969687075554907602964) (lf 140754267570364) (lf 140754267570364)))) (node (node (node (lf 1335431) (lf 3309867) (lf 7674737329858134196246) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 819749693805658136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 8855419045659984740416) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 138004682752110) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 8781623044573571514400) (lf 9887652997285959254020)) (node (lf 12282355879) (lf 7084360458003596869660) (lf 12282355879) (lf 12282355879)) (node (lf 936859236700815496) (lf 8855491115348650704982) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870067985174806694) (lf 82472499068936) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 117656804573208) (lf 13557547082) (lf 14161191059)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 1103490769752735756) (lf 14027399313) (lf 14027399313)) (node (lf 2007251) (lf 82472767504396) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 1035933476472012864) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292327) (lf 8412697181293080428596) (lf 12819292327) (lf 12819292327)) (node (lf 136904298930391) (lf 1130512368859136032) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227907) (lf 6494019607249497178132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 6272613645666841002010) (lf 4630618117)) (node (lf 1335331) (lf 1080963973643681816) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 123158724870216) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 1130534361642156102) (lf 1859683) (lf 1859683))) (node (node (lf 1187979) (lf 3539307) (lf 8191246171619522560036) (lf 1187979)) (node (lf 7181017131) (lf 7896071240443822080028) (lf 7181017131) (lf 7181017131)) (node (lf 8634058124478159274122) (lf 9150612004428334268512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7969741112153366380552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516339626131) (lf 10469212167) (lf 118760409858116) (lf 99516339626131)) (node (lf 132503030849709) (lf 136350985551916) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 1130525562193559572) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 2214830093) (lf 14362001419) (lf 2214830093) (lf 2214830093)) (node (lf 21072527386) (lf 109963377180726) (lf 21072527386) (lf 21072527386)) (node (lf 52232909840411) (lf 1130525563267301412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73735) (lf 3227973) (lf 7453376403172240179226) (lf 73735)) (node (lf 8338730055520019054755) (lf 16107044888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 8634112179769926238370) (lf 1103512765085892696) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 3408249) (lf 118758396592166) (lf 1140957193)) (node (lf 26941055082509) (lf 136349911810076) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103469878763061256) (lf 6375989323) (lf 6375989323)) (node (lf 132507192058031) (lf 1071961174046523400) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279781031942) (lf 11543863340) (lf 8781623067663315697738) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1130514567211335702) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 8191327223218675843084) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (node (lf 21475369008) (lf 9150566945342316298294) (lf 21475369008) (lf 21475369008)) (node (lf 6510338139) (lf 16845684774) (lf 6510338139) (lf 6510338139)) (node (lf 3277077) (lf 7453178242589612261398) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 891817189890899990) (lf 286731)) (node (lf 35736342749213) (lf 1117024658043895920) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570601027) (lf 131954281152576) (lf 5570601027) (lf 5570601027)) (node (lf 1008928926708908190) (lf 1130525564072607792) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 221195) (lf 3490135) (lf 7674728328156437577760) (lf 221195)) (node (lf 125906229436549) (lf 1117024657037197336) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473106039078920) (lf 131956831289446) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407143526599) (lf 7969660047360073564168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 126452897726475) (lf 909834889619652676) (lf 1204243)) (node (lf 3154468903) (lf 98967589650476) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 1130488178260787212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507124760752) (lf 130851011411976) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10330573015638421454868) (lf 963870384875814966) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148170901) (lf 117659824472116) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348809) (lf 1130534358689366042) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636487262) (lf 855771900062990356) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1597579) (lf 3178801) (lf 8781541974282720559126) (lf 1597579)) (node (lf 123705863954589) (lf 1026915279751708696) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530236715013) (lf 8634085138372831739968) (lf 55530236715013) (lf 55530236715013)) (node (lf 123710025179297) (lf 1130522266879852612) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11611021453) (lf 3391845) (lf 7969759141945038684196) (lf 11611021453)) (node (lf 8486322024707295297670) (lf 8264952078723155656732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8634085152666482901082) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 855771899257683976) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 126452897726488) (lf 1071971073275052112) (lf 12013756563)) (node (lf 62126769446959) (lf 8633941012189639344172) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1130525561656688652) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 855768600991186956) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615114) (lf 13422362635) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9076653868811560468630) (lf 8855473082258443518004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 1130525562998865952) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293443) (lf 93468420816916) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 7969714100451206758426) (lf 9463472261)) (node (lf 2886000675) (lf 1026926274868150296) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 131954818023496) (lf 56630151012419) (lf 56630151012419)) (node (lf 7181492323) (lf 16443326538) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695889) (lf 3375473) (lf 8191264186018032074788) (lf 1695889)) (node (lf 129204361732267) (lf 8633941003393546321948) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027366541) (lf 9150666049822886068324) (lf 14027366541) (lf 14027366541)) (node (lf 7584211023) (lf 8781415865796572561416) (lf 7584211023) (lf 7584211023))) (node (node (lf 98966516703378) (lf 963856091493089308) (lf 111063962566726) (lf 98966516703378)) (node (lf 12953460909) (lf 8855401020266358947884) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 15033171979) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559197) (lf 123157516910646) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 1130496976098770982) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7969903248337021779988) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3293511) (lf 111061009776666) (lf 1122439)) (node (lf 55528894341157) (lf 1026938369496236056) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 123159932829786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 195719848542244) (lf 16846274670) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 2214731785) (lf 3506553) (lf 972881984525893674) (lf 2214731785)) (node (lf 97318390292621) (lf 8486484144393913319452) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1130496974085505032) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796782) (lf 7453376393276635529224) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 1080958476085460999) (lf 122060286967896) (lf 118209782210711)) (node (lf 3691405347) (lf 100067638165556) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881991) (lf 16442900502) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 6272568606372032331796) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2080595991) (lf 1008923973335646294) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 8855464076158700388406) (lf 12953575601) (lf 12953575601)) (node (lf 6376087639) (lf 138001461362730) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 7453205264187376533526) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 12751912982) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 864776894657298456) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 8486466149786613104704) (lf 13356277955) (lf 13356277955)) (node (lf 6510338137) (lf 138001998397510) (lf 6510338137) (lf 6510338137))) (node (node (lf 1269899) (lf 3293533) (lf 7969885240535582031904) (lf 1269899)) (node (lf 56628540203047) (lf 7895981168451274506268) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013063) (lf 136355548954736) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726941351) (lf 6493929528659879837704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 98965106622488) (lf 1071964476205285444) (lf 1812127763)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473473078722576) (lf 1103473177566429196) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1080963973643681799) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 126455917625396) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 1130494776672829472) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952545) (lf 8191075026037589147668) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 8191291199919214952470) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 1116987273641295896) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 8855464081656258527296) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709622460577) (lf 1130534361507938372) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11611119757) (lf 3359079) (lf 96768029491236) (lf 11611119757)) (node (lf 1368201) (lf 7379517370382741323804) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 8855464095949909688410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 8191075019440519381000) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 15944596496403) (lf 136348502523928) (lf 1071978769856446558) (lf 15944596496403)) (node (lf 62126769446929) (lf 8486403088396713525292) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906933904) (lf 1130488178797658132) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056371) (lf 855771899526119436) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236565) (lf 1008916276754251848) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039991) (lf 7896071254737473241142) (lf 2039991) (lf 2039991)) (node (lf 136354476007624) (lf 1103473179177041956) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 882809990501924884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 7969759136447480545306) (lf 10000375941)) (node (lf 11476967587) (lf 13422362648) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 1130522267685158992) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 3482023) (lf 118758262374436) (lf 1302663)) (node (lf 8633859947400709554314) (lf 8486403079600620503068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13557596300) (lf 9150666053121420951658) (lf 13557596300) (lf 13557596300)) (node (lf 7449960527) (lf 96766150443016) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 1035913685262712860) (lf 118760544075846) (lf 1237015)) (node (lf 132504104607917) (lf 8634058105779951190060) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 1130496975025029142) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 12751831052) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638229) (lf 15301640203) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044384964764) (lf 131953610063926) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1126020317460381850) (lf 1130511269750145062) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 8191327227616722354196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3162443) (lf 7453223284083444187168) (lf 1122313)) (node (lf 10773348923200854310916) (lf 1053962166686400536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 131956025983066) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370116) (lf 6272523563778688778248) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 5436088337) (lf 3416479) (lf 111062083518506) (lf 5436088337)) (node (lf 97318390243469) (lf 8486511165991677591580) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1103489669972656136) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 108860778528776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963870386419851398) (lf 12080701492) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148170899) (lf 8855256909476329340980) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130493676758532122) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284696) (lf 7453160227091591118868) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805829783) (lf 1035951068658057312) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 9150639002936354357302) (lf 141300197744801) (lf 141300197744801)) (node (lf 6376054815) (lf 1130525563669954602) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 6272631657866327261206) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 7674728322658879438870) (lf 1335429)) (node (lf 53328528744465) (lf 1026906483658555416) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 8265123235300205346880) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 138003206357080) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 111061412429856) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 8633850931400998748188) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 9150593984532266614870) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846502) (lf 7453160220494521352200) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570256915) (lf 196615) (lf 13289111622) (lf 5570256915)) (node (lf 12819226795) (lf 8264961094718503436332) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 1103478675124649996) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666396739890462770) (lf 6051207673089068548108) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6107160603) (lf 12886007872) (lf 6107160603) (lf 6107160603)) (node (lf 1396180759362289702) (lf 8043744285419708792884) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 66526963769369) (lf 138001461280800) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 855774099086278676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 8781623039076013375510) (lf 2483101701)) (node (lf 1008911880453079196) (lf 963870381587218456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571875973) (lf 8855491103254022799424) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976446263456) (lf 1103503967784779846) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 647185) (lf 3359083) (lf 7453367401470543560740) (lf 647185)) (node (lf 1450121) (lf 8486322014807327686684) (lf 1450121) (lf 1450121)) (node (lf 15772246211) (lf 9150621008329054142554) (lf 15772246211) (lf 15772246211)) (node (lf 1126030764498567338) (lf 7453223270889304653832) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 29138736029701) (lf 810733698323546123) (lf 108864805060676) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 125355869110316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151123) (lf 134702926299156) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 7453223273088327909388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946378261) (lf 1080973870792310856) (lf 1946378261) (lf 1946378261)) (node (lf 136352328237236) (lf 8486367065097252634678) (lf 136352328237236) (lf 136352328237236)) (node (lf 6376087579) (lf 1130500274499485732) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 12751896596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 972881983452151834) (lf 13221666949)) (node (lf 12013854883) (lf 15033171992) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 8855491107652069310536) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007363) (lf 1130534362313244752) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 3424627) (lf 7969885243834116915238) (lf 1695903)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1130484879457419272) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 936853185225162760) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 1116978477548142603) (lf 8191291228506517274698) (lf 47832447000599)) (node (lf 16174686353) (lf 9150611975841031946284) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 1103489670912180246) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 7674755338759085572108) (lf 16712130775) (lf 16712130775))) (node (node (lf 846764701413228692) (lf 15704612970) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105565935485086) (lf 8265123229802647207990) (lf 105565935485086) (lf 105565935485086)) (node (lf 191321466421276) (lf 1130517866820010022) (lf 191321466421276) (lf 191321466421276)) (node (lf 3326223) (lf 130851816718356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 855780696961450016) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 1117015860944044056) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 128657893703776) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3441023) (lf 107763951239216) (lf 11879456909)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 1130514566271811592) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713584) (lf 111059801817096) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 48929945346069) (lf 981883684142137396) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 8043645206227906461748) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 138001461231642) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056381) (lf 6272586620770541846548) (lf 2056381) (lf 2056381))) (node (node (lf 12819095707) (lf 1080989262411497479) (lf 12819095707) (lf 12819095707)) (node (lf 12953460897) (lf 8043681241621995257920) (lf 12953460897) (lf 12953460897)) (node (lf 123710025195679) (lf 138001461411888) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277083) (lf 90170020102166) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p38759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c72f83110122496c91a832305660e9c15b83db07c60f941038203018235647038d111a1a34549388cda9ab3366c6df8cf124e23562703c09105c603ac93940c18ef61de406084e909de13b470391d11c814a16006925b250748d46fd528180fa00140b1527f813e0ce493ec7cf24f723d4418400d8566003293cc8e30fd530f63bc8c3f0da630f293bc7eb11c61f6293ac7b1106d00260048456a4e70c343bd8779067248b4417800b00d201b43d08d571ac6207c8e882cb0d5a359a937c08f012235ea680c0f901e23402006c323001a0e9c1f14dc79af607bc6ab4d51812a07549124d3b90f212ca675c8f30fd100363bf8323012a49bc17e8e6f0196079c103820303fe07e46fd8091062200346df8d511aee364c6e380f509de34ec7238181056e33aa69dc095036a06dc05c80571a7500367378323012a49bc6fd8311012207e4101820703ce00346cd8d591c1e13bc93882b719e1391e0348e46a4e301a401f80ef0302489e03e85e3818a489c3e0400d9cde0c8c04a926f001a37ec1258311012207e40ff8203040e079c3bf82fd00e61dec3bc87330e560b842f183a707b60abc1f283390d3a20bc8e887a1103e0b2c3568d6700d2381a2f1c0bb01ea03e42f18dab099636a26a6c8cb0ffd178e18880910ef61de427486ad16ae0b2c41087a50fae031407a8d750b8e36ba006c0311c6e00d400f877f0646025493782fd1cde1df43bd877905460a941ed88d507c60f9405c80df03ce081c10181f9036a131c15b870d001a178c6ac8d511a9a359c6b682e10d5a171c5ab45e38ef201a470386ad0bc62d943658b608bc713a42f182e11b95178e6cd8d7d19e2383c0c080ef0bc500360068d569c0f0c440488e071b8a36a472682e101ea13bc916400d9b3237b46bd8df71be603d4186808f022e13bc2e3800ca4df1de412e82dca4db0fbc935c3a707b549a6185806b018a48b43ec83e50f520f6c40b839b0531499e917926587ca498e1cd83daa48b4914409526183de058a927c1cb249d497e4798812a4bb23d43fd525b8efe1de4180830501320c7c92cc25705b9495e479886890fb068406287fb0f5b23d43eb400d83421fec3ff87a50f5a1f5c43e80c5001a12c292ac1f906320fd41ef45e380d202442f182c50189494e40182268bc7045c03485e2a4a303149138802a49f1dec0d7c097035d397e0fc83f107bd391e08b80c50bc71f543eb87d90f421e943d488030ff61fac11381a10bc6059271bc1ff244135ce09081708a1703d46b9806b044a200c40388090f421ea43d687d510261f1441a80c50536021403e833f0cfe112428580411c8e397c3068e36a49b1fb4925c8cb103149260b1807d248f1fa4922c8f30f81490e402924191ea1f8a91fc8fb11b548d63bc8099246946fe04d91bea47b1ec440d523b846e190a91cc8fd118323dc4605237903603143d887dc83671dec0d95235863e0b62919c3a924630fc41ed4d7383ce1dec0f481eb1b1e35cc04b81b2a45f093c14c41b3825206ca916c33924570314914c82f244f23cc3ea522580ae02e2729c77b0ef213ac2738e4723a2394a46ac0cb019a0f8a3dcc7b911a9488e3a487bf0f1548863bd921f812e06ca8bfc74922fd212639a872b08da11bc27f858487bb148c38543db87ba03741ed47bd8f7a21228f9d1f31095098612f82610e7d48768ff87bf8f7e23e290dc0ad09b1486621584d8a42f1d2c3b552158e921e328f7d1ef1095484e1b492118ede483e1c2920d91ce20ee47b883a8f6f23a43db885b07cd1efe3df88e50edd482e1e98786a4131d5c2258562a40f081c1ef80e10c2148163a087910eed480e3a4876ea4031efc42b51ff8eaa1e328fec7bf10ae0fa28fdc3e9074247e642b884391f6210a8fbc21b07d120f641e83e90f6e216a8fac8f923e723ec41c51f186ce0e1246fc15f07411fde46f871e8f771eec3fb51ef91f623928f6c7410eed47ae11b8644a3d31edc42383a0911723ec445436191d620f21a6c361069a038a8f3c0ad046a07828f2c26506420b5a8f1c15f0ac947863998725231d477e18f82d4a3bb0cdc10e83eaa3b70c7416b45438a864766218801710ca23cc3cf51d7898213428eac7890dfa23e447d88cea3a71d541cf51d1813613e420f84c6a39f0cf440991cd91e620ba8e5c3cd0f0d472623e8ef6a38f01d4236876308d5471603781030115470e46587ec84b7035406d803684b3096412d873e8b071d8c2c1807509f211b28e0c07509f211aa8dfc4fb098d46f63af8608a3770e540a551b9820607dc11d51b78e161c4c18d91b58a06038a8d9c1270aa146c639687390b0946be081806f0942022a122c5b92332467a11fc245019608fa8d6c633235713d429b51a982120d8a8d3c50f10d223cc43f51a586361bd22c4c5890e5e160a8d1c63b0f0d46863188786a33f33fc2e38d06a33b1d14144867ca3371e6c3c3460d89e601d4248841708d9182630680df0c1146660fd863309ea183a8cbc06f020e127c04551958e9e167c3b7519387aa1e1a8c8c7350e4e463e1e78786a31b0c8416c518b84ba0b528c4c76d0cde461e47388af91ee22ba8c2c7350e4e1e1a8c1c1270262077a8c0c51f0a62038a8bfc76d0f1623948bec8fb11f145ee3a685990edd45e63a7876ea2ef0ccc380517586da0f0a8b9c25d063a0aba174c33305d1) (ReplayFast.packedGroup 6 0x1de400491d10422091494a8dcf1bee35ec6f984ef012617cc0358203042237dc0f880bf018a48b43ec83e50f520f6c40b839b053d17ce03880e501f203c40758df519de0b2468e40bf840608446fb85c703e2024c03581b305be17cc06280e501f203c40758df519de347457f8499017d17ce049806b0fae1f643d287a910f2205c14d85ed802a12c2122c203001208440d98e6f1c260c3400682450bda1ab44fa8d790be6378a4fac09100d6093c71782cb102a1ec647a88208be739bc0068e130012080c12285ed0d5a1dec3bc87330e56171c34f8cba8bdb024410182110ef21dec8e881b300e236146ed8e4d03e2093c277926901ca03e407880eb1c9633fc69582c9809e12640454245812208443bc877b23a206cc18682df05c20b8c12286fb06660cd41648d851bb639340f8806b1c5e13bc91b42c98ef61de427486ad0f6217b403582c913e917b627486ad0f6202446c085ed0f52205c7178de68bdb02543bd87790fb203140f885ed03da17cc6bb8d87195e35d46128059020208dc05c47b1812234bc6f18e5900d638bc26788151c621e942068d3a848b08440d9830d048a13a435686df11921ea440b87b11bc6204e0358e2e8f631df4386877b0ef2282c6608e2f0593171c6bc424584221de43bd91d1061a376c726806b1c5e13bc40b87a911920b1c36f421189fe3972004c203036639bc709800d0efa1ccc39586a7252e084400482c90e1a0912164c091250e0c343bd87790df60cd41638cbb05921b3c26587b1018a067c6c647b181224a1c3eb87d90f4a1ea443c88171c5e37647038dda859302449438ddf1c76361c71784ed250a205a122c779058e3342004c211252e024400692870e561ccc3538203036639bc709830d0efa00246bc824f1c5e204c40a87a10f4a20bc41082cb0d5a361426587111b0e03e437d928e80130024108800d0e561ccc3538e6f1c261df4122871116ca02dc3d84245a52e0844006872b0e661a9c73784cb1ca21dec3bc86ad0b8632ea004c211252e0244004800d0e561ccc35382030366384c737877d0ef61de45aa8b611c560b2435686d70e2204042658ddb1b0a067c0ce9269153a03d407880bf048a36a2108d29701220034943872b0e661a9c10181b31cde384c186877f0efa1dec3bc925b2466078472b8d0f05c603ac5aa8b611c562a741648711033a38d46bc8d7516b608449344d0f812234646878d111c5e03d40f492369caf1dec26d84e309de13b46948e3b1c820b8c3078e358a5238ae3bc8b610d9203026c0c0911a32343c69792a11c5d34b60f481b9018a02845b1c7d511e61f3257fc095009e02e2434ca9d156209bc57f47b18ef632f40ce8b02817f01c4045877f009e01440f14009817e496c91a8dfb040606cc05f925b08ea003439587330d4e39bc709830d0ef21ec44348e350a4a00241718b610d922d8a004d2871a3234a466d8e2f09da0022434c77b01ea03c40758d1119b646640438e568f6338ac07c80eb1a5902fe23a800d0e561ccc35382030366384c73780bf252a49bc43487b11a0238aa3d8c4cb061a1dec3bc8d810f6203d40788ce919ca33fc12286ad1975360627484ed1c711ec6943877b0ef21ec46ec8d811c7238bc356881719764a163d4819f25391ec694d8e2f103600243d88cff10de4a1294dc77b0ef235e46ed86ad082232ec22b819f10e21ed606287b50fbd0026409881b0f421ec43e0886f001121a60069295250e1cac39986a7040606cc7378e13061a373c6f88cef09da03c494d84cb1be6104422b886910de1e843d887c110360204003829aa543205c0f8929f8f524a763ec80c4a5371df4388929aa52b080c94a529b9a020c343bd926f1af637c46fa8cef09da1bec65e819f018a1f543ec87a10f521f0443680098012020205fc00d040606cc7378e13017e38d494b529991c621b294bc2031bf64a5618f929387520f8a71ac475061a38ac24f8e34a523204c7174e35a50e391471a8de709da102c71784572513206c450886e9c570244943872b0e661a9c186877d0e2238ac9448e2f1026205c3d087a9105e1f6494786fb1c76361c72c84ed03e20312947c77919a20b1c19e528981220c343bc8ddf1af2378c27186fb03e2334406282c70fba49d419e528780d601b46ec4e2b81220c343bd87791c56138c37d8cd1197a0b1c19e882f0f421f5440980c51c5e067c6bc4e2b8ef6377c71d8e2f09da4a3a05fc0fb012a11d400682031cde384c186877b017602fc07a80f91c564a1c9448ddf1c7638bc947c81b0f6221bc22b84590822154c725928d89f6184a944c77b233236ca943c20300e21dec94384f52332038c18f8d98a50f080c0388df51bbe38ec18f83e301c60e6c27d829f1c96206c20887b110de115a715c0f901ea02ec0278095061a1de472b92871c564a246fa8ddf063e0a6c945c24705b94a2610180710e6a1cac2518581075205da72bc0f51cae4a1e9198dae9caf03d405d830d1c5638bc9198d969c5f093c14d4e2b81f203d405f80bb10361ec44378e2b2466369a715c47508ae116420585571c56127c2518e2e9c5736ac71591af1cad4a1620884569cbb1dec72e52738d0a115a72ec57f0c2506ce04b81b29c0f1044259400d864600346acc1e71a2b0f7c686c3b307c52d9637d8e5c81831de45b186d316c900367379285001a)) (q (ReplayFast.packedGroup 6 0x19c07781eb044a058c93c8806a39f232c41251cd904e22843e940bf812a03fc17b80bea33f23a442d47b58f6a220a735c25d063a0b7272ecb991b5b299409e8ae2845349441144d4f9b5a353c0c68ce29b5b06140c18ce89ad735ac6d681811a09395e1f783da9abb1d243b6484ba3fa212a474c8eb11d1240e3ee80c4836735fc0d98d5c911f223c45489029c9705ec1c24e3b86d20e12715c2dd1bdd207e40f91cd067136367128db31c56363271cc3e71c6f48044254e35a41a0e0a715c1ff1a29373e3a985e90f19372e1b483829b8f07fc1f14dc58c9246220d9c1fd036536ce19383190011361e1b683c49aa303f46a848f991f623e490a4d858fc623d43e14d6d86d20f1442588fb11ca1db26b3d19f19c9358e399872b0ef2355e35186f69aab13dc0714baf86120c2c6e743418a06183a164d23506561df43bc82c900120c9c72f8d631a2a037c0f381ff040e1bdc379926f0df21c4c2838d55056e0aac34c8d8107b60f941a0883311c61f146b38d5719c6353c6b6830900ce2ebc6574d679b0201a46b38d991b5e369c18484eb195d359e0348dfb061232bc7358baf89d6139c67d8baf1c7135563bd87330e561de46aa8dcf1b2e378c3518069061203d48e88caf09ce376a0cfc4eb09ce067a6b1c20325252bfe07d8afe9ab3048c71b4b658196034491242c99ac601bc6ac8d1d064e397c14992350e661cac3bc8d1516ca032c06f80eb01f203d437b8d111b560b243514d639ab234741938e5f246a36045b2c32706160a4c03587330e561de468a80df040e1bdc37986f903fe1a8c93784451ac632bc5b284e71bed340603882031a01358e193830b00d61de4127926909b61bdc379867f0df2473c7174d599a3a0c9c6ac4d1d86560022680c3a902e133be1f88103047532961b48ca4854301ac3ed8819018a1b6c1504cdb859603143d6882099a323cc40f4baf8ef61de48e88cef1ac600ec0c0807c96cb1dec3bc8df323a237c2544ccef140f00ec0504a0591c6205a3d2ca051b891e86403824591c61f12108c06b1a39067e6ed91d11bb1030603480c524ee059a004c21100121e847378e13001a1df4399872b01821c3434f8e51057a09a4035830d0ef61de48e887a5048a2a24715925b0502132c5b28a07197a2ebc36b8caf06d2067c652c38323e60f1261ec8fb10952a2654482c71bf5030600487a11c260034737877d0e661cac386869f1b961dfc7288a8905fa03043638dfb05c238aa060c0c105c237ea544c09b0ef61de418f82dd006a131c06f8d14940b0b7c17092351be52326085863704851ea620c84d88f4b03c40758d010996336a2f6c08d05ce028a004c0091ae200346f3800d0e561ccc3bc877b1cde384c3d085ed07b60e6c00487a900d239448e886a701220c34127922f102a1e9441082cb0efa1de43868c3d066639143428cd08f5339bc3bc8a890f5237cc6ed8099063e0b6416e8e5f07be0b7c1238da903ce081c0ff80f51c9a3614277808f24d11ea603483db073639bc186877b0ef21ccc395809b23a21a9c65280e1063e131c6e78df1006613b43428e371876281414f8dc7102e1ea43ec88c9018a0cdc36f4ca58ef21dec8e8809b0e6a1cac1ef80df040e131c2c5803505ba32946e74a898ef61de46b38d5701360c7c16e83df006a037c26345ed8f4200243bd87790bda2a246b38d57013636ca544c5ed0f420024709800d1cde1dec3bc87330e56361c04d91d10d4e2a246e78db3863e0b7401a84c707662fce06f83e295131de43bd91d1013601a418683b307e236cc070831f098e37c46cc8033081213b434280f503d638dc5f98a8902be116c436926f253d36ce3bc877b23a2026c39a872b07c6037c10384c70b1600d416e8ca59be237dc34285611949361e3bc8df31bb6026418f82d905ba397c16f8031048e36a471b83b301ea07ac6c283e3011e081c93484ef1c9917b604887a10012384c0068e6f0ef61de41f88de71ae236cc0f58e5101ea17b48e884ed1c8933be3bd877923a233ba6c0c0f501e233a23d0ce130f4203d46c083f11b6536063d082111b0e093c73786ad00d6024c709830d0efa1de41ed839b245e20543d2882105960cc419a870d187d1e867378d870d5a360410884e90126384c18685ed03ce07ac0f787a105c636cc699924f1b1930f63bc8c3b0d9630f23d0c24f00d60b2c40f88210f421e94417881524ce0ce22f6c06b061a03143ea87d90f421ea441788171c5e17b49174e07870637d6906876c9b0f4a0c6fd925b012a0b7c6c082111cde13a40498e130ef20c7c16e8e5f0062091c71b8d8724d203d46d94d8783d607bc6ba4d81801235c269dc82124f60cf2695c0512389347601e807c9a1f483c3b64009a52a002410847cf91ea1f3a657d22b067908460068de680130024108877b0ef232bc8e88e5099df38ec2658d28995f39bc122c6851c89084610181b31b1a39bc10886ad0012170c3be877b0ef209125b0d17d11592d6e33785f38e3e48fc45642458d961c346604211840606cc93780091cde384c186800d0ef61de46e78d7b00d61a146f891d1042217cc6f98df709d207c42e380c50faa1f5c3ec87a10f4a1ea44178879102e091414c85ed87360f6c1f286cb067d09163bc877b0d0a37c48e88df309d217b205fc0590171002610181b31cde384c186800d0ef6) (q (ReplayFast.packedGroup 6 0x102400b422b83ce037c06e80d10ef61de48e884c71b4e00d42b082dd02ce36643f6830f249648ba0cfce211cbe36ba03fc00301ba365c72f8dd4800701fc0cf8de7040e060407780671b1e351c11588071012238c46587c50fd6205c3ed883500fa06040f38067000a05942a9818101de037c06e80d700ce021423a80031b7e383c1878e2f0ac219fc2388e04800700ec0038003007203bc0f380df01ba019c3bc830b16ca0cfc062829b036a1be436686f30a1508ae6c78207030203bc0f38067045608940da85090fd21fb447988cb0f8220bc3ed881900fa00e40018007007601045b28e0f0c3e20da5b2c1e701be032c06e80d10ef20c2c19c833f018a0a6c16f86f90d9a02e43798d34906f348470084cf1c1514260f380ef030208940da822b1a8e363c103929500ce34dc047811703722d940b28833106e17a447188a11c1e34bc3e287dd061601f404280c50082142472c8e309a6f35dc6c485e902ca043c0888d3700ba46ea6a3cd8f030203bc94a81e701ba034403387790bc61f043e288f311c61fa44038833045608945b28d7d06160ce416f82e105b235ea5b2c1b5040e079c08b81b7037205942f48e0f1a5e351c185833905be2d926c7cd8f140f0e6c72b45e380ce373203fc19f030203bc94a81e700ce178c6ea929b1afe37fc08b922b23fa1fa40da81b911e6281c69287c100fe02fc01f8dc08bc7067c2f18dd4975f091441945e384164a540c080ef03ce037c06e80d700ce1dfc3be8d7f048e023c08b85e3036a07846ed8225080e201c404926911c6232c6f787a70f8a1fac3ed830f02ca03142a98baf00fe005c23a8447081211ac70b4baf807e0ae46e045e3a52a35fc047824701de079c06580d100ce281c6ec8e1d1bc600e401d803f008234946e08e15017202fc16f84cd1bfe386c18584dd2459067e0c080ef252a079c03383e5033e0e6c1ed8baf1afe023c6ed8a07048e376470e8de3007600fc0208d251b82385405f84cd1bfe386c18584dd0bc602126f1d2951afe045c047820b02ae08240c080ef03ce037c06b80d100ce1dec3be877900fe1f04479879f0fd2005c0b284090aa6131c3048e1b0c8a10342088e151c2e124c2354dd9940e4a546bf8117011e082c0ab8209030203bc0f380df01a2019c3bd87791bb201fc3e088f30f3e1fa400b81650812154c26386091c3618546f14dd9807601046ec8d249bc74a546bf808f01de079c033807f0f821f1447988e30f3e201c00b8227081a4a0470a424781ba03443bc8247049e38aa503c20b02ae4a54104877b08ea378c70e8a071c2a11ec2438e171c3e15bc31586089bc711fc2448dfd1c2e15bc70f4a07a52a35fc08b808f0416055c104818101de079c0338de302ca1fa447987cd2502133c5038d24a50306e42678d249bc7037c06b877b0aa618243158e1f0ab6377c70b4ddba52a0e6c1ed8d7f022e082c0ab8209030203bc0f380df01ae019c3bd81b51bb6089c40388e30f8a1fac6e8816508ea154c3048dfd1c3a18ac70f855b090e378a6fec47501be035c23f84851bc7385c70a8ddf882e11aa6edc77f04164a540f0839b07b635fc08b8157041206040f380670ef61854304855302ca1fa447987c11ba2376c70f856f1c2e11ec23f8e15099e38726edc6271c3a121c6ecc4cf1c2937460c08db981de35e60338084975f0f940cf839b07b637520cfc18101de4a540f380671bb2363c6bc808f24561fa43f688f311961f043ed819f018a2ebc6dc8dcd807e01f25d7c0ef01960344033807d007200ec68c80bf017237441788bae9b2700ec6fe419f833e378a6c7c18101de4a540f3929b1b9a35f46c78d771b26377c6bd4d8f830203bc94a81e701be037403387790492492494083131142363c40d929e9b9b079c94d8ddb030203bc033922b0fd223cc3e08dcd1a4200ec03e529b830203bc18592489b9b019c0c081e724561fb446588190fd223cc3e080ef01be03743bc929b249201f41898007007e373494fc29d0cfe1bda6fec1b9013d37366fe8d931b994a6e0c081e701de377e18792489bb337643bf820b252a07846edc0670302079c6ed922b0fd223cc3e087ed119620640c080ef03ce037c06e80670ef2492403e830b061e0c4c003803f1b7e0a74934867f0dee37f26edc18101de4a540f380dd24920c2c1878d7d24d235ea6ecc77f04164a540f081b5030203bc0f380670ef61de46bc808f022e48ac3f487eb11e6238c3e087fd03424a6c6ed91d1099613346ec8ddf1bae11fc020807ea537171c6f1cde3040e375294bc3091bfd067e3bd8779033d394e27784eb1ca61bdc34c8e44a52b065c6c6529388f6115a947c61f0a294a2e06e80d10ef248bc14c9287a5163662924c0672502228440d82990022001c924528180ce1f243f79280a4b349e43fe47ad802e03143d687a29bdb22844134dbf8ef236fc6f6809924b14a161d48e56a5070c6c37b4d9384ae364a433c8e310cd49ee0908d0090e321544385269812a1de417782d896c72d8c06252678fae031292dc31b0e15361601e806701de06dc03f8d850285494604c8e6aa49f467c1f54d938ef2026417682da9ad71e841124d4f9a9e35aa688c0ef01ce366c6c980bf1a2148fe12287d0a457045c0b1522586320f7a907c31505b939ae3bc8e6a9cb3133c72c520191fa213647b884ca3fb) (ReplayFast.packedGroup 6 0x5e2045c06f011502e604a80b882eb01c40ba417380e205ca33bc7430ced19f63a1867c8cf71d0c33d46bf8ef21afa361c7790d851aee3bc86ba835b025c0d641ab812e06aa0d8c097036111be03a846e88e301d4238446b80ea11aa697c0991a5d366e3ae92049b33107c8e04d9780aa46ba6c9c07322e5341e0018d069a0b000c6824cff800633fa67dc00319f533c60018cf099db000c6764ce9800633a2671c00319c5337e0018cde99cb000c672481f903e0b2a108c0f50226061c0db803d04221f8e3e188f50fc605126c7c12102a135ae6b5807c9b1b3a2c0de8e7a9b1307dc6b9c0711ae535fe33180369afb1e743c3482d91ae20b26bdc0f1042135de3cb87129aeb100c3c34d5781fa025405c823b1aae0f3417e4d5781fa025405c823d04760bec8cd483187a20bf23bbc243077e1e4c2d2875f0eed209e41381b9036e3c5a413cf39037a3e4a410c2bd1e7d00261658821104e23d445088310fa60ce404f83e50011353e17182e11e7d11ce2ec8226810b01ac04284730f8219fc4799290810b01f4042804108ea377c8874d478c6e08fa69bc07508e534d630786110a8e175a3ffd1cf0ffd2d262f48b488ff323cc3fc4d3389ee135267ac00319e9058e088817b02c5236604b820111b134be3bc920e9a5b0afc6854d2983ee038a692c4170885348623185869a17000c6854d1981324632688c055232d2d9619086f696c713fc353429b80d60a6a3edc06f16c503163ed80c496c716940454a8981d234b246ec10d09e6038a46cc10d10f313d4071486d96c6028a41bc34901c51f9e1a580e28fab232c3f341b3818a06cc3ea4835a4ae1f0240dc3271cbd1f7e46c886310c20faa004c1b50475000e0018e2500121f7c71248198d12059c45c4817812a026c26a47fb886a129a001c0030f8a38923f7c30f245d1fb643587eb91ea21e23f4c099062a038a3efc327000634523e2c3190f891f76062927702c91f663bd8779098f026c263431780e60c5c07147d78a521c4a3e2c3ef07bd1df61cd83e28a1700ec0514509848a208a115c4dd00ce104423f8456833f14b4071401389ee1ccc3958779013239ac1908d568007067c00980f101de000c6cd926d0456004a25bc7df01890b2606287d511e61f04040424780ce06040b2401380060ad400941b391e621fc28840138026384a0cfc1f91c49004e009800301be1de406e86f3001b003471240138efa004c38640798faa0312009c013033e0b8c3be80030e26037c06e87790dee1a6437c929524a249bc0f380671c8a01e469984e509963942009c77d00061c4c06f80dd0ef21bdc34c80130df24a54928926f03ce019c3bf81b30602132c1648df71be237cc10384e5048e32ba164c77d00061c4c3bf925103660c0426580130df20c2416482071c490b2600180df01ba1de437b8699252a494493781e700ce390472684e5195d06ce1648e248027000c06f80dd0ef2394c37c92950006494493781e700ce004c12382b30365091e94b8dee836732bc6f782e11b81004e001929524a249bc0f3806724d60f940cf8309002603120cfc00324a237ea03cd2511bf60c2406287d511e620bc19f8e2507ca49aa001c0031bcd004e914833e800712dc06f80dd0ef2004c37b867f033e07dc10180790006079c03381b31b3e091c710808f01de01fc3bd877909ce13ac70d91d11c2d12de06f877901ba004c379819f04060344284830b061e37bc25b8dfe8a13067c1018dd4896f0d4c16c4013833e080c0098e2706263752009ce6f033e080c03c8e21096e067c10185090026142c6ea87c50406091a3e2c4ef03ce019c04780c50faa23cc417820300fe037406887791bde37fc16c82df0d960cf2285c19f04064a546bf4013833e080c94a80131afd14266c6819f03ee080c6cf84ef096e079c033808f018a004c3ea88f30f9a067c101808f01ba03443bc8def05b249a416f8d931a49004e27784b703ce019c04780c50fb2238c40b886d0fae23d443c87fb0faa23cc3e6819f03ee080c06f80d10ef61de400991d1098e102428484190a0e132c28587dd0f8a34a40dc8a888fbb023c6eb8d19008206e405047c580ce1a14717450b80ce365c6d38da30d0a4a4a284c0d101be1dec3bc819f040607dc27781e700ce023c06287d711ea1fec43c8013098e10248e887d911c621b42848d971b56369c23f92728a13067c0fb87790ef6080c27781e700ce023c06287d711ea1fec43c801323a21f54479887f1c3a385c30f847f0a1d004e04784ef03ce367c70d85c70d5a004a25bc19f03ee080c115c0ef1b3d067e0018d7080ff48dc14d4013896e004c0dd81a080f3000c1028d708007389406e80030a12067c115807f252a037c3bc8e5f1aea01e4285830b061e0c4c6cd8d991b6a48d41ab86f28a17037c06e80d100ce1de41f78d9b01e2142c6da86f70de619fc37c833f1066238c40b829b1c5e4a1a285c6c5001108ae001929501ba14241158d7f1cbe35d2284c1fb040e367a115c0dd0006067c1f280791c49059e47b88dd0e3d01e603f800301be03743bc8e5f07b60e6c03c830b061e0c4c6cd8d991b6a48d41a986f280f3019c08b822b1b52171c273808f02ae079c06f80d700ee4a2c40d88a10fba1ebc3f78801018a48ac0b381a11b0203cc03c8d4f0aa615840da8dab1b4e344424b824908d6)))) (q (q (ReplayFast.packedGroup 6 0x6147b086370c5e3d7c7078f629bf7093c0fc800907e249ec79292631bfd350e89381f9066a0704871824f00123c5c6a1839b0fde48f43e48d7b02fa0ea47924d43a462449a004c0f106120244171803b00110cd619a909e8ff30e543fc43358382438c8938d430669363612c82909acb49143f74d4381fa07e41f88243047607540ec84531a86000c0be818b1aca1f948194d79848a02026a1cf771a86000c0c28fcf0fcb18e43c347e38a02105c23643f781e20c241708508866b03f40fc824f06120fc411d81b503aa0cd41fb87c124be3812366c7450e820efa1fbc0fd047607640ea824301e2000c6bd8d791a861f943c38fcd0c7212247e74335866a0b847d081131af600f43f1433581e2093c184850905963e8441182451af507068718309224e0cd41fb8f391d660b8c07581c087ef0fdc0758f6487ef093c035830901220fdc73d82e3117a0b2c69d867f10461ec46f686f9140a1f4c14c8d8d0736362474f81ef24ce136c3668f011aef0c9c37a43f7857a38ac6774335a13e0cd41fb8efe8eef0c9c07184db0a06240c0f88efc88a70ea41ed43f7a24e438c15e80fd009e022c0fc824f06120fc46778dfb048607541658fd310464344024880f140a09d414c8e4f06fe0e6c1df87770b5605dc8b2817f20690cd6871912708a603ac19a8f391cf60af4127830905fe353c1658823140a0a641cd83f11c4d0cd6229909f224e0cd41fb47e59c26468c12143f781f23be467e8cff07e207e4072823b048607648d1433581f2449c3f282e106620cd415e82df15fe07643d28dc321961e1c1fb8c0f181a1c0c35f47e5a24e0af402781f901ca022c1f88cef0fca090c0ec833705fa28d440fc5231aed1f961f88cef1452076417e4453a1c60c2489387e508a63ce475982e30383070470b4453849e01ac1848091103e39ec17188bd059619fc4118ded24f228143e98299073636346c48e9f03de045c0b289030aa6114c26d8eef1a6e102420b87af008e3ba26c6ce7b1b1a382c7454e2b836a38766a7830921a2379c7b2481f9c3a0af41278309103e0f946a782cb1046281414c839b1c4f07e45198dbf0d7d207e0488ddf103e0b8c79f4e1d857a0bfa705c043013d1f9687191270fca38747598e17049e0c241708ddf05960f9470588229c430bf41e887f89c3b093c04881f901fa35440ea82df103e0f9411d47e58fca427a70dc5250e2534ee1848d3b0595385e15e90769c2b02441f2881f05be2bfc1e781de8fcb1f9477f4e1380b203f417d81d90171383e270929d1c172814702d26305311f966fd87e49c031c4c5454dff8fde49346d74dfd864e038a6fdc2e11bef0af486847e5a24e438c1278309059637dc15e8fd30226434441187e5009205126fbc1b519dd37ce122807c9be31ef438f47f980ae0552239c07d0f821f1c3fc880908e606826f7c3f307b51426125803f0596142403e4de7808a092c6f1c09f239a0b2a6efc09105c2092c40f4ddba48e01f26ecc50901010706022824b059637b43e981c09baf21841f44dd5883a106c39f4dcd83e201e26e0c07d248e36ba6dfc32707c136d61cf8d85908620e26b6c80f1045359e18588dd81d6011417388dc8383070404f4d57872a27d602e815091f71f0c3e780a091ef03ac185804504920b9c14c881524be1f3c417809f067206d41f291b891eb208c50287ee91e706046d748eb80ae07546ab48e3a512115a470c1f11c8d207e184881e91bb023493f486d811a21b203fc06b00fd236e3a78d6c85430c4c15045438a82150a46bc1eb24e1160e2c18584919b138494748cb82263612424c0751091058e0f58162918b01d446e424783d6091a45fc1eb2535142e046850a917b0c3c4fa48bb8006359a3d2c7a51c4922c624491c88103019c040407d80ce01f2041c06701050a6603582988147023405140a7811a029a165c0910595068604781a088af01b422b409f811a027a259c09309651156036845488b701b422d445980da116214ec06b05390a7e035829e82cb01a40b244b1812612c225ac0930969028604680a0814b023405247f791d61fda454c8eb11752236475888c90e723ac439484791d6211a3fac8eb0fe921de47588b0905323dc414454591c615123d3c8e30f4d203e471880e8fcb238c3f2407991e601e23cfc8f30f3d218e479887690c3218c430485390c6214a420c8631081229e45488a6916f235c46248b391ae22f2451c8d71165225647d8894914323ec45f488991f622da42ac8551111221e42a8886913f2154451488390aa220a44cc8a11199204645088108f67232c3d948979196227a404c8cb1011221647a88848f4723d43d1480d91ea203238fc8e10e3d225646d871e8bbf225c2ef48899132177a442c8950bbd15164428544910f22242a247b3910e151200bc7b3002d1ebe3d780168f571eac00b47a78f4e005a3d1c7a3002d1e7e3cf80169ad703bc0338d6a8fdf01ac3f74daf822e01a49304cef83f233ba68acdb31a2936ae04c91e49b5302648ed4da78132477a6d1c10b235919e63a1867887331d141cc46bd8ef21af2157c073055d0b7604c82dc85ab026416a42d781320b5a16cc09905b1367e04c918a85b7026416d45d38ef6174a360c7790d8117563bd85d48baf1dec2eb45d18ef61742236c07508d905c6038817082ef01c40bb417980e2) (q (ReplayFast.packedGroup 6 0x59440984db0812154c226867f1a6e446217bc2df05ee142485c4211a1c600246f18de70422032c3e24211857e08443bbd2851d3d08461f78319061e093c0488def1d6637fc10882cb05be0d8c3bb83d9040e3bf447084ef09c23c043838ef89bff37bc0dd8eb29bfb33ac9294df78cae19da6a1c30f049e0244035929d140a350a6f7c1f907ea0c641ec839b1bfd379e15f8eaa9bc7377c76e4d2980e234a26efc2bf0011370e0f790109b7f07a484147b180761ec26d7c7090f0d35b6073803b00f9090631982408ff3081c3fc4d4f84960b2c6b6827692631bd437988fb8cba1b02475c40b08a9209e37180e2900b089c05087cf100920966ea84429043140c6bb47f9864e46d23e9c6570d811e8632e86a28efb1e84113414389fe11aa004c009220902961728de68013050c89390e3001241bc052877d1e8e1f4c0c381811f5649ec80347d3807606e407a87b191f601f23d2c36907851df6185824f1eca00ec3be40a5a1ee1e9412780f506161ec40528e7a8f63093c07a830b0f62029617181b9059637b43e980a48f63208407a82691bbe085c70e47a581ea082c3fc87a5104a1ec493d8f2503720af470e48259cf63a7c021927b1d151fe6127830b0ff220923d8c30b104e1ec44108043057a3e82412c0f51cf60b8c0dc821105951fe607a830b057a353c7b281b91bce43423d8c2e11bce012478b47a5849e0c2c7b2877d81ea06e41718de28013438c1858143224e002482a8f31209a093c17180eb059637b43e9877d0a163aaa3bec2bd19de41440da8de68013002487b414382864412305c4f308d517961c183f7907621641f34143828643da1f9c0cd01960f7a112c2fb0f0d0846411893124f20e6c6d74143a0de050c07e83f321c6449c112821124f60fdc229c18120690fde10883f7015a49ec06580cd0ff23ff43be88be87e700248264143a0de050c87183f319fe449c112821124f6393c81a8181117e0fdc1cd90d10ff2076c6f78786842308447e94143a1c60fcc67f91270012360c755904d03f20fc411d88eb036a3e14229803d1fce05f408883f71af61f0c9208ca502850fce88283f321ed150603c925287e741bc03b8224845300c414842258012438c8938229044a033406580cf01f6040477c805701ea07a4127806b061202441f98903247a1df414c43f3a4f63a7c08b81e9049e0c2427084df1dfa3bbc1f1839b0eee1fbc0c188151df649743d8856f0596184c17085b90bae3afc0d0812702a70e540da8152844b449c871800904523bfc93d805703d2022c15e8df703b608941f984a322ca060c81a43f381ea093c035830901220fcc2a085e487e70c2440a87b107e5150607a824f06120a641cd916109be15047fe90c10306126c86645419c1e377a112c1b5057a022c07a81e9049e01ac18480910a82126411285e5920637b41f9c2cb05c24342112c309049e07a411282cb05c21e946e18ffd218237fc27584ed0f0e0e6c86790d307e6081c6df4225836a03d412783091046209450288090532499411245418c1611d404a81e9049e01ac2a085e48c17045c81a45e581ea0c24048890300f237b4401887f0596089417083330a22432a2a0c06f049e0c2426d85e505960b8486584e109c6433c2a090d28bcb01bc07a81e9049e208c41292791a9a20240d082270b721794305849b22c2137c28690c105c234ea6fbce2115fd37c60b29259034124c60f488251012384a305c60b040e457c31391628c17185426d80e3064e182c271862722cd182e818915f02ca154c3054541840e37f2114c0f503d201ac18480910a82033406580fb02023a2c77c81b7126205ec0c48e9f1df60ea40bb83d90aee15cc1f28eef1dfa13ac30f82289263032c06683e30eef0e6c1d48dff1d3d1506105824f061224c42a082cb05be0b843bb8e8b1d7e05ec02c8e9f01720ea40ef83cf07b51dde07a820b009e38540458aff057a3e840ef817b03120f4c7fe90cd0752080c0bb85a9077d150604a80f503d2093c03583090122208c3d88ded140a499c14c839b1be21504745817b03123a7c77d8071040605dc2b987771dfa13bc7804541809e022c15e84a30a8243340c48fa09be3093c1848823140a0a641cd806b01ea02440f487b124ce37dc7458ef902f606242708e9f1df637c477e4df7857a15048684df1840615cc0bb45418612208c5028813049e0a643ac88251a9a203c07a81e900d602441708ddf042e3f4c089817b009206841e082770f4e0e8432485411be124c604a820b049e01ac18480911c160b2c16f82e11bee380475f80590172077c3c183cf07a6385c4988a5306662a2c38685290a3a0c9c53e80e30c36081c77e4e01809e022c6888aff057a126485f81b51f424304025811308161f560a287d50f5537de16f820b1bee3afc02c80b903be1e0c1e783d31c2e294c1998e009c2f1b0432b86650521382e12783091046281414c839b01ea07a441288091c163a2c0db8e13844a383e1f283da9c17093c1848823140a0a641cd80f5041638541ed4e05882e34da19ac1d5047507061cd80c08013438c1278309038203c419a80091c0a3ce2004d1270012033472f4e0585c60b2c6f687d30a1537ee127925f1a870a641cd83d880130cd40e090e3224e350c0fc80f1049e0c240048dfb03f2093c035809107e249ec1218f2503de) (ReplayFast.packedGroup 6 0x169c8185011808a40426f9cdf30fa10906073803b048206d4050504d81320c7c0715035825e487a3eec0690fb940ce0308036a0631e4c8f65025819e0334379501d8612092c17082caa0230b9c051927d0679401e37d833e9ffb07f409481789fdf15bc7f3c4ff08e13d8627c8f609fa30d8442d4fcd858e1b248794fb9816e07927d5c31907c53e868be87889f2719243374f858d163dde44488ac96b719245ad47958f2a1e1a7b2c5470ba5055609181aa829f055400e814e9ec71b243c54f478e823d1a7b0c41f08d93d7e336887711853d4e05b83049e8f1e443c34f3fa3da1cb433c4f3990820e0a798c20b0c813c9626082149e2f239c6ae4f018e3619b2759c7490cae13042e88eb30d753bf636287889df71d9c2c54ef98f320d743864eef8f3618f2774c1090c7a07ec8db4edd8f2e1e1a75fc7970a5e1912759c6c50bc21e22755c36707413a7e1e587869d1713042eb4e7b8bc2174a735c6c90d65396605784d49caf195c35d4e5389821742728c65b006d39363c1870a9c930c7c1ef4e478e861e1a722c7990f0d390614083989c63196c32c80369c5f389c3214e2ba33e0fa2713c235045e038a710c6570cf138561b483c89c27024c0488dfa9c1723a44614e0191d21dba6fdc64b0d69371e18f8dc6801f4a74007829a9bbf025407e80e29b87105c249846a8f531ea42634241821609026dfc457106a020243cc1fb021621e26c1cceb0f99350e32e86ba9a77181467ec5470ba123d60fe812903551dde32e86f288a704bc0d542158a8e17ec2e840e5835606bc09885d0814b0b841258d3a8013002487b40838f820202004c0830012438c05280e5042a03bc07980e7213e114c1ff80030eee23d467e8f2524f63d4a67ec1851ec218dc12181f91ea523d6187824f1aa2075416f82f9059623d470547778eee07dc1218637246637ea3bbce150c6e090c0fc8e1288a73d7c724800307fe114c818817d030a3f348ae8d5103aa0be43f2823e88a748cc89042159a860294041800908a61ddc07282bf1d6603a410e8215043e39ec67e8e9f24f63b7267ec057057e33f467f81831df63b7418c83ef1c022b2c05c86351b051dde15f877688a7350c052800908a60afc07b8ef89a8700241ff8ddf1b863b72229c2bf1d650cd62bb849702ea0cd430540a5814a36fc04180091a86449c93d84529c3b02dc0f04e19807e02023d0c6f50f421bca6bfc6651afd114e229909e9c2f00cc09281271a6e383e34786950e7d350e6a192851f72061c8414d439a863fbc0c38f769a8705f40c08f92814b41bc00483ff1b86002404190e31b7e350c1ff8e17061e383c0fb9011030a448c31b80a5047d385e004808321c636fc6a1925507fe0c3c127806b0122383c0f381fb2242449427089031bda0b2c16f8d511ea60ae417290b89c1f0424187823b014b06d40ea80a49a87350c08483ff1c1e07e41218637250a385670a817d031640ca70acf77030a3f3a707c3ff1c1e07dc709cfb902fa4042707c109048618dc6fdcfb90316448a6a1c10907fe37ec0fc8243063248cc81a81f903de05f40c28fcd1f9e18bc6a184e11fa137ee1878dfb1f723d4c0de80a5857202926fdc3ff0212000c7dc8e1902fa062c808912303ee0bdc1218def83b21f926c1c2f90f0d1dde7598e8b02f61ddc76e47ef8a4a0d8a3d7c1f9047502967a980a521710cd61d283ad017b108c210873e810b20443d74083a1ee021405e90e3001236fc00180ef01e6039c19a8d83209a41ac79880831f0a35440ea82f923460ff411f4083812a00f482e831907ea07e44628dfb20ce1f04041847b099e418a19ac0851b7e039c7b280851b7e03bc07280091bde1fbc19a909e9c03076c700433587ea0cd23f7cdef010a36fc07980ef0006438c05e8009213e093c6a881d505be0be41658823140a1fbc1cd91211c170ffc11f86cd234537be0428dbf21c6002489380ef213e03cc05e83f5063207e46fd87c12466382c01e80831c1e0c640fc8095118a37bc812847b099e4072707d2331bde40c2705cdef1eed0ff620283fd0f0d38063c38709016e0d8a6ffc4f308d9379e27a84a30a6d378e24b8470866b07e419a4dc383f248926dfc009057e3bfa47ac39b11e93626090814c810b021487b47058492178c92282988423126c0454085a1c6002410887050109281e3e087c589c201e2382c7050f82497c50387ee8e0b178c15c90d08a1318cc1214085810a41ba239c3f90f0d02168718009010a03fc0848f53210606e418780a50a11113e3e588830a290bde0fb82f6889b08140b842f787fe08ea042c21121c6002404282f71ea600ec03e87c30f9e066405042f79b7e0c3c17b8d511f72044c01e807d0f8649040cc8144810b00248718211089a02147a9803b00fa1f043e1925f0f9e1fbc1cd87c51f72362484181b90141021600490e30422021422644098e0a1e1a042c30f05ee02148418157065610247dc8057017206d42278509061e178c3e0925f0fde204c3ac83c1074247e41f3444f9ad60ae401f90b88813044c01e81b708e5021604a8071061e093c048806b03ee35447dc8113007a01f43e0925f00f21e7c40984db0812113c071911906360214894857f09de44923e2c1bd014111368088dc3022e1134284c2b921711136187824f012201ac01f85e30f8233ac92f80790f3e))) (q (ReplayFast.packedGroup 6 0x1a147794ea5975e0cf2748cea51d6e3a44771c0db01ae01d4038861124b2183a4dbcee3136e27bc2ce89b2936f164c2cb89b69dc724a448e858f124d3ade06d80d70ebe1842752c3bd1d223a9406c80d7076e0f848984ea59d223adc77183bd1d4a01c406b80c904863fcc0c689209dc73adc7488ea5030a2482752c07500e201bc7838ea50ab63bd275bc0711d2201d42c4806f13de428c7838ee31346249c06b80c900de08841218eb69dc701c40378ea5124e060c77183f11d6d428e1de90a28eef1a8c3bb86a4a14701c474880750b1227bc4d190a3124e035c06480710442090c7f950a380e23a4403a8589134627bc06b80c90486249c1108185214547563a886cb23a949662a385869d23248474892591f2e01c49319265030e05f47fa526592423a4492c8f9724c2498c9258f98a4c749840378e931f2e01bc75c807100de05ec7535261804a00641c98150a4b3036c06b860f0ef61d043ba87869f2f035c0648243079e08f2748c92100de341c3a0802500321dd49308f971d22053490581509f2f009400c926324b23e5a931c07120813e5e0be81811f2d3a46038806f1d4a3a4475b526181ae03241de82429d2305ec7484ee380de3b8a92cc3bb02a149568ff925387ce494643089049f730f547dc524d84d20cac160524b80e24902923c9b7123a08844ce52418302061c7bd5045a08a248291bc6550d4548ce185807ea3f707bc8fd4d798e721cf41334881849221ee189829a81f7143c6bc8880809f013c07d808a90cf1374218c4b10862219c43d522f8a0211b2916c65d0d8548ae374865d0d3948a606780cd0ded483e20584cd1dd5172e2e5921ea3fb03f40e580b8a3d30324063841900be00da8f2c4b91a7537c60f78117036e05ec6f851df8442476e7158770a39f07440aa51cd87aa07840f28123243d47260cb84af0ba946d605684d4a35b08e42958642a32b12bc3575049972a2b7c09e8a60a08f1e5c2948644a08b252409e89769fc701c40b9802b01c53f8647388af0cd93ea63b3873e9f1b1e6c8e54f818c9619b27bfc5470ba23d842c54f7d8982135a7b7c6550ced3c0678083849ebf12ec26a4f398d923cde3258f5f0d5d3cae363864f0d5d3ca61ea80b7060110de21b843f006d23ee04d809911f53c7619586fe90ef21dc4694f158c9619bc789cf3911690a3604a8099051a0c0a788c28105fd3a0e04d80990e5a1b02690c09b012e17524fcc30f00f127ae20887ac932b45f43c54953813602643e98095005e006c4a9498186ba1c4a4bdc6c50f15259e144867892b3239c4aac83b1c75002600491ad12cd254e26b84d50a46110a4a8c66f129f228c41f494586ce04f41c2492d812a025c0f14919879e025404b897a92271d8c69047db81aa034404d8097231618442ea4009877a27ac8da800907720f3c89483ff07e208dc3ed80950132244c7a582e721d9244e1dc83cf22520ffc1f882370fb6026485882df003600b41488743079e35d489447db85be026c04a801b013200b41638f4d1e7a0a443e98995130224cc4fc8dcb241a4652004c3b900120ffc1f887db0056006c0a58095124a3c541718fb08fb70fc4015801b029602644928fa88b870d846e540098056006c1dc814b077a27ac8b3809b0132025c48c89451282244c3a7836d125a1f6c16389590fa625541378dcb1072210442188f107420e7c8ca815f0526254c4a78009042a170c4a847db92262504015801b0296031c04c89251f1a3dbc71d81810306057c4208e831f5a253c47887db232a254a496c09b0132025c49687d312b20b1c7f18f7f02f6411a496c94105be006c0168097052225541378f7d208a05ec7f049198056006c1dc814b05be459c04d8095013200b404b8f13058e3cdc7888f811e3a3ca40bd893312321f4c148892d04de3caa79bc3b90056006c0a580d301a202541f18f369f030b8c17281c320920ae48224f11812a025c78882e305ca3e0415c8f7ca3833d5c17290bc9e9b0b941708f4ca167239c41d8dca9e7b3cf417190b29e6b026c04a852909a93cb6325866e9e2702647968f13037206f47c64f139e5a025404c8f13036e3cd28dac0d301a20f8c712497b846e0782492c94b124a04f44bd48df8eb6237a8cbc3d1232d46b61e68095013246b28d7c8b710a13cb604a8099012e3cb482381c31efd46b61a78300a32f0a041814f2f9e6e3cba890c74f232d3e3e7de81bd1ea93cde8908f8f037a3cda8cdc84d1089412e8f488fe9e5f3cbc825519787421dbc3de88f09d3f1d1474f518d8a6e13528c5c09b012e45ce2a385d6a2cf00ac0688170a2c71d14905515f8a4619128aec74f06da47ea894c095012e0782892c7f711fd3cbe7c181c31e5d44860db81b91e293cee0de8f3aa233098c132873ea21f01ac124879ea20b13a4208868508b511663428458a1ef024c2738078a1e7092413a50e38ea21e2a869c10921a307e407150cf821243360fd80e2a197140423843f584ae0b521ecc1f906320fd41ec43c18782059a029c053011543063cb870c91f323e447250bfa2e2439c3429156a173461c3b6509f8a9215f4211873e874701c41d150838c9619c283bc061104941be39c86a2a0d7382c35850678dfe418e3dc88eca0bb38ac8bc50318ebe40c21d1c0750b110e761ce87170745415637d86ad0149414634c82aea063) (q (ReplayFast.packedGroup 6 0x1bc75c8ec31d4d3bc603a806f1dee01d467b84cf00ea01c484d90c9205a3d74051c0ef030200fc2f1923f014533de89f848722ad1f1e23a80750f8e425467b8e3f1c7a121c7144e3f88f612048a347c79a5a1e1a1f6c48107d912c603a806f096222c43e392631de11f1e2408f048963269c93183ed88fe45a2111c2230962489c80d90911c7e11fc24083ed22d211d423d84811c5a482c001878719f21f1a440c02500320f4486347c781b2035c064807300e20fe415c90d7214a439c81e803f01de06040f5807d0f821f1c92f8809044e473c1b1870722e21a1444051cf85f2473c7b481b920e544f6127807e87db12c4913901b212238fc240913d19f2036406b807300e24294873903d221222fc1cd83ed2265253e4a78672a27b11d423d84811c5a482c89e4e2da12a38b289ec0030f0d38fe80d909100ea38fc4864813861e204a71fd091244e12c480d8e3f0c66482c00180752136390c89e878724d6447a89ec07100ea40b40f5818101de390c03990e100060364064802500320e6c45f910324e21e1c1c983f9227949c603a8071205a01cc870870722b60c4c9245269941e0ccc4d44e3fa416000c03a8e3f0c8233e43c3520b80ea482c931863122b1498e03a890ca41711fc240916f0c6245a2848d01b00ea01bc8488ef700de4546784806f08fa3c128a1c8f91ab933e601280190726075c0a5486d99f23bda224c30b04920b9c22441db819200640ed444990da028c22487d1140a0a6a861c07500de3bdc681c06f19f311e47764cf780ea01bc6818cf908f233da848d2270962406c848863121861a1a89ec363218f0f540a550c381b6035c03a80710e6a1cac3bd85870c2542860378d2d19e142663a78df523e1425601480190e86110a848c06f1e19406e80d806f1e1a12c4913862d00de342c343508d804a00643a28150a06f49843c3501f80de3c1280dd2270962088c80d847b090a01d4038901f0c5618dc81590990302248280fc07500e2009400c9151204e18bc0a8814d212a0e540da80ef030207ac81090c2a03712c49138223203618b481b501b800601d480d86870c7218d480f501ba03601d40388025003203bc846902b03d605440a68395036a4084863508d88fe45ac31a903780061a1a810c77d0bc5406e001847500ea01c401480250032406c2218151029a1d0c90586390c6a18b480f8181205611fc81b501fa14211fc84c501b80ea01c480f847f227a406c317908ca03f40848a1901f0c5e060484750218c5618dc81081812121492e9439092823303d408c5227844627326a0c8e7107647c2486d1530912455a258c6a500de337c111847501b6032403980711b7e11fc23d84811a823f647ea8fc71f4a3dec7ee862b121a14dc26484cf1fa63c6c27284b10076039c4fb86851e17489c7ef425383721ec2128c25304a22252781c76b112a2392761c1830ab6249a111c615249636fc76186151d22492c23a807500de088c2db8ef29d87185493842239d2249f4925822308ea3a442db806f004a355c76149a780de3c22111d24b2146088c23a89a694133e5c3c349a7a4d2036c064806f1e0a3ae46848683a50e14da111c269249611d406d80c900e601bc341853704461c1c16047098caa19e2111c4750d06036c06485371e061c2423a92691d2216dc03782231a121e1a111c07300ea1a84038806f07f20e4c1a98a090b3642fc7858ea31d8e243c4d384ed062607ac124822300fd2826134807500e22824754844b0cf227cc919c7390e5a161a781c07304d201bc1604687804a00640a8916302991a0e8518e9100de4a2c93e8f0282330c2c0329267120648cc3d1923d0d0e1a0c08c811b0532225493188e50ed624da944c09311ad492e8518e9124964a2c947927d25114a3e23d8481228e45a48b784c909624592945c47525154a2606d80d700ea455430887631dc5492e851924b25114a2e74885b6a51311d4748927d00ea454c06d80c90a6e390c038902d24d23a44943909b030224bc49b88f9242d4a1e93d8f971c89492e2408e9108ea16dc06d80c9214645a429b8e6300e6439c8b7926901ae276c342917122661c0c3c386111dc61d9c93552278e0e1c0c7da87870616489c7cb8f98a44f019492581eb244d4a1641d83888963104427280db01ae19fc308860f0aa616e4258845a8d4b01d47e546a18d4a1cb4350527b81ae03241214d41805200643a184431a8149c6748927c83b7076c05c513b8b9a13340ee50a3a4f61214244927108ea3a44490913b0b6e428a846c181211944ee9348e9101ae03247cb82430806391c03a8029003216dc221913aa5031d243c4527f89821aea93ec59b13cd49ee03a927100de035c06486251d62090c1f88edaa4ef02dc26c5273849248ca938c47f08fa11d4748806f0b6e3c223f6cd75048512c63f684b0a4db035c012921ea4d7036406b83ed87da0f82934c0db01ae01bc3bd860f1a0d3aa64b8898304de280a739c83b070539c6324866c92b325643b841bd9ce239cc0de8ea89ce3070c0db8e70a4cb20f471d4dbf80de3a4a00ac015000e36fa7e1c07100de3a9a744c06f1d713a1e03a8e8708fe12147e14e8780ea01bc74484771d0d498e0ae81590f59496623f8f0ca14701d4038847f2052060484b4ff380ea01bc25545e586ce1792789cf131f253bd603a806f1e16) (ReplayFast.packedGroup 6 0x92418588dd1a5a0f943e8880f140a43cc14c837f1b4b0e6c1df4d6b81ae032400c823b047a3e3405c4d2d85ce027a503c91508b605f44838d2d07e249ec317817d00ea01cc03290e122a6440c8ac830b01e635ec0f98a069a5b01d488f4881843e27bc03a806f19f611d44408cf70d062a2267cc33307d51a0e06d80c90c6e1a0a48ac88112292a2689f848522a527de15c8678922b0ffc03a806f19f611d406b80c9122a2434544823b07aa27da544c0db0192468c6d7853693ef01d448683ff00de33ec06c80c906c636bc2948f96922b27dc1ff807500de33ec06c80d70192009c93d823b0c721e1c1ea82d5057201d4038902d219243d47ae817d05ca24524fbc3ff00ea01bc67d88811176243e48684cf19ed22ee06b80c924f637bc11d489f83b21e1a440c0751c85087e10f80752135076e30a81da900b061c01e81eb1ad5139e0f580ef0fd9116e03880752059088e6f980e8843f27bc00281871241076e30f90a281d3070c07480a081471d9c1d7404783862012002c223000a139c051888113de01bc77684750e6a13ac44f80db019214dc039807100de0194012801908163a4c7538561250e07cc75c8ec9043e1c1c3818ed706161e1c1c981db029639f40e8808d008e2a24756421f80ea01cc03786a11e1e0194189868513ee24bc487845b2532087c94e4881800a139c3dac07500de3bdc08cceed08ee3c12051c4e7000a028c03a806f02323bdc0378eed00de1ed431b8eb88f6b11dc80f411989ce01d403781191ded1a1e31a878683b722040ed411984461cd4051800509ce1ed444f87870c6a0464038806f1d3611dc75041198446001427380a3113e1cd434387b50f0e18d445d8025003205441ca814d0f2e1e6c3ba84eb03da163406c80c900de136448484d124ee0d8c66f8eeb241e3b047698249009a046266fc4771dd922ee0378e871d191cd62f080db01ae01d4038806f0052009439a872b0ef6338c3ec92210b16158445d89ec913f01bc01280190e8a054466e47f182a23a4a3dac06f24c23a4a343c4e700e601bc76444e78f6a010427380a304461fc434386370c6a227c0f680ef0c6a1854001807500e2009400c8e431f9640b43c38393029626de0da87ec913f000c03a8f911b4a40da343c47509ce028c03a8fcb000616dc3ba86868fe31ed424284e700ea454a3f6c1810efb1df403e47b5800a139c03a913e89cf11fc23d8005228a11ec0028153014611ec00284e70c6e24840c0909289cf248423f847b0006001423a80711f8e139c0c0902289cf423406b80c909ce423c67c87ec89cf423406d80c9249614da239c5f9113e1fc20a9c0712045001605182230bc211d40148025003200142218151072a19e439984e70d0e1dd42d94005844626dc2758475212a028c2f080d901ae0324039806f00ca337c3da84731a5a07cc2b08dbf1faa3e9426484cf0a5218dc7e98f1b1f32024c0c08153000a3e247da840106c63ee40724d2d80e23dea239c9b7044601c423985611ef511ce3da8223136e11d46964401880211ca696cdbf00de337c275909501b6032403980711faa3e947bd84c9099e14dc0f98fd31e36024c208803b01ce34b48828f0a9a5b039c04980731f4a0364032802710d64a643f587cf253a12cc285830f0d520b7c16b8fae8f6b26dc037847f1d25144e3da8512936f01d44db8fca93e3092414c49b780ea01bc67d80a30446178423a8029004a0064221868702a21dd41ca85b309ce19e2485c2c722e91a96365868889cf01d403887390e5a162a129c6cb21c5054e0c080ef04a5028e258807113e2242c240903d08ea088c05189f10006054c485847b090226dc71685e107463f6488486a509ce468c0c090a4936f01cc873490b80ea01cc870807500e240b405180752206088c05189f102a6000c2f08075121606140c08fc91c7a425c35291a292170c2c4f880f1044607cc05181530bc20e8c924839b12161564493490b800601d47e48e3d223a1a943c380d901ae1e6c1f044e789d601940f9856112160016078830b00f21f743e0800500f9054e2f083a3136e01cc038806f00ca009400c84e71c7e3f6488490e7207a132426780f1061607cc8b28f6921ee00ec16087cd02a60282273c5e1074626dc23a80db019214dc37c807500e601c4032802500323f24880902921be33dc07881f306161324267914d1eb6024c27390f7007632bc3e680a105ce06d48dd90c4936f11d44db49f1844617841d1847513e226dc4d349f180de3c2411185e11b7e1a941d1847500de430c84a89ef1a16468c76149ef80ea01bc77b47c781b2397c71246a58f0633e432040a380de028c74980a30d4a12047ec40a38446028c25887c70f0617841d1847501b6032403a807300e20ae467c86410a6e1c1c35089ef0902439c81e91710ac21a144f849ef80ea33dc264807500e601c48ad90c921c240b484d914f09de0c4c94447c78f0617841d1847501b6032403a807100de33e432085370e0e1f1c7798e9d1d62156430e89ee8f8f01cc03a86a10bc20e8c038806f0f8e3a8c7638ef50ac227c23e3c06f0aae27bc30e8eb88147028c258463b80de0fb48a840a38f8e10043c08d2d08ea036c06c80c900e236bc29b82b906c618ec16f8ef1203638fc24084cf214a40f486b80a31ed1406e11185e1074601bc7848ec380e2))))) (q (q (q (ReplayFast.packedGroup 6 0x38548f98dca91f323e43b74e0b88961a2262fc34f060921ee43d8c5e9bfb1b249114df38a4e10f426c4d419a8245e26f7ce6b0d92376e45b89010f1536fe4748d5c9b5f07d40714dab86ae1ed26d4c84d22e925d600189749b3f382c90b4d89850a19f26c0c749231126b61428678863b000c4d6425d84ba0c7416e4d7b8b22296a6b5c4950581357e1a883049a5b1b248bf4d079b0e48043c54d038d9645fa67fc3210de503ee07980fa99f7167c8ef4cf78eaa4872377c0ef0ddd1a963a886a490cf10344334ced9e9a3cf2672c0f9200d338e2808e169103141c44045ed808a17b2466ce3f19ed1166276845891970c64869473581ee2332376c187119503a610086ec8087010c074450b864a414217bc10905ed058e03481628383039c2854029804e1de406c82dd004a035c910926f00e201bc6718ce5022e01d467d80290ef6036c2638cff09ca42840398ced06161cd468386130aa607bc7128e5f1b0207041f145cb8402172a146c3d10519340635b8daa99d30c746cf4a09857e1c3a503c08f012238524fcc5030642038a4f7c4ff0ade370a4dbc8e90ed9269e2f0914292af148c8f54929803a00cc22149159c161dba488c73b0d45243638090630ee1241e27e83210d721bc2479c503040e183a45dcf8f20bd1ec63d88f3b209d22c652e85db1431229e08681090c7d220623f8a8890f71b2c3648c5a87db0fb478288b11e110fb61f6890c8b9704c42e5480380a236223e6c20102a91f1e330803681db1d2407647bf882e182a3dac7990e211df612e8da88b9f04c42e7921e8ddf07bc0c08dfd11e51bb627d85cd0c1d1a0e0948d0088b7198c25f86ba888f0f5476e424784060f8211ec6ed01c21bba111c6cb0f1623fc42388a9073e1c6c345421f8c923e4c3658f84837b016c05c41538b2616646414119847a3e3411d40478e9619247f0876c801f27342c889c4800b1a1443d400380e2087c00180051f86120481e40058006087c0028fc308ea11ec123807100de338c00786831fe900160a9804700e2000c10f8005026a11d4105811908f611fc12381bd03ca40e4038806f19c6036c064807500e614dc3c387031e4e400482186a103861a144ab41bd88f601c400784cf2045054e001821f00e201bc0a9847b1d4d054e001821f000a0464038847f20721e14038806f19c611d434181531fea01c4267803d01de061c1118f26808f000c10f8005008e06f408c424780e242546af41bd8c5618dc03881bd03b607b482041db80e23fd20dec63700e23fd423d8071037a408c03884cf1e4d06f60c380ef007a18540e1877c823301c403780031d4d011e0018fc3043e000c007c07108fe40e2001c21f023211ec23f8047228a046400181bd08ea003c34180658c6e1d042db400f800a04640be8907043e11ec02381bd022211d406d80c900e6019412381db0a6e154c2db8e91212643740f984eb01de003c3ee90ff06261c1c8a54247800a04640be821f08f600f402381bd02221854315909301de116c1234119808e06f4002821f08ea01bc490817b0f8e046422385070c6e339c3df45b58e4e1c842c54447808e1ed208cc4750b6e1f1c23a806f0e82046428387be83b7111c2da4047808e11d40de800503b624840be87cc8fdb174c26347cd8f8e42543df47c780de1f1c67447bf80de3c143418eb8888f220474841db800a05ec49040ed8f7e1e22023c00501da05ec0ed890701ee07ac10f847f00e601bc0238e7d1d92133477f84471dae1f3402482b91d89111e0bd830b088d1f3610f841100de11fc0398ec9000a05ec0f580f703b6241c0888ed705723b1488788030fd9011e021804681db087c23f847501da3a247cb87cd0f8e42543c340ed81da087c23f8475212a06f403788a70f8e39f46b582371175229e23f8e888fb3205414c40ed843e06f407680048f9b100c93d40ed808611d484a847f0052036c04e88a70fb22444076808d09be036406b80c900e601bc03280271d123b2431c862f0f0e49641fd81f3047606d41ea80a105aa1f344fc8ecc922311d42db877514123a22453c50709a9111e07b81eb0222019422387ed838a089a31dc6150b59156e0f580f50fb9111e403880324f201e42238164848f07ac088824724f2201c11381c31eb1116e07784cf1bb6091e22d9148801f07ac07781111af60c2c3e0824519d6497c123844b088e003a258c1eb01de00f43f641bd843e18ec0de821f08f612048a3821f096200140de855b0902133c852861502fa00f445381eb01de035c01289b70355229e09a81dd12221ec60e181b71e65156e258821f037a00140be86330746249c2b0821f090245ba258c4b1000a06f40be8928896312c410f81bd090200140be8e3f099e3da407385dd0f6106f610f863b000a269c0bf821f0ab606f403a8071124e16242f08633114d06f60bf855b00ea01c449385890bc2229c2fd8d03099e49b40de48a792523a442cd8936837b04d403781bd03ba244242fc8a710bd22062b0892688b707cc2b081648483467c3b8421f843e27bc0028075122a440c5038881043e00144f7845b0481243e2df81a088b701d4487424188b605f407880d700ea01cc032890d1eba1324870914f061635ec3e087c30f9e447c1f8824122b207cc87b4a0788ea220484a800513de087c03a806f19f61a0c50348dd85ce) (ReplayFast.packedGroup 6 0x1f1a447c66126611596447856491f31d2447c49818a4a2602700cdcf1c0223fa9bcc27b050e00da9bbc3670eaa1fda9bac46309494cde4148858a4731b2499b92390d614dce1438398a6db4db43b84f038e9e3c0a9b8c35f0a661c3a9b7c76b26db461c79652f7895e37ea4cad2f701c5233e4ca88cea6d71b249364897818a225c2fc52538666494a9b4c0b303c94d9e3648ddaa6a709bc9a95365832e077a114c05d04514d8e9ae92390f1d4d863af85a9240932662f385e919312d262f38b48a6bf47fc8fa915896e31d4c3aa8b7094d7179c2f48a6a9bb7376c9aec64b0d614d6e1b38f1584de3c523efc7df0e014d66199917726934d241f3535786c60b029aac5d918e1401e28c9006a6a70d9c78953518e260aec253534f8b0a161c27f860e8b27077c0f0805702a1163e2c78c430b26295a984c74d26114d360678610a697167462853498f7221729a3c12d02e94d16144867aa687152439f52ef8d924bc2766d2ef1d994d06257842b09a1163e2c7859d14b50a3e0a4828f07314cfe02d81e2a67b10dc33b533b8d923e3a62ac75118a94ce619986fea66f1b243aa8788a66b1b2419992f0a65b1d8c996533388c612aa998c2a50d454cbe23190dca65b118c351532b9a9a1eaa994c05505814c9e145867ca64b0ccc956506ba0d61db2991c43b0ced4c86327931f8da61ac298ec5d91889088e3aa8222a6370d9c3a7839ea62f4c5c6035319973a2e4c2cd8b88a62f166c5fd531589ea12e4268531389f618428c6c0950136031c06a918ca6232e4c986c5d917214c2632786c7251d2476001891c9d374c3474d9308a61f176463b530d98c6320c2ca8c46a61711ac35049c98bb22722984cc6d0b1e3142983c64f0d8e1ac2982c6a30d3a0aa43794b9f8bd2179c5cf53038572101a980c6c901d944a606380d1048644a230fd0872256187c8984bb78e9e1d345db5269a4d225c297fc1df03c603f412150a1a142135a97ec33307cd4bee18a82d6a48705149218226a5f31d2490852f78466101a97ac7650556195434f52f3a4a61e2a978d0671ab94bbe6ae88e522fa16f494d52ed8d461a7c975c50108d54ba62f78788a5cb4b9463f52e795fe129a972c5dd15c54b8e63f85d918e94b8628384a4a5bf09bc96ec7491ce54b6e19992a69ce735748c488e70e3639ca96cc1710b154b5e590894514654b56362870c9de304f410b8ef0a5a71d94330873ea5a3015c07f80b8993f17bc2f38c9ea59f4b3c65985db15f94b3e2ec85dd15e54b369668aaf0bb62e92966c5d90bba2ab2965d1870ed53b36766914ca593196c13e8678a58f1d8c39f52c5854a198413352c392a20e22960c4fd0e1d4afe07a9272a5774aec3118617257b0fa492891fea57745e482e88e50c364ae68be91fea56f176c5c852b58da6453491c90e293031e644c052b3979a17645e752b19676176459e52afa55e17642ed8adca55f31bc2ee8adaa55b1edc3b652ab8d8a0cac38852a98bb23012953c26f0bc93f467e88580a17342e47c0521d8656487280fd01f18094a9663c85d919054a8e63885d918f5367e6cf914ca543453491c929aa53f0184221529b8da61d443c44f0386ce3c0a94cc7210e4a1a7294bd25b218d4a3e2258595251d4a4e15c8712a51f4a3c3b7529191122392947c8ed251722cc344528984de4a1e324874b23114a0e1b38759112949f61af8712a4f717746414e518cfa19e42208e50a4e304f452f526f8bba2e4a92dd25b0e2549b69298f8ea4d74a0c38952638ebe481292cc76521c1493e06e823aa49704442ad50c3a18645e271ac3671c6a1dba924c35f01c51ed61ae87b4a44f14a4321521d84160faa90bc5290c79483e294870a8fcf0d7c3f3520d8ec6118c2c0520b8a4a1c2a8efc5ab2409473e3a5876ca3770cac387519f84de45661b38382a2a31e4438542b18d420ac4387514f84d21c228a6c64f0da61aba88ec2b50e1944163628ef8a207203c13a50ff89fa038a87bc4ef195d43d619582fca1c30aac3514427884e199a86fc1971ec943763b1869ca1a71b4c87150c789fa1bda862cdd71209430e1b38e3489e313c429b50a38eba1a9a62fc3cd18bd3a36746876ea143131c27884d89447086c5115097909e38063a48e00a12b0f3471f444981d61122849c00313814246001899ca11f000c4de508d806200cc16e80e1098d41460ff83de90bf217c1f55041832e385281bc03300420542814c031243d407e2ec8c06a0370d9c1c350078a4e038a7f0c20b07d13f4e3a087930f0d3f4639c869c9f8f152401b4fc3a49e1dba7d7c7970c793e961a98304914322844674f8f8eaa1e2a7c4c135032e078a7c2c427098d3b4e3cd8ed29ed31d8c2c04f5da3e61e927adcd5d23de1e927acce3b241a35727a6c4fd06420b7401a84c6922b1d2c48a8f2a9e7b36fc47f4f3b8e721cb42c04f33a3ea1e2a785c43b1edd3bd608585369de738d43b84ef1907a47c2775c4fd0de53b4e291863c9d9b1d244db88c29d8f2304762c8d10df93b0e3a886cb0f113ac67588c929d831d7434e4eb18d96323262ec6c90da63172750c6c90da6323a74ec5e70bd2318274dc5910b36310a120c24107d53a3694288e69d13152c39f4e878a9605b477d4cc39986332a73ecfd107d5330e2f38cc29cd71e5c3214e5f86aa0c1271fc7410f2938b606e82429c2f)) (q (ReplayFast.packedGroup 6 0x3741938fa925fd34161ef80df03f21bdc7d481de98b30acc1d743ab8cf216dc3a18c5707e6014c68283aa98af16dc8994849a5924c9c40d8439289216dc4248b8b82da0efa424c54b00561d0c1df93d70ece21249f1416b81d219e413492c9264e206c21c944900561d0c3bc910727e6132425d8f6128760b5435e86c502d63a6c9a58749280628ee9eb93e282d74b24993881b087251243a1816b025a04ac39f83ad077d05ae964881b0b6e10e49939449099205ac7b084cd0cf200ac1df93d7147646cc0f18783252528ee2648269005616dc0998a3b0196014c1f68b8b18ae176462c4a3b8c12132413485b701c60f7c1af871322621e0ca1c943e82d700ac2a58a3b024205ac65fd2ff01c61e0c93e4a3b9ec232fc2c340e98cf209a40748a3b269f4c649a593d927d64ec251dd2c901d24c9c40d84392892048c098812f0252068c015934f0b6e28ec6d9c65b077d28ee96482db032e19e43a183bf14764fdc8288db307570eac39f53f785724fda51dc2690d8a48a402982431d1e29ac0768a3aa7ef1c3ca23819ea69f04c409481a30b6e4d3c65fc767077d03a69649327103610e4a2481230252068c33c802b0b6e441c9f984cd099212ec0748f61283e50ec9fb82d501c61af41af86c50e261e0c0f2820b285a32fc6085449806e327c04b8095018e03449e2544785660ca2a22c5bf24291b9e1a586e70e1d510e85f8c230bb230b2a20c4c9098e13f4726543f9716326aa1ec72f0e6204ca993c441264d50ee1a586e50e1d206e3a183cf0f320d7477c91e10f0e1c4c33b84cf1ab2206c7125439899a13246598d2b07d9196e3b282ab25d909f632d827d05460de413354378546099a34bc6970e7d50d61e7823703c950ce2f08640a863081c1ef5403a632500c9af8d850bc2055c9fb4d3b8ba2175c69d820101c550be3b286a2a85b29d40765403a8062f6213fc65b04fe19e2a15c6e10dce0b72716c0cd1c5950a60fa921e996707940f0812313e9327e02f8150833f14740cf4c9b993e326c65954278a9210a2a12c097243e035c01b53438ece4d0aa11d2290e2150861818305068e0b72a0fcf6101d21622960c3d303ca07840a392c09e673ccc6e5541d858e0f1aa0dc5fb1ec9506617083e6a82f1b8435e4e898ec63a22960c097006d441e32b87090dc24fcc35e90eb99d2503a85ac78303c940a681482d4a15f48a438750ad99da43a47a282e721593a8e04d8ea29f531e0c3864f4f8a3a4b027a4c77b1f513d067a090eb1e9e0b9485a4f419e820b841738f489e833d0417190aea1ab0b0c1e34f67a1aa3d9c17391069f534f5c7d45415a2e61754a09c4f50c21504604d867d1ca213240d38e4d03c1503e35093a91b314ef60d393bca81b0c5416c4fa98a8e3ea2985d3a92615502e18a831b0d79502618a82d4997f431465f41fd83fa05ca377c0610ced187e30f90871dc2404c377905ea80f095c16d540583fa04a40b84a3b951a28ec51b82c71c2d35660f081e51ab23892751c419006d3a3e7518f951d1e06047bc4ff182220592751ceb51d46061c7f84eb582f605f475a4bb197622c5a424c8490b0d500e5e7859b178d20f641e8382a80321340b385c507893b8e77183a2a6274c4c2eb53ff864e1bda9fec4ff08d94fee0d181df03ee04ca9fcc7551d554fde2c685891d354fd6103860f01c20f7a9f9c6571cae1b0412b93e0a7e312f4268537da6fa31e29f7c1170ab536168ac8d851d554fb60d285d2a497024c274924aa7d70b1c9e34b8b81da480c8598b8aa7d31d949eb873ea7cf105c9ed53e5a1f642ec17090ee97630b1c5d853e38ece3a229f0c6c10dca0b529efc6790e76196432d839927bb051c01b53db86ea0ddc01b53d786f24f5a735c6031cd54f669d9934aa7af0dec01b53c994ae167c6234b8b973e2e2a74ed3c925fd326e2f48c9a94eb3a7453a534b94d24d2c64153d5834e175a5dfcbc10da62efa9dbd3b7182148263b3854b06f61cfa664c53b0bde4822479c5e12501028e479860f0c1208140514cbf8f1e438c65f85e719914c5e05b84d498df4c5c6084a7598c617bc6374a6b94d629d42f78a6ca7a706942eb53d1908e23fa092c125024e1cfa9e7d3cd03c14e263a49388a79b033c06f8242a79707ec30853c983f6077a9e3cf5d1b954f1612181dca787195c4d653c1a16635729dfc0ab03c1473671380e3015647329dec54f0ba54eee301816f0b154a0679e9280918b231435152c384de4b0a9dcc59914cd4ede601859914951ea63d484d4a76b28e42d08b88a7672cd42d08a2aa76331342d08a64a75f168452d539580564e529d6cb390b3228aa9d5cc690b3229929d4c7630d3d4e9e6368a690b2e31424a7c94f07054e960af8b22889b161c22685809ce709bc73949638006258a9d1c2c3095e1ad29d0c0cd01960f829cfc41708dd4e7632586aea73714bc25551e38bde478a9ccc4630b4a12a29bac5a526e9419e36490672405478e29d91e2a72f10ac023515f8b4a457a9cac01b02a224b2705c6c71c153b164578ec4a7271d549c653918b563afa8efc76123bd4e3e3a985650f114e36364938b86664bca9c4c7530eaa2f723d4c4fb0f514e1e928878aa70b43147c753838eba4e063c985ab23d94dfe3c985ab22bd4df629d8c6c8a5714ac28d80e2a6f7162c23185b6a6631d8c39f87c78cbe) (q (ReplayFast.packedGroup 6 0x3752a2cc0551a22022c2508644a8af0f547e95455820607dc12154538f2619120fed2ff03ee077a094c12903f951460288150a89f05dc0ba80cb003a022aa26c4f9083e34daa25c7b30f565126035839ea4f349e43d3853d1fe1511e09081748407080c0bb4ea581e23a9404054438a7e1e8aa20c237077d380603082908b231644700543f8bc24952a1cc65f08ce1a8aa16c74b0da61e22892d1250f19507e3bd8f46a8231cf43988584a80728ac9e7c59f167949369d68b46913717e40d0925d113539ce3648ec51e5921de43b866c95fb19dc26493e095f7197434f4af591662402565cacb077a39cc57a8acb15fa4934473883b22fe4f3c9fb940315f54f3e1348289279d500e3648e2115f139ce5658afd0e92500c73944c5898a1742a01cacb249a239c426883b079a0d3ca0882fd05861e94a01541184d20a049e74e73953639cca01c3b9155d4ff64208dcaa7ef0d743cc87090e261c3433c867d09ee195c37b9229064a0b0402a849f01154f3e6e58aaea69f094c5b08f92a49b0ef46ae8afca18f192c45188b7218e19ba763cec70d5d42460308ea29b0b1d546c2504b8eaa412c8ff503b90f213cc2c04fd783ea06aa6c1c40d009a1eaa164c06705911156272841108a9099608981e90341058e16c82d504ca1aea021c0431b06058a783c6b919fd3ade32b86bc9c6b3c1c42c4d758e9e3f5c71a49a981e202024d1c9a30ed216c24d1c9c5139a17a481d4571939a27142f48e91212217a447c89e6801f003c3af8e9113da1cbc75b85d3032e27343b08d75135218742b88769134645564258d86801f26a44f38571001e267c4d4858d0ece0e8c2f0898912ee01cc0379255249a4d7a872d1f51c7540ee74889e6935315c481d80d901ae279c3b083e10ee644ca4d1c9cd13523a443af85e9134540ee2b8899f139a23e430d87471c561dba7ebc269058124be14b868a91c71da41df44ed89da09244714571a69e15c4007892e9e0f21349f1492f81b615c406b8611279e4d3c9fb87650ed201d4039807100de009400c81510b62439481d8f0722aa3f5c0be93c5125d4fde67b8988a7eb17744a453f384de3e4a9f1c36907894f3e9e785e913994f3e2b889c4a78b1a14076534f877a279a98ec47b228927b64e685e90bce27b27cbc5e9136535d62f4898e939321341e14571924227344e485710e4200a4038806f004a00642cf81511d1e3e5c6ba49c98ebe279a2b8c75f13ce1d9c4c487470b1a27343b788e7109a27242b893159eca4a4e0cb8d86a4d701d40378525095548ee37f9063a0c61db2903c17b07d147ee32b93229d7305f40bd8eb8a31700fc07d4083807e443c041516f89be03ea883c36d073d431e9ae826905860bf2850c79906ae1c32848c553001e279a828d11905b9087e3a8821e99cb0c346724e7d82f639f2810c0b709ad0a3e1e9828e9e9b1e6c91d4f498d723d322f6c0eb0bd9237607388dc889301b42244f4183d247ea470c08f11c13a1e077902091c71a1447180049cfb07ac7f84e6b9cfa38ea1aac355068a038a72fc051011536ce36286fc9a0b0f443c34cbf8216355264dce2b0ed92e2e1b48b49827a484253ac31b219d259e935870a909319544b3481b989a166c63f47b78bce47fa30fc0ab1cbd0eae02d805f03b905b606e80df0de503a63a180e907a60a2433c83b90e661cec76e828f22520c749ef40e981d20f5405b82851f4903a607487970a52206c389870b06561b141d5816d2122424c3a492f287571e5c294925b0e163dbc33b84d10cae431a0b6c0e90a523cd43cb871306be0eac92d870b10364c9c9648439006e16cc0b686010a023a1c1df43ab8f2e18f4322822f236d05b67138e6b01c505ae04a809b09ad03a618e881b264e4b240748f6f0cfa19dc39c873b0e5a19640b4816b02da0a9c01b93bd262a184410283bf240e3162153c0970136175a0b6c5b7231648cc5c5803682d703a47b7881b264e05ac0b6419f919a3c220b6c6091d3616dc53a916e82d74b2433b86590cae428404a803702d216dc0b583be82d33d846ff84d081d316dc40d9327259210e4a2480e90e72195c32a8675077e05a49de81a727fa175c26684b902d6184406e81fb0dee50420b5c16d246505a61df82db0e5a1cec39c94490b6e05ac74d846f033e0a9c1d5812102d2187c267852d2789187e2db84d5009e187a1d5c6091d3616dc09983ab07e60e9c04582c106560d2c1ef80df0dee45bc74d8c9b0e921dbc3db94428c3f0fb41d6d31d188d0eae3048e9b073616dc1d782b5056e0eac2678f4122622d2459e43ab8c123a6c0da84d503aa187a153c4cd1f0a51049e7419f8e5a1cec01581a30252048c1d5819f075e0fcc828808b06960b020cfc2b7054e067c26a83ed03963a3c52b43ab899a3e14a2093cd03c905ae1df816d0b0e4ff42c240e981d24b24993881b087251242a781a70bae12e426084c9277a1d0c0b58db30dce069c9de877b00561d8c3038125197d05ae33c802b0e860efc7a4861101ba1bdc15c870e81d319e4134816b269e4b24993881b087251242db874301d236cc3b18b8b0a9600ac2c293f51c4a1cfc9eb83be81d34b240749327103610e4a248743075604b4090812b077e05a497f877f075a1cfa1d5c43910924b240b580e90cf24c9c40d944900560efc9eb83ab0e5e46cc62c82b91a0a) (ReplayFast.packedGroup 6 0x22bc33680b7243119461378f93115e234431087008c4f087c2d1858d0e861d0452d8a6114d2299c2cd8a57292e298c19592df239e28ac47688f1069e1ee44308a4b0e02189c1f545a38e861d041a985a314c229a496f8a2a8b470d4c3a187410316167c6458b4704de342415d8dc8843f163422f87430e82087c6318a5f190631ec0c485a12792525c63e85a30656473c47388f1115e21841f58c07069e4fcca0145a38b1a117c10f87411906297c3a18c7b02824b7c9e781350f0a02dc79481e3060a0b0c0cb82691c2d150e1a98e1a88bf3ba44e2421f828204d410f845f0e8229a43a18a610f0a357496f88f11456218405b81e5286a082c1f48a4a88bf050409a817f0312062c2a1804f19c2117c1d48cf28a871d043a294351b4a1e140f28d09057e0af415b8d6f1c22372469888f71bc9117e3a087452882339a209c2691ea5087ea4c858d0e861d0475f821f14b629845348a67292e298c1b5c6490a86357210fc1410e861c9439087850e821d140bf81890316087c6368c6525be4eb41b58c671ade36c46848235046e07dc15f82b7057a0efc17e942f0d3e11841908fe286d71d04636874318ca4b7c9d691cf11e221841b5832b069e0fac9db436b8e8631943a08c6d250e09a496f93ad02821e147a9421f8b1a525c0bf94991d7e11d41b5821f0e923574472884308263aac5e944139aba23948be87430826094c6444433846e1902209cd5d027e04e42c686490a8627844f1891e843f04fc09c87430e8227a46458c970b4632445ec89e51122104c3cf826d052a087a209c6490ea21b2c22f866d115a222494184130d110dae2c694991d7e1d04a4b813f0272062423a8743086627a46458c970b4632444f288930c920dac3d1845f0cda0ecc45a8dd71821117e32487510816103c35288b9115e059c1c08f9286d71d043a18c8b06d652ea219c58d292e04fc09c94991d7e11d43a187210f021c9c6ae88e522fa117c6428c8913ae274c76185430bc2194c32885810c7a1e7ca5888650865117e2c694991d7e525c09f813908ea0504392878525be117c4ee8b4113b2247c3258c8d25ba09a470386bd05fa1b0427e91a49c0f0b0c7ad491f9aba239c45788e50e9219b48c4838104da225420791d888bf357447688b30e921c943248543168a247c222845f0d121b147508c930d7a0b3c71394a0923f3574472917d0e4a1c8439385812776178430085fb25024a6c3628c930d7a0b3c8e6454391ca45f447688b30e421c9c3528ec3088a17842c04141a93216343a187210e8a1c9c82490452986150c0a08189293a16842cf891f027a2b5456e94971d7e2b845728649239e1b2c47692811166178435284450b01247ea4e8745076635747158b7c82831d140a08a38910f177452f4141a98628642a1858d110e525c52b82ab1246247ca4e813b02820e6c3a2874320924b74136867f0e861c84a1c8de5053a20543d1842d1c66110c02d81c91a61221e50c8923123e527409d81410e8a1d0c8248a630e9619243b688e7115e3e4c023838104da059c2ed840f110e005a2f9c5f30cd9150e3a292310a86381c51c52319432381e0c48db12462388a2a1c7450e8204f451e83bf0b1a1d143a190492986527409e81410276150c1b3874f0eda381c472826904de210c515839f069e0a4c160454386ce1d3c491891f0f0a0afc15b82bd1bca3724124826f14560c140278475292e298c324876d008e239c47281671086150c207944aa9871d1452d8ad9027a2e3aa60ce3300c2529aa5fc4871c6552f6185829a8a1f137c28754bb84da3c4aa5cc4e101f552de96f8b3ca96b12a426784aaa9674b7c54a54b1892238caa57c74f193540eea518ee90e421c9c81d80e2a95b1e04385925b1dd21c8439391b701c614042c054ab8b3631eaa54c0551a49529e3a18d24a94b021c21e84aca9471c8439381fb03ee1612a50cee90f02190432286032301527e63e859f14c552763a0874529372e74534813d15cd526609a87850e8a24b449254979dd21c94390872708c61a7435185870b020aac19282050a06459c0718089200e12aaa4ac7210e4e117c2c084f509553ba6390872700e201d42c34ebf8f023afa53aca750e153afe297881f1dd23afaa49c765075d52461b482c70791523e32e86bca0d7193c363906aa91b36a442c548ba2ea0f9c16190f48b930cac86344c78ade3662212c4250b92131aa44c125006d1f362eb87cd0ba1178e07885e2947728ec01b4a758a0629d261dc50309f6350a596cb2d058e30eaa43cb2d04a62cc219cc3390bc552163bd87868acb1d4c2b2878ca48704440f59242a9071b2435854818a063b52a0bc65d282d17b640a87cf0bd951fe09181270ba551f629484d0a8f71b846a1547981320c8465f5477897a10a2a3ac763111e50e401b547381ce0202a38c32105b951be2798470a8db38e48ba546b908e22341d0871d0acd418e31e810b0c813c6678c8f8703723e52806d0630e013b5619386f29d2f3a5c0c6818120193a5e76a8e96a8d349740d04ed583063b520b2c11702c9519e08b81a0a8cb0f3c0f04fdda2320b526d3cfdd0ac23f2a0d6c5b903592ebe88c8da686732ebc19c546389221efa22bc41109ca115a0bcc12d02f1518625785d0a8bf38ec58a545d840206aa9d2c20502ed2d4651b93a516a1516e01a803306fa)))) (q (q (ReplayFast.packedGroup 6 0x30ee3b1872f1d16394c0d28c3b0c2147360bb943ca37b130436051978172033408091d705ad463693d8ae6a27b040405c50ed850a1c22771c00f1dc5434619390d09c8b0f3c72250e1879e101a108c051042142de24985b31fa616ba858d0b121da0b9485b50b185ce0b8c85847c586361c1c1b140f781ee1f12851c23d0dea13f436050338976350a7cec41708d53e5e1848f96889f113c7ce4ff98cae19ea6aac10d1aa93fbe4d4800705311a5e349869b0e7d1a4634886969aab0c6c6aa4fe78042022a475c47711d53f8e32e86b90d3d3e862bb85b29a6f140469b429fa48a0a7a6eacdd5206505ce10281729f3b03cc0404f9785c20cf2212c4fb08493db6048913c9ed74d2c9e485a10b36297a791c59f18f53bf61a988649d23473c9488e908aeb15d42b5873e9d2319243464e838e921e2a62ac185031606347b54afd95fa0b941708f2295fb3c7c1718ff895f7500c5a34a8982de1d9c2c248ab94562a5409e8b0e914b03c40c28dc090bf03d405247eb9cda390c3428de489671fac259463b8aa618ea3c4c05b294d18a620c84428afb1d74130c6e115f501763a087910ef21e1c2be85070bc21e443c491ed0b1a18ac02e885f04c20edc1de83bb0b5e15cc2b78a8915fa22943148a611812088445548a594be301c5c98bcf23fe0d9c82588fd120a20ec4308e4b07d118a662a8a4b18162ed43aa8e830c52426c83c88a50d0a3e82741c3db1f7e05ec80b4c559156088410d8a3d147228649af83d504de28aa455c629114a22ac8be886123fe0fac5e9832b0ea23bf43864afd8f2215f4710865725920a1415c8afd0e192a2637089b18cba428a2b4c60f0fb6038a130c7910f1244742be879123da18ac3bc86e50dc209842b485ae84c31d0413083b7055d217e315810b07f607ec121405d876e15f43c481d107261de43a0805d00be327ca2d81250cae110a0e8c1071cbd01763c8878923da1de47b68393029e07442be862b0b5e15a42c684f50e8226c400f801d00ba0df442f873e936337dc3c8878923da1de47b68393029e07441ea857d0c5616bc2b4858d09ea1d040a88031024a0a4442fc65d10be3a2c307485f8a0e178406e8607055e0b04195885f180e49545e7485fa552217c92a8a3c90bf4aa4110885f0c511e262be85290f112676a0586e50e191e263af872f09ea1e222bec99d0f221c2c371925b0e2615f48f68e83219e1d7c39794530f1346f430882011d1515f62be87910e161b8437186c50e26496c4ce858d151240c462a8c43076e1e2452b488d86da059a3c4c5e10f1223fc44689b1178e478c62285ff249131563a98c54951315f41d68a8923ad363e110926495131e4438586e324b61c4c4ce8f9d151208049244a898f221c2c3898f9d0afa1b8436285e1151240c47488d8f14ad3db674f83cf029d363e195858d1896310c62287570a761e249c7890502be21845e383b507ce2fea544c57d1b1e0eb22bec7910e260afc4ce87910e161c4c370857d15123db47ce8f9708fe3b941af87f89f2f26743c8870b1eda3e747cb87f922593e5e3c8927c9edb1e4438586e10afa2a247b68cdf228a11ec7824cdf88fe337a2becfef1fce15f48f64a89933a1e4438586e324b61c4c7b68ef715123e747cb92489f3b006c017889108853e5e103911e9edb1e4479cc2bf0e253a463c88713133a17fc1af91b69b1f13048b985ae93db007c01a8442936b017c6c7499d80061e443bc89ed136a1c4c19587410802267492a83b7130926d629489b493db26d429489b520621e4400189b30ea617843bc87410e261c2c32184010d8a082c3cf899c936b27b474885e1139a01d403880031f2e179c2c58547136927b674885e10e5e1d7c72989ec9e3309bc9f54ecba2f247bc8ba49d1812a02648cb47b18f623c62011c095012e008c0ee894b9296177479a89d08047008c04a802f0056006c016814d2582054275fc78322513af617282e31f393aee1a9870c9d57026c04c922c9cf31cc439d869c9cef24c435f49eb89ca27aa73ac19903361eb271ad18d087605aa6b3cd671c6a39d41708e789c6b0b8c1728ebc9c570adc35149118e62244270bc15f1ed938263cc8e9e9beb026c04c86c09b4b0ecc0044d679cee3aec1738eca95a3026c04a852309a92b3601a803306f9279615583530582013c18282ff0f061c4c38681072856007c04549e3806615344ebc5d728ba17424e9cad104a62b324cacc070bba2b1248fd2cb1f0123de2ee8ade843f0f5410f489389b2135421584af1e71224604c809b0fa521961e8828105f91e7e9c383e88ca738d41f4445f9a12117c72d41c1a47e0702328c741192d167623f84850b39189e392872108c643822d1c7810e251676a608e4288bf11fc721441381e603c47044317862e1a7a1b5c74f1bea45621aac71b0705087e1aa8994828352642c687430e821d1422f814114722e3c5ce8b950b3e16845c98b891d7e525c5cd836b172d05062ce821f028216343a187850e82168c52d8a6114d2166c52b949714c64b7c94384131455168e10f859d02fe06240c5859f1c221d043a18c8b043e18540a081b51ade36c468482b7057a51546f28dc907ca09bc6b38b47016e34c22cec21f028216343a187410656168c31381890b3a167c6288c6d1916325ca4b8c910c9219445a3834f18220fac3ef88590a0e) (q (ReplayFast.packedGroup 6 0x17ec10a83cd077e1d9c7bf82ab15f20ebc1f981ff0476190c2658f1b15ce071c7cc4af9955e0f442a387850efe0f54a0d88f50bf616943b38f7f25a6085477d841f0f06053c1538453025e4f5c06e8fd70506132c26480631e4a0afc57c4c838f062abc1ea9522955f297c1e683d507a2320c5574dd79b0e2daa641cdd70bba4634a668ac4955f0f445c98aaf0ece0f3452f85b90aa6301c6418bcf2a4a17847b2819711b52abe557926ea67b04f499e4aaf879a0f544ca83d1155e2e4c55783d507a2375e2ee8aaa955f53342a38aaf0ba617841ea921506d254c447e8905107621841c283e9036e2b72557c1971bae178493783cd07aa0f4455785dd2a620f445c94aafaa5e2abca98d21524024f8aa97c995299a2aaa6ebc3d514be46342a383d511ea16141e883cd0b1a065c6eb54cb816a018a938c74b1d21375e4ca8dd7212e2e4a937ca5f07aa46326f8d0db117a43c252fc3d507a20f348188a5f1b1f49bc5554a5f94be363c2ee92709b1f26542dc855315ba532c6f883b71571297e4ca8a5f15ba363c50c4a5f8bba4cf452f552da2fa438aa95cf991d723fd2a8dc5472a354cf610b926486f71cec1bd933caa53302c3698c0caa4f086c3cf5097a12e4f8a239c4ef08e554966f88bceaa37546c2e84df186da37c48ff552393c608542fd863d0a46546aa90c5fb1445547e362832b0e19547615b83ae95f30b7417f4a7d8e922e2a10cc219185e2be410b8a7ca48f000c923551b8a8e3d9447a8582aa33439490a551784d23292306c1b707d1127624e860d24653f5ea0d85fb1fae190a2b9c57311ea3d92a8ac73b0e621cdc39e911904ba51c434f40fb89c603eaa75c12f0361158e29d85ef0ac54e3e3a894ea93c712f44f1450983f61422487c1f1121d187e1e7861e88671e6c21948eb89be23aa3e2c763271d043608687c4a8af1de4a2b5473807651caa1cc76328713c1e27e8f0684cb06dc13255138946074276ac7790e561ccc11e86a30a023b5471253df87a64f7a051c50301454a3e3a6928ea02303ac8084d598efe356275ac17f1d694eee3b393baa74f3c849d352d386f24b4a90bc791241546b63cd91ac9be702a46f9447388e63fc23dfcd990f7e13520b2c1ef02c946fe24c81d0a09b07fc82645cd8b9a46fa567c52308761342511c797242d0866511821904422b3a511ca2314a5544619585070e01074e0e984d4aa1f211c1cf550d84ae51c2a85c75d0e120acc91b55098a6638162568e050955541e0cb85d6aa0b0f547a35503855a099aa80c36d11bd49463a983e724a21e32a7fc52309a153f628186f2a6cb04d49b24fd188c63f4266bc47719ad362621d8d88a9f7085c1f454f98eba195438494f785664bb2a7ac6cb2709326e3a48c9aa9e71d748f654f18d961d4446754ef86563f0aa76d107117a45d2913c797244d335e324868899ab110c02d84d499a7334c66a86d319ad334e36486cb19a553ae32786d30d15039607285d49a7734ec26180e329d3181c9f654e78cba198416e54e5a8e20bfaa71c657264603a2a70c4c10f9a153c0a6805f00ae3df257ac6491d862bd43524ec58d923b147c054df8d821aec9d7c3210de93a7e3cd8e9e919f233c37e4f219e4216549d74f2194ae16646214a7594ea1c4a2c7c58f188e297c2cb8c6299b7024466d4afd80be110a04ec09d15fa3c82a6ec3b1029d536e0848242a9b3161c090844c870f0a4c8e9432386d20e1a157c323055d47e68fc839ea9af1b2c97854d58bba2a5230bd1430c2e186c8ed435584de22bc41d83550cdd25ee323871512f61af2a69d1bd29a31ce47454dd7a40623e4478861b1bad533e2cf9202a99b1d24a65878d11f224143118dd69be3412c47e8905107621344308df11c75532e2f0861b1eca53260cb86529be30fa46f883c4a16742cc90145c38b86230aa63c34d0f324382a18cd7f0d81343619382071a1a0c9ca1854c583d6089aa61c5732749530609e8ac49d771e4475d494f86d2253a8cbc657237a3fe47be825700b20bc48cb54bb8f361e4c1df54b1887619f29f3c07527cd400e0d581b1040217427fbc05f206e110a04ec09d15fa3fdc1739002a94f02f423554a1803e00c40a6524f819a493aa4ec031006a394422154998292051c3e3549780be2092a40cae114c604f45cb545d80b62092a2ac6c926b927ae0f0805703bd024e04989ea9f8f049c7e351af8d6246bc1e1544b8f2e4fcaa20c74527b6389439f543d8d82133418154358bfe4fb2a15c03505aa0b6c190845aa807085ca5753f38ef21e1a8fad15923ea3e3a413c6e5104d4f3e1e893db07314f2610b91daa71f197c233869ca6970d4c3eb5349a6921bfa87fcae5027a2e6a866cadb027a2e420a9c1532696167c63150b1813601cc19290fe9e97026c27d90cc9e8742c47a88f4305c23d2a9c3c52309b14d2e0a98c6ca21745ac37d910a996332646584d7b9af629a2965c3cf03c935ee6bd8a5ea5831de4a408e6e9edb0c3c7b652b5832e175c25792b496930d9c5a452a98ef634163a28d04a5231b1c37e527d8d8a3ada93dc0f5195d48b61d0855923fd478e8f18763245949268ba8d8705961ffe3ff81a0a46310ac2579020a45b318c52f921986da057c2cc91209cf7361c0cb8e7b11f146ee90188f12446218436291bb07cd3c76a4782fd0d8a3c728f1c765179d) (ReplayFast.packedGroup 6 0x41b63a5906ca0f31e5c3eb507586a63d4a836c6c7247541ae1958f5387aa3d4a834c2ef06c5418e3cb8d04937b16644e249b180ea01cc36286cb0d9226ec4d889bc8eef036c06c807500e61d743bb505f80ea01cc85f505ba4fe1ce4729505985863bf282bc233277d414e02f933e931f1d343a7898e91032204782931d22a5337e66991389103220466f8ef6832b08747e180f10329413e28e852d0ad1403e0af8d849fd344e489386ad21e13f6e3c0870a9b5f097417e4ba5812e36ba5d0c7270e5204ca5cfcb9f17422e927a8c7810c7935ee3848442837342047a881b920b528ee9a18a3a82a7054c6bd4fcf88ba39e2602c53b18093f263bd873f1f8b153c2a680369f67138c37d85149f5b42a484d868520f105960b285849f4719140fd863c9f0f195c7c1c13b29bd3dfe9608e249ee71db447388c124760b843584efb8e9641aa76bc5350e210b2e127830f05953af676b86fb1e093a4633282d10d7939fe2a781329cfb46c49d449f9813227e26e6c08f1b9939d606580df0a6d2e862f78ba09b0705cc1d74cad80de0144a444c838a8e161257cca3d179616645ec4af79d7a3c6a55ac5fd0ba92abe21a93f080fb00f4077818700f92a9e0488309253929de3cb852914bf1c4c26a80ff142d297686282528ab3155c2ac900e94371cc439d869e942f13540de84d0927f09a46e548f585a21994a1b48bb85a2099a452c4c11a851f86a5386a688e747e41f442fb876e2aea106cb7f033a2a9a0a2caf70bb632b209bc5d91435024e04988f507aa4aba049c8f50aa60f541e886150126163409b9031041a0beca4d88a5117621346c3847315b6163445d884d1b0e044c41d915900920db40a285bf257905162c687830416062432081450bc21f848258ceb1cf924f631e86450bc20f7a452c58d0c2a22ec4268d87155611ce1b6874f1e8206740db90cd0f3e4af4239915c85f7083409b836d012640c447a855307aa0f4445282fb070a20e441d917d108630f442c91751b0e281c3aa92650f1647fc9fc83e709de0c440c193ee914b083409b87830126163445248bb8f06216447e83e914be4852452c74f295e1db410588e50c8245f43d8c5e124291d9e14283530cfa1c3413f8e210e2615fe26794e4841b04dc1e8820d07aa23d404990310ece1784272857f2a322b0c2ed8be68aff139455c857f17b206dca9847678f061634320820b09ca2ae42bfcbcd033a194a272cb730bb62a921efc20b25790e8e3018a8886333a140c28f728547060c73f420f8f061c4a106c3d107aa024c09b83b7041a526c3a4820f0bc24854482886107d206240e28a18841f0f541e8949b0ece024c2c683cd0f06190453e816f03f21624a0891b1075e111414982ab135a52047489048841b04dc1e883d5079a23d404983b7029e1d9c1cd858d0f0608342f08641074624f453e80d102de07e454494111f063dcc1d7854b0a920adc15a82a3006e3a147d88039114908361078a39041a2aaa17dcbad0bb62ad2107d51914d25464932821715cd083610b85db175a431490a411987aa1e143bf81030231059632081f714f904ee3758d42826f0f3447a8c0507aa0f342ed8ac48203176c60240c184f20a0c01b4093942e24fc47a83d507a21e0c0a781650c0618040d780c100e215fc0498f871f92023c03681010c8a1ec47ca84cb05e60bec17c84cf1f9e3eb47d18fb31f8a139420883090496013407a8e7482030f540d78071079a0402049c3d5035e0f440a783cd0632067483480930203493c6ef83df1175024e03683d107aa0c640ce8925035e053c1e687830c8a1ec426582f305f60be408080e3060e413c836905920ae414c07a8049049604ec1068137012504ee51c806d0276292c10780928633433452e40c191ea0f540b28603035e0f440a78a17127e154c1e68783155e0f6c1f983df1c920c641cd823b060e0c9c32287b109961afc0608af9033a06dc8668a7720f6429c356909c81833e547c38f791f663f6c7e7808f03d2045c07a84e901812abe47a83d502ca180c0d783d1029e285c49f87850efe1e0c5578645023203f445d4aaf91ea0f540d783d1029e46645574af9a09e3fa4836905920ea05ec9254aaf9f7a417c0db908682cb0f441ea814f142e24fc47a8553079a1e0c49e863d0c8229f40fb81f9155e417c0479013117601a408b816509960bcc17d84cf2386448c87790bb2226092c6c14aaf8f06190453e81f920be1e0c3208a7d03f2053c0ce90cd1f79285e1ea83d1142e2aaa53ed0630476190250bc8f507aa0f4450c8a1720622b9a52fc20b286524fe47a83d507a2169c49f8aab15ce286450bc7490ede239c41d8e3b212e23e42df90cc927f24fc2d383d111ea0f5450b8a39042e176c8ed8bac942f4cf450b949b212e067452e4a1792b229a250ac5db18f124fe2d383cd07a20f5449f8ac491eb0f541e883cd14be2abca0d85fb11ea24f42c68a1515a62a9c50b836929824be250ac58d127f292c5be8a7d182124f61ea87850efe1e0c831864103ea046247ac8f5155e320c2c683d107aa506c0cb86150b72154c57c8a151df624fc49e920311f2476c478922309de084c10e8861112e0c341f34efb955e506c0cb8c830b1a425c47a4a15a12e285257cd41b032e4f2484b8a3891eb0f5452f8783155e320c1e8949b0b4a424c0a7941b11ea))) (q (ReplayFast.packedGroup 6 0xf9c2acc2c306563ca228bc5dd15a914261db8b1a89d72b542ed8c44898b12bca3e445185861af2200c82d11460ba433782c30c8e1af21eec0b706050d663dc85c90dfd0d1e05b81e2863b45248a085c720c90b26a0580ff06c5076e0018fc5098a00da0d5c0031afd0656161927c80e7130472985d52322153c0d54071a8520792037c1d5029d00a6001814927b9009e00180b71ea60d1c1ac8fb903c62e9428e9317097612e4a108031285100663cb83dc800700641de8002804b193c70540198006009c1ff83ef003200941dc815100de01cc014840100e206d41f28d9d1a7e2014679407180e2356a064c79b23d501ce00183b91242009c0018019004a052c0ca807100de41140ed807307fe03220edd3f5139a169418e419583b6065400183b3131e0b2448d8927122e0d9c82292108593076c00183b3131e009c1ff8019004a06540a5898900e201bc164894d12fa2d2409e80c8859325242cc8b4912ed076e00c8025032a052c0138003069e01c449b895d13e6260c09e81db0766424ca58899b1d52385a0edc2b9004d01d620584ec80e7000c038806f07fe3a3a013c9e700de01cc160831d032a076c013858d04d2000c1d9897721862622013c06f00e60b0403a84a90a4615c4774802708760b2470041db832a25dc0ed800307662622164c00300523e34771857083b70c744f3807300de3fcc2c68d74832b0ee400140db8bc210ca06cc15d2241035e0c08fac8193315415189b8811f4cdc174408384d23882007c6c72671000e490831d001e020c2d289c50006057c0478989076225da047c003011e06040bd806f004a00641bf87f0811f0654007858d23b6267a046d25f0f8226a2041c003133e035c0648025139a090c11080831aae0654284800f0b1a267c039806f13b61d2c2ac408380de3ae47cc400380e601c480080030a12276a001c07100de3a9c007899f03b60884109821d032a01d40388025030e020c001803f011a3dd46ab8ffa811b16340464003801e06542c6800301021f0c3e5880d1106023c046807500e2009400c8f751aae05447fd837f21e5023e18e800f139a06542c6899f0e961dbc47687b9000601d40388523011a409c27193390a2d023627593c48107003c0ca858d133e1d2c3b788f110c21da404181b500e2023c06c808d01b63c9c46e83e681b701c47ff408d8006036404087c30f9e020c0da899f00e200946ab8f1b0572023404f8f71065a0b2206cc071004a00fc01d8f1b1aae3c7a047c00f011e1a1406d8194811f020c001802901b2032403a8071004a35847ba92611aae073c7fd8fe5007e023c164830b061e0c4c8059005205e102483441db832a003c2c6874b0ede23bc3dd800301ae032403a8071031e064c01e81db1fda090c464862f0c2a11420edc195001e16343a5876f11de1eec0c78193007a000c06b80c900e2076c12188c90c2a45bc81c4451a04e52e48154195863a003c4b1831d001e18542d489a3001d020e18e800f010616949fa89cc81072524490831d001e035c064823b0fde27342d5899f00e2085c4f389c51fea267c8bd88ef0f7614244ed874b1212009400c814d01ae032411d800f0b1a000c03a807300de057c0ad8989076225dc8228e8d032a3a047c58f9108a2020a284c07500e6142435086c50eee424c1db83bb12ea000c4c2899f123a25c61b387551f1e23f447f93851076211c72583a08eef1424007877712c727342d589e68eef1ddc3f7c00f0c2a268a3bbc509001e16a62d489e68ab353bc160450980e601d435086c5001e036e2c69222801f003c3f7807300ea1a8400180db01b2035c064807100de1e843bb87650ec60f844b189c1126e266c4f984ab02be404c74c8559031a40542848fea92c7036403a80730d42036c3d0876312c6249e4b889bd124d25c62cc892090ef0a2471047ef8fde276a007c7ef001e21dc84b831c92c701cc03a86a1129f1b14911487781ae03244e6824324d6424c48e92470b3e4292007c0031b3626ec84b800e8fdf036406b87ef10ee1e448f6876107c21d7c0018071001e425c48e8985136624d60af901690ef1fbc1db887701b219fc06d86f500e601c482f8935129e40043429042929f036406b83e100de0614772493580ea01c40378ef7030a40b243bc0d901ae0f8433f80db0dea24d436591388fdf26c44b18003133e0364064807100de270449b8a0310ee1fbc11089cd212e0d8c9348e9690ef01bc03a8003138212ac28384a9085619240398877058209a4140894f130521de1958353141e21dc38047ef9406192403780750006270425580d9019201cc4b887ef058125c6501897100de01d400189c1095612a4215899f04d219c445a886119f2149450749b980e201bc62a8e9502fe3a024d8c07500de421c4d8400fa40a0eec00749b192c6000c06c80d7212624741dd83b712ea26141f089b1137e1e449318f3f136609a480749b18cfe036c06c86f913621bd489c496380061d2c83d909d14021db4478886113aa24744dc908f05720a148548962a11f01cc0378e210582429c84750a9933e01c403783331d2e33e24ead07b13aa01d40379086a14f0cac836509d9242267c06b80c9063a425c4e682430b3e0884852509780ea01bc9cd4a01800601d403789bf1402421e21d84a8a10350648ba507b80ea01bc9cb84a90639) (q (ReplayFast.packedGroup 6 0x242a82fc5a114c1413e3b480a6a09b03d444b50438f8e1a7a32cc659208538160448e04a08b033c1b15043887219da817c125029940ae32a9237082e4bb21d3c3a705811ace163949123921aca813c79b231d4056640859f14cd0a2e38492c9051600da805d14d0bc25182803c43b0a462b3c6fb91d1094940161e98edc9ff70ff432145ff8bfe190a2bfc27f0cfa38842bf4d379a6e1c2a7fac0b9017e42ba296c52d0a3a038a7e4ce7b1f9229da632c7972695314e6298c649fe7319c2cc8a629fdb1e5c73d8529252e29da7f2c5d918e53f2636291949f8f17745704fc598e2176c56f4f918a8e53a20b1c1630d7d3e2e065934c8a67148429980e29edb00a497f40a989aa174405489da9e631344a2e84d49d4714a466a947c9cff3cc41f44e7b8f2e483a303c0612651028e3018607014533f61a9881e99ef20cc19e4c839902177457241b1824606c262dd3bd0b25314e2cc8a60988f1e0c32143f787ee372a622c1a71cfd300648e84a697ff1f1c4f34bfd9ec630d252cc5e128fd23de47b8c7a935f3e3c95583e68c5314a47a9931724ee018431449a393664b1a4c7c54913451eee091814c8eef05ec921461d85023d4a300c26923e91646134906a8b07029c62845358dc23be206cc35d0fad029e05380d90a6a2b543dd858d09d654849d34535978e036490188e7109a45d41618d87032e0db447288430e9e0e7c1498cf70bc245f462484eb1eca17542e98d990a721cbc39c888d0d461924325897b18b50eb62fd8c8281b303647b580d9075a2f1a219c5471cf50eb667b85e1240623948be853508660eb229ac5351b9e310a29aca592432314a219cf650a8e160c67e40d981b2029c0048bc7046e1e642c8858d274e10cc32286010c0614d44c7834d0ff21c322c8c2371ed903665e3874f01b218746378c0119ee1dbc2c885e10bce239c5fe8bff109a4c5230ec1b5188e33ec2c887771886187431192bc8c3b178430e85e722aa437c62249ab898245ca06cc0a7178e312406c83be8eef0db48bc8cf72446476c89088e711e213bc426886122ea0f141f383091d4503663cb877717f618541b689af1356313452b864b01b216347c5904b03064af27c5c5e11445036690c836d0e9e45e467b922323b6036447384ef0db20874a0088969eeb33dc7a591da9ee3082c9134f6d9dd233da2c1c5b7280a16242c184671ec13d2e1058ee89e4f065c78fc3d51c393ba62f092269dc70b1c6ed4ea982be17bc8254ea381ea238274bc2c728a9385e3cd823721c1029e0538c5091b70b0c4bd40a7814e385c5e38ad51712236c0df8f589c2f029c0da8c49178e313c5c48d5d11b64b7496f8f5922fe450c47381f10b7e09b408986d10d9221349244dbf8d924e72053cc511c2e029c3a48bc7189e2b546df8e9710a624143c582531ec61b1462588a518993a5e56a8d8722ea065c16185dd188e534c3cd8c4d25520b1c59a4dbf978e2feca5781bb1b7e361a746c65d237939061b68749244645e482e88e711ca23c467b81ed109a210c43084ef22ea0e7c1f380f51ed9385e0538e8d1c2e39047b54e179d1a06d405385b90e922f1c5fd836d295e45fc6ae91430c4607b427788e711ca21348be88431b0e48b470b83a09b7f36fc4274e8d814e480c47388e5109a45f45e38d8723fe065c2f08f651886486452b4e5187ce441c19988bc86b31b241ac4e418b1a10cc2fd93a69c6323f47b14e2f89960792053c4eb18a2029c717858d01b63daa717cbc70e9e1dac473884d1b0e31142df8cf681b7036c8a140a7814e13aa713c6c51cf9385e08b889a814f0f6c0538c511c2e3572053c28105be06d47a980b7057e3d5c772803b28e648fc0534e1791e221846278bfb25fa2cd2705c6e90dd6038a6efc443083213526eac03f09cd369e374922b09f2350a6cec9ef0d4135fe1638dfa97932adc2ed8bc883730ccc0dc4d7586860d440714d6183ee05da6adc0cf01be08ea6aac3d11c8101c603881e29a7703041ee4cf3aa2249da65fc8f104d204d44308ba491430b1c363930711424ce25d2cfb9243a3d4a58dd36d17310f761ea83dc820b041404541fda80a07f253acacd294d28ee9438b8c8fc31ce439e87e0906f52841cc435b86b620da507ca2313821912501c26920e927e629c84af2a0d000e00189f89403000c5d249f38006413a4f3c0031f91276e0018fc493ab000c51d40c1800603021bdc00306f527360018d3a938b000c82649c1800629d23f3c0030fcd26fe0019430937b000c9e749bb80063d2a4dcc003293926ce0018fc69363000c71747c780061f1a4d1c0032661267e00194989337000ca20498f8006531a413c003104d26260018dd4930b000c8484983800635524bec00321a1087e001821e92ef000c9f44975800638c22b4c0030ad120de001883692c7000ca3a495d800651e24a6c003197d252600193de926f000c751492780064f6a295c0030a55248600193d6923b000c803491b80064de248bc0031ca110de00184368fd3000c3f449098006433a465c003119523be0018dde91bb000c7134879800621e23fcc0030ff1236600188d8869b000c1a648b5800646da071c00301c520160019180806f000c01b47f1816a0c0a3f7d3fd11691eee2ee8c468eef1d141e993f28b93219c37e45178a2e311a1aac35511a116a66d38f7a8ae3) (ReplayFast.packedGroup 6 0x1f82656c0af1abd2c869bd91b0952f1a1c26c442988521cbc35147f1a296456c23d8f0e8dcf447c772847b2229008e18280230605029e1ee8f5300470d0c16e40138772008c1d8828107a21d1433f80a713a241cc00994390dce1d8c2318399111e1a8c0148733195a2a5a009c023014e0a041e889d120e61b9c1cc801307621fc4590401385020d4c0098f5329412c863a483db0eda23948be8b2122651fc6011828107a2029c4e890730dce0e643b485b119fa148c3f88f6d059a46627b6c2dd294249dc98b84931dd61a823f8c0230e9216343b588ed0f721da42d88cfd0a460a041e883dd10620c0c7b6832b057e02d437f8d0b029a1b146828033024e048c350862d216e11843f684d08dcf48743f8401387a23bf400986e705b92c863a4918f1ec64eaa3ebd4710d41181646e81de814f008c876828122520f4430283b10ed2029c1ed87d722662c849d8905f228335741ac88ec8faf0f44140860520e643b4a1c914113a21fc41cc9195106e16dc8cc8303016a1f5a8ccd47105ba1a840668343042236ba8cac9d105023d4c810899f06863baca0747d785020f441cc89d10e8a0f744188837029a0afc4d981231a161f5ca0d8687232a1a823f8c3d10e8a54543f88926a2830f443a28443016a017c1819515073144a61d88769224f4e9c2d98c44a0e70a04833c25d18af0ad441847d7a04a022c68586871c1e2202302c3531b5e013c182402390920ec401140ed8a523cd450740238772181401187970e9214a473d87d7134e1b1419580ed0bc2489c1058fc322262ed24d3c58d134e18f2011c6050cfe1da454b802302a616c4622c3db226507f605980628047008c3b483db20ce07f462b458b8e8a525c9b9882483fb0f6c3b1802308c614940fe873d0e7638ac158c435087a266a0fec5250ec6118c44781fd0052267c21a8e2a83fb1d8c1e9839903fa0a1c15882b30d46258c39c8c4527f60d042c550678ec61d143b4858d1ed6460479184630e9e1134447912704d20a1c8c486470c96279c9714023818e034412180228c0b0ec43024f6da31e303c74bcbeb15c9181630287490eda239c426919917ad2fae9e48a66969b2f942ec8bea964316845334605876218143b485830cfe3a5c1dc920311e221847b68a13169a2c827b6cdfd1ed93a5e2d093b320be4ec451e82c70e9e4d9a6dfcad90bb6318260ccbcd0bb62ae25e0c5a111612c7e233844c94a72a4c2ee8b1e8c0b0ec430246eda0e63f6485286ed1e1128ce2c6864502a518161dc87690c0a28cc57c8a531bfa2c82529c7490ed22be43b588f110c2294c5a6d2fd1781294e3a4876915f21dac47388c114a63a5c5de4a538666419a519ca53275a37f45a692191465294e3a48dbf27561dac478886125fa294c90c8c189edb39046064dbf8e9237f43b4938d276d284e58e933517691816509860507b634b45a18c0d13be0ccc91b82b921f918163b18463111e0b6c1ed86051b7e43c2302c3d322521d8c231888f1f2245043029305240a1cec4cf8f6d0732069c48d516f967254045154dbfa5620b1c9714a138772284a5fecc6902be2992509d16f0cfe148c5fe87490eda239c478884d10c245345098bb525fa2c72509c7490eda23c443088e522fa0f6c50991b7181a10ac3b688e7118236fc25784d0a36f3e3c1f38e518df644b2509c76d11e22184472884311ce213485c8c0d14264bf49d64bfd8a46118c9ba842b17fa2f445ea874921712ff63a7876d11ca45f47288bfd21723032728c74f0eda23c443088e51086239c45787631ca219b432386a30526441a728d1b707cd30166028c0294271d3c5098e511d9538ae71584a6a2df19fc54bd0a7255e26543a785b906da1db4a5788e711ca213442191751b0e45bc8834a13a11e361c82e81bb152e540450952378b4a118c3b1888f224d32b62d284630ec632b2915d3d11ec5487622e8910a4230aa4907c16d29fa4b626bcc2c31af1481632f845d086a1534a3b51b786662cfa656d4d90e7215244d98cad236d47e62f0920ca333466464951ef854a35ac44751eb8da6488a8edc2071f5510de39d837506ee10dc9a251c982be4fe28e1c289296146de02f9398a333242c5a25195a3a213428c7d3b918d546065e7859f147945ee3978739260945be40983a103de06ec08b94691029457627b86f29e9f0f6c11f820896cb149498b83531e521c3c7a78b648e07118c4b1401386a60a0477e8daf04ba126435080130e0634126d7cdaf058145365e88c8712162cfa5edc74b17b508361068dd69feb1364a2692e680b301647fa4f239e462982722c7431c89452613793c6a2833e442a393bd25b1449e1e9844d073205244d994d8889b1cf41bb844ca243117401451138ede43ce473884d164e242c606483786ea20da870c5e12579437e33e8441129143461e88efd05020d4c6c98305009e0b025edc74d0e9e2f6a867c2851ea53f1e7e38c7ca19b09a49fb50c59732242c58a4be9977a2fa467d8a429393272447e40d98f320362861c16d07c542fe2fd951aa15f453c8614d59899e356481350a99072210c8e950a7979e177455c509d8656425e3628fa8a127276c0d485d6a10f488c84388f8a1231b1473d508f858e3b2a843c6d920d541ee12e82c0a0d745e44788861244613bc82e83e703da49ea834d1f127f205ec82e5065a3de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4a0adc42b026a3c02007c00f02b62f52007c15b11c6004c1468271001e2f4c60c8215095e367a146c15b214e09c60ad88e3002609c490188e522fa37f4146443394262f5a146d0d317e909c613888e307a6003c3b48797051a03a472385a51cc90a360ad88e30432004c58e8bd317a21dc416388e711820a32138c15b04e22ed2146c6d326b909c651e8cfb179d0866140907482b7056c10c874f0ed623948be88e30026324c1298c8c84330a347ba815b04e208641464271801e056c138843307a61d1476e861d87b63892219c74f0ed6239c426843325c509c6138874f02b61dac478886111ce213441d8b9906ce0e0c6069081168509c63a7815b0ed623c443088e522fa0a3413886d50433086482e428d82b63032138c3530c3a238a0adc15b11c6004c14686ed1bfa2fac13846ed8dda056e0ad88e30512004c14686790c8e1eac8bc88e711823f248f58fc68f5736248684559a1fe299a146c559051913b672593f8851b056c471828d09d91bb66fe8c0e8dab1e5c29489ae84d701343638efb25221a24125881111d5056e135801302b645e4473884d23d6242c5a044ed8e9e444a0adc26b0026056c27686ed0daa45e447388c11c2623b41e882df0df20d4c86386d313b2421a376ca6128062b7a36acdfd1d2d13b60ad826b00261d3c6048c0b158a1dac47388ed115e22cc3dc8f8109da2fec8688cd7181d13b647388af1e5a3e0402688ed0f72302c23a84ed181e245494885db10cd056e135801302b647ac64244ed88ea239c46088ed05020f441a98efd0586364c8638dfb05821b142068a090946126487384ed22ad159e96a90c68ab347ac7204271a3d62c0a135c74f001e1dac473884d04d645343a7876b11ca210c47388c1109a20ec45785531f023cb42ac890b161d09ae3a7876b11e22184473883b001e09ac138874f0ed623c443088e51086239c460884d107622bc2a98f811e5a056c2ac8a3929f62aaa2acc04d1c26192c3a7836723e209b47819449081e04543d587b30b82361a138cb9522b247c41348135174a4122135c74f0ed6239c460883b115e30245be8a4b0c963e047968945085609a48948ac482b71d3c8d8400f801e2f5400788e30026056a0fbc5230c7d056e5ed876b11ca210c532950118d1003e3b4800f0b6607dc471801302b646749cf9157178e2f2c2258bd282b7238c00981f7001e1564868904f17b61dac472888b11da22cc47388af147a261c4c58bcb17a22f4c58e936f0c961934947844b04e209ac36a868d053220543d1853f02b6159a2accbc717962f4c9848bd6886f2dbc5e883eba5be2c72146c28d0512437a101d24f11dd07de0fb917911ca210c473884d121645ba0fbc8e303ee45e4478886111ce21341e882812915003e0fb88e300262f6c3b588f110c223b43dc8203147a2f4c21b8ab9042e0fac195855917ae003c77d8b1d058621922acd0790bba2f3a21bcbd317b61dac47687b9086e2f5c0078559163910de5e9864f17b61dac47388c116ca2c74163931e8407080c0fb917911da1ee44718013086e1bb219dc289051a0cea408c275102221ba376cc6b18ce003c77d906d0dda2ce221bc8e30406423c76590591671080e0fb917911da1ee44718013040610dc5318a67001e3bec8368a2b0ddb0b0c1958864886f14948dd433b886e0a3a101c6ed22f107de5da8c031496080c3b485b302be40f40bb9447289e07dc7ec8f09030e4292101c20317690a3e1478948840742dc23a8bb70ed623b43dc88b311ce230419d82030c2a247c60b8c1b0c9e1b1c795906d25221a2426e845501f2469a48fcbb714961dac376c8e510865402101cc030ed216c4525815f207a080c899433b91c6470c19d443f8e8a401219dc33b19fa238c3cb8bb70ed6239c46086ed0c9e10fc60a891f0856386ca3e8fc91cf60d2c15a9163289a13f46b1443f976e238c376843f14951bb63b588e7118230cc48f842b165910fe0af864f176e1dac47388c11f921d141e9843f025b05d40bb9447025604b49fd443f9ae23b7219dc7690b620efc19d8289233a10fc376903d248e26944a48ac68ddb0a2433c873b233a0dfc23a81771ffa511c0fb86ed0732127c15f820e86772edc3b588e7115e302c19d842b1f02302219dc7690b62300c3b483bf228e2edc3b588ed116624bc19d864f22061114a26868922ca1ab487c9235207a491e0af8a4aa2071494252433b86fe1be416f828106a63bf486b91091b26013419d90e710660a5488151b1a3621daa921c64b24852b1e56385dd182524be32786d5125d490e8ca8f80a47f10ac894523b8d964ce22accefb0ab241b291bc1c519f148d60ba81770062037416b4b2da8fa2cb497b4cd78d8e335c948402787aa009a76bc7971dad415e1e690569f6703e47d945638ea6158a4dcc7292a2900b601689b88b3b11d42ce49178cb2245a74fc7791d3d48b629484d89a5f1dfc1828d2f060548763a9922ca36f046c93c503b8eb651aa44dc1f1113511260228448939b151c4e64b498e9e2d224dcc01f13713fbe1858fee81ef07b407b4ff39fe6324219cc0f106712ebe91a8bae8217042c81d40258eae00928d8c8e7118222bc3258f8123333cb48cac42b04d244a61ee93a320411936216864d0cd942de00988e2a0e74b5c54f4f6d949616845fd4d5fa31e34b49d547e18e5e) (ReplayFast.packedGroup 6 0x18d49f94a8d97ee057c6544a87951a451c6ed8a86a26344c439f5147951a1b2454751318a8e285214dc2490bda0a6a62ecfe91e0121b64368c5d1d25446e1e98dc500b601c2889c3bb07723dac2db8c44a223432ca37870a8433209c10c4eb99b3251f274bcf611d7200d474b510da38243c2884cfbd1dc244d4895803d01f5440e8f484d4a1ff02242508d1121f33e8c11d864484b7199412d50f3a8160d8a875c3db0dcd337e11e800f07b6337a49bc93709a9437e1ed9115223e3b7c37384792a2644ca508c00f01a603545084f019e0237c2869cecb183143469d39132a187197409d83f50d8142de41284430e5a338a84fcf7d255d13c627884d694d70f6c535508f8b6e3dac899425b8356096c04c8bf288cb3d8475c842308ca537a507cf35141d30ce84f85750c7d30765e28a55166630cc60e508d886a12fca7f508b951a2a1c7718a36a10f40948314fcda74e3dde2d991329d630354069800f0de63ac2258cee52112405c2588fbe94231bcc5084963805e119c4b14eb1813602641ed8fe91419284604c83db141a25cc7e68a108d1319243448f770cdd2ede5db8c949d433a8475840a78502029a842cfbb1d0a12147db4edfa23e3b7c896507f809e16dc1f650758cc6338ea158ce2a0cb033406786f484b708f40d586b701a6096a74bc6631d2d10a632f8428a0c70c6c1b1505d8eaa1e2ca8788fea0b33124a558c8aa08b3b94896847f223d40e67739117090a44ba811c6c9192d401636082d50d753f2616389729eeb18e46824f73992e4e247b18c948a0b12ec2824f4f8f3a4fca784d447036218247a74f03801e4632780d0f121fa0b8c7ab4eff819a02e276fc47722293b6e772911f090244ca58fc731163d3b6607090449b8b249ca158dc49d7311b49178f6101c2058a753d4170cba51ec37090ea9d2f4f8435d4e1b81ba032c1b14a6b8c1229ac8984e13a0fe422c37d90849b8b1cec6718926999b1b246664d9f9c161a82361c66319c5147e28f84aa89f313e43614d7181c6201423084aa84b7198c5f9825b0de9338e25f86c0979f4c4c2e949639366258c3b18c630f8b48443e244a5894a338c5e74d639e463714a4f4d5f8dfe3222202c40528c9300621a8c009a3b11dc8a54cfb9ec2134a20bc417090533c63bc8e1719e2233468e4417882e110a679c5c71dfd21b6920952a833f21b40cf4c1799e6305c23d8485223533ce8888ed908fe443260dcc1b1d4d335e50c85a115cd318e3bc865d131d28763bc87630cba15d4351498f9d12263c01b4137826e2872244c755119d120e6318489090e120c78244899dda12248a24cb18bf6190a64ed3b3168d32662688f61110131fe056853698c7451c8b484851e11317675c8ea69867057c04e4c1ba07212148114c179db611dc76f4a7983f20f8a539ca730bde29e243dcc5d10f5305649b86c0980f1e649f94bf5a1461af216ac32105a92fce35e86bf013606aa5f5c05f205d105e20b83ec97bf00cc010814c919b0c9c861486d919a21b2467c6c9119d2f6e12485ed29792f3e8b891090df645a25b2cc9916c92afe2ee8abe976f0b1c5a34a15942a2b9a5b2cc9d0bde32c2596c0e117e52c0e02f8afd0066053256ec8b10b4213aa562c797144614a4a3e8fa32519283e2918797141d2aae95b8aaa820304045624ac7915e23047c0934127392af63a486c91ee5284e29487a9144513a64f1892088633d4c1ee831520a110366fd935d081a13a42184a09897a069c01b49d99ea63ca493b931704ae26149de908c935f292c2cf8c068c1b4f8c3068e3a8d671b242f086b2934f2a9496f8a9290231d2440849a5957a176c5ef49879b0e06ec1f449498e9e41943b6492f909a242a48fc099012a0c0a477d0ed1815221e3259199217121be2ee8c62886f2b64570844b15a910ce0df8d8682c305841d0433b918244a210cc7e70e2107de3cb87668027033ca84400f80262f540098a65001e167c2d080130b1a30346268c7f22861784a57820b03ed004e00982191479004e10c800f0b1a1da42d0801315f246045e38c190bf6151c906826b17a5004e00785a104322f1c009826b1e162f4a135c6d322fd004e10c800f23023574472917d11ce230445787490b1a2f4432590b91e5a09a4135923f08661e5c297863d0bc2004c94d8bd284d7357447388af17a23cb41348749217210ac32588c1225210da10cc21904d61d3c3b688e7109a242c515426b91de08643a790f30ed908661358219001e163419d886f0e9e1db4472917d11625484497486f801e1da49d3891f1abd0cee4438a1884d7238c135800f0b421d3c3b688e522fa004c3d58d891896094c627426b801e168410c874f0eda23c4430886f04d653ec56a426b801e21bc3a7876d11e2218419d859911c60864a7d876d11da1ee4459837f05be2b7c32590b92312004c67e8ae104d62b92437c00f0b1a1da47b693b710de302219dc00f0b3e0864603859f28062b7210cc33b0e9e1db4472917d11c60864497cf6314cd247e3cb852f134d0cee19d88ef90ce003a19dc769001e163447193b71eda21bc19d8c0890df1d3c3b688e70c9622348bf91430a7247e4a9448118eda239c460881090cf1d3c3b688e510860db41d08183295d204632590b9232a46223d9c77b20c51bb616191748dab5304525428da4ee24dc98b427199e6)) (q (ReplayFast.packedGroup 6 0x5541e9817102fa0e641ed8a1b12221404379830721b643f485e829b1ead05f6027805103a2022c0639025133e1a84a078d2509a505c61e9804f02e207941cc892d045e08d47058a1a82e3013c02881d1028e022c90d802d2205055605e82b7057a0afc02783bb077206dc0aa817107a215d4788417187720eec05e82bf057a0adc0db800f02aa0f6c02782d907320ddc50d816d204a114c11d817102fa06e216cc3b90776444c05e82bf057a0adc0db878305b20154688808b020640943218d9d0c890b6605e82bd07720eec15f82b7036e003c02783ed09b105f67df901702f642220aac3b90776444c05e82bf057a0adc0db804f00a20e4c04580cd0196033c9d09025195a1a8433f815505b205f46cc8c5c82fb003c9d4941b1f0a05f20dbc04f036e0eb61e88304836f1de43a281b70e7a1cc450d86eb1fba013c33f83db0d523c020dbc779009e1d140db8055216d06de2bc83db0d5219fc3b184d71fc63c0205ec745036e0f4c05e828109060e6439e87370e6210c405e8281036e0f4c24183990e62444c4968da71ea63ee41178d74817b120c05e81b707a6444c1dd83b90e8a0f6c2c18cf5083e0eb41cc84170b150eb63a29113036e0f4c05e84830c160ee41dd83db19ea24b439e873106ee0eb42d9868f124e4f9c3e294388d1f1f949b443ada1a20ddc39883d3163e110c829805b280a0eb4038460b817a120c0db83d30cba338c1b193730885105e3b182870b66105a241c0bd036e0eec1dc8745072a0e3c0a4814715fa00b44b19126883f133c8d181e486c70ddc1ba873b07a624b480284c1223502f60db911307760d8c14080bd0b060f4c1cc87370e8a107c233d1a31f71107e1e983990e6e24b424188810b663dd423381e5016226f205ec363050206dc88983bb07721d141c78149017a0f6c2c18eb119ea267c3738fcd229613cc4d182a504ce33fc9d440bd871e0a041e983bb0e8a1de432e88fb0b06452c343819f0ad600a405e841f0d2a1aea2b5c65d054a22ea1b1c3bb07720d8c00783ed0c160ee41b1800f07760f6c2c18edf090629a47e690850aee15aa305c1b707720d8c00783bb071e0fb43a283db0b06284467a899f22950d8e0db83d307760ee43a28363125a152413d828705660e346318579943a4e9c622454987a60e6449681fd1b890d8e1dd81b70b061de48898745071e15e42a485b306c6067c210841f229915261c783950cba1de41dc87450ec61cfc2a4860b054a254c014460b858204349d44579871e0eec2c1865d0ef21d148a5457593720e622b9c2090d2e12c66ba82c082fb3fa464a409d813a05f46b3438b8cba1de467486910d7906de0db911307760ee41c5857509623144534860b09920f6c8998fd70b6512c62ba838b0962205c2b9828107a200b41cc8daf00460ad402d93e7122115ce2ba838b09620ee41ed83bb036e15e42d9868f1f7e3b9450a817d0ae6405a347ca3d228e1d54845457987720eec62883db082e007c143805b168e0b6c8864575871612c41dc83db077606dc62891130dce3f34534860b226615dc2ba863710d915d637383bb1f9a44cc2bb8a690ad642121c5c4b107720f6c1dd81b719ea444c3a2865d071615d426784c90d820b0c2bc828107a20c141cc91a306561cf41bb90031e5e2b0ca368ad28af3197480290c3005915d61c584b107720f6c1dd81b718a21b9c7e6846707da0a048bc43ed8a0e2d1c64b935918210e2e32e84b107720eec0db8c5107b6444c1f6873106ea0e2c1c6857511f615e434793e720891a3e010805b19aa0c0c18282b51fc515e667a86e71f9a120c53485771eea21b22bad005098228522b5cc1b02fa3b921f6c4b11aaa1d141dd83b9036e31441ed8cf50cba452c88984b1216e338c1438cd5073212ec3c183ed0b6615d460b43ed87da18f46cc91c70af21cfa258c3b907b60eec0db8c5119ea444c3a2838f072612c42b58a690c161a1c899460b99ae2f646088c950eaa085c811879e8ad7182c16f874507720eec0db8395071e12c462883db16063f343b186e719ea19fc241914b0ad61a4c34782c120720d0c8288c970d9237c2305c74507720eec88981b707260f6c5ef8cf50c161a1c1ed8fcd217e2852305c3bb036e0ee43a29113072a0e3c62883db16063f343738cf522961a4c1608e1b02aa506c50a44b187b63f343b18cf50cba44c21b1c5b30c16067a0dcca25151e29540dc8a36836f2f041dd83b90b060f6c7b68f7707720eec2c18bc107b63db4007836322261de430a87451e4a2b741c594eb27e644cc7df90610d0e18e425881b7211112c6258857720892b763b1865d0ef21d142c5882507a2007c80284c9226615d4822436397820ee41dd85830e8a0f6c7e68add0e7a0dd41c683b907b61b9c2338763001e19748b482b527520c6c8b7836322f323eca6589bca2df031c07f8063133545a637384670ec60ee4007865d0582142c755899b00c61af405a8ce89edb335c7b68c9b038a3efa56ec3db0dce003c32e87790ec615d439f91330a8e2b728b2c2c1021a1a828a6ce0f1a852f063a283bb0772160c00787790cba0e3c581914b17be0e4c8898635033e13cc30591c70e7e151c1ed8bc1226518d63bc86352297120c44085750b65287650e85b2999b33346674fd7842a285260bc3db0b0633d43b18c17104a00747eb8a148c6b) (q (ReplayFast.packedGroup 6 0xadc34c94b50759067e031828100560f441cc8377000a0dd41dc83db11f61974488845d006e021c1e883990e621cf415894ca82fb1cc4231844c82e3018c140802b07a20e641bb83750e6223ec32e80050d3e3f3c15a8037016a0eb20aac65d0d7a33a434f406382e216340be86eb0d8a0eec32e806307ea0552031c00502e20eec01580630b6206bc47d865d0b1a05f437486eb0d8a0ee40cf82c119d205568de8154835f2bfc2509386833f148c70d906323520b246f984d51b8a13041cc8613188d018e32e876308c6223c351900505660adc0cf843d094e132c031419f91f61d146e28c6282e305f437586c50cba00141dd819f02e20fd48de81ae811b43647de90fb1dc243bc01e808d102506be8bf8a14833f197415282b70d32401425484c9095505c6002865d005605f437583b902e2148c0d8916515fe127c84f41718ef2197467188fb033e0ee41ed83bb294a249c1cc878302e2022487c8153226505c616091a9059228cc26a84c102e1067e3a2876308c61134744888f0d46246c01b82b7087a52d4031417d87761974002932f02fa16c432e83b90d7a33a4350849309364e1c16482c1050e3bfc1fa417d8cba350c35e817d19d21cc47f1417d9d5600ac32e8ce324fe350c35e82c319d23f8c35093a902fa0fd448d80dd035e47320bec00507760ee41cc8783036205f40cf41b18932149c87982c0833f05c457f849509b105c61608e1b281646a40bb86451d1e29aa098c74508ba383c098891a81f7442c07d8a728097445c7739137225e012ca5c40fb9c26061c75e40eb9d0a3eec7e08fb7008203ea05ecee5211242f46ea9016805700ac0a3814907260e3c1ca865d0ef200141dd83b90e8a4fcc47d879d0a46423401482a504ce0b4c2b583db01d602f4381944702e212841088a970c7218b46cf81cf041105c61ed82c30a4623ec0cf84951b3e08bc0b8419f87b60b0c291938703aa05c631f85e1188a493457c93b702e2325c199925481d7032c05691e709aa1304814402b800a00ac04387450ef21974817872f0f763a2c0758523255d03ae3a287790cba00140158087205e1cbc3dd8e8b0ec60afc0448393072a0ee41dd80eb0942067ca1e83db058605f4899419f81720f6c899924d19da05f2075c7450ef21974002802b010e40bc39787bb1d161d8c15b82bf01120e541dd83b901d62194161817d188a08443508f4909a105f61ed8af9276e28540b8d18f22fe3944a3640eb829a1de405c93870b62054c30484a5168a2d947b340bd8cba0a9413382d326ad00ae1dd802b07720e4c00287450ef202f2015c3b907b60e4c1ca865d0ef200141dd874501d6017c5f5814d0f761d8ca70802b024205c4656943d05860b3c0be84930b623dd4682862d0412038c705850482fb1d8c1ed84750956118434a869b01c60b04784832b0c2a05f457c946d276d05f6770912b217644d4271918a82e353843a287790cba2fac3b1872f29420eec1c9838f072a0ee4802838b09760b049f98e1b281243cc3ce86130d7a229c362858d02ab488c50a40eb97be0eec1dc83db071e0e5400284a7095a118423185b1288e03ac3bc8f7511f61d148eb8d05036246cc316857281d70eec00284a708c612b42d88bdf07260e3c1ca87450ef2475c54b91b325a21a5c16040bd8a4635f204fd18f192d00161dd83b9017a337c889800507a60eec05e83b9013e013c15e80eb03ca078c1cc822f046a40d404580551ef903ae02787790e8a0e3c0a481471a5607442c1808b1bbe031c06793a103563b7c2368c3308e1027e889800507a60eec05e83b9013e160c0758171050205520b8c5830ef20f4c3a283990e76055414d846707b641120aac3db0372411476d84cf0c6e0792075c00507a6444c04f83b90776160c3bc874501d6119c1ed817c81d700141e99113013e0ee41dd80bd0b061d142a4838d01d60f6c3738dff02f903ae3bc8663229603ac0cf85b30c6e38bca1340eb8cc606da04fc005077602f41dc83950292051c2c1809f15fa00b420e84bf08b61b04a6f90651b2613dc160828d20c5027e002838f07a60eec05e911307721d141ed86e71dca44540be8dff090e108c31a9132800b0eec05e83b919be02f41dc837f02e2055402782bf057a0adc1ed83ad013e01540dc808b223e42f47ab90fd21b6419412485ed000a44e204fc3db217a3efc7ab90fd21b6445402582e701d6092413a880f0fa2072404f415587720eec05e81710b061de4889874502aa070c14083d107320f6c39d829b208a1a1c76d429b9ec21f8c35d41c387720eec05e81710b060554889842b0b060f6c7728fbf0372411476d84cf0c6e3d5c84481c3030e28845128047143d06e6232939e82ab05c405e83b902aa0a041e8839907b61cec373817d036f3d8427994de82ab055405e91130772326489e851b004211b487541558776160c05e911307721d140db83d102a906de0db83db0dce37fc2118ce2836f33ec440417d9dca4454242912c82e30eec05e83b902e2013c0e88583160633ec86f417187260eec05e911302fa0ad46c9817100ae21942c180b9227a419464c84cd0d7d05f61ca83bb017a0ee4160817d25a20bbc1a18bf50b06198c581816921bd05f61dd80bd0726444c0b8c7450b062c0c0aac779152e135c7b0819e817b444c1dc867f017a013c15f82bd056e) (ReplayFast.packedGroup 6 0xa9415f83431e0e4e1c35090430926474439794351ae1012e1dd83b900e2018c1ed804b0e8a1e742d881531c3e464a043c25d0fad01c60318281005601c44dc808718ae2442043c08707720eec01580710e761cc439e800500c63c0c1ed845d09264e1c4e880b51335021e1dc83bb005601c439d8731000a3c0c0438911260a0adc28f408787720eec0158071071e00140318f0308ba0a0429194a513a226f2038c06305020f441cc83b907760014015804b1e0620dc0388087011a0eec1e88281106e0ee400785231062008c15f82b50686015c25386a10f7613343798ab5142902361e883991e060f6c71284970926341426893870c5a474402b947f0299021e1dc83bb0056003c025800500c60a041e8883700e23c0c2918831294a008c15f814d0f7612b409384cd0bae2852038d3891e06003c64583db0586097416e9471150e0d0c92786a10582126c8df91330c7e4edc04f85e11c26085c047404b80c60f44140802b000a0eec1dc876308c6223c038839900963ac40a4407188c61d8c39e83771222484473c404b800a00ac031828107a2012c2d2846320ce0eec1dc879d0ec61a8c350873902da35cc59092a90681012e2318763111e012c0be91670732200c0cf4063877200ac0078005077603ac03183db1422021c03881af07720eec23a867f072a0af415c82b3280e02349c48cf504d2003c2d88523017a1b143c588fd11fe2414457884d108e218407d8131094e10ac33890830e362fdc46f8ca882630e341c8874508ba383c48d8fe1230503ee0078c41178a242c59940bd87220acc15c82bd072a1a8419484610c0a2374a02886c811b02f40464071810e0ee41dd802b00c60af41ed8cf514220e34159828704f609a407580050e8a118c381898f0d42152c32386c500e216943ce9162810f0ee41dd802b1422018c1c682b3057a0a1c13d826901d60014043800f1ee623f44268c95168e242c5ec40bda49a4edc04f833303163ec2043c3b9001e0eec1ed8cf50e8a118c381898f0d42152c32386c5026201c62318f6909521784215878f16c219c2031c3b9077600ac00283db142203ec0318087054a0adc1548185032216c41e9839906ee05d439e8523017a39e4253816d204a42c4a7e85d100e2016c6008926817b18540da846111ba02f20c8ca11005216c422e85230ff506161e9876308c605241cc873d06ee483c73c41498e8a0e3c0a4814712c600a2043c3b9077600ac031858d01f60f4c0078a1101d600140438399036204d40a48147133e0b0438180770942126c0d793890d421b1468c878b04ce061401484af0851061647e88ff11821fd49ce8a8d0321018e07d83d307720eec015800f14220f6c00281b7054a0ad415b877d00c60e641bb817d02ea06bc0c2924d276e027c18c83330317062c768406399ea0f4c3a281470052067c0ba845d035e061425581532346018a0dbc3b9077603ec1e9802b14220f6c0028087073205240a38703036244cc92693b7013e0ccc87e41b187a60e644cf940d210e099c89086a081f70ee41dd802b000a03ec00780eb1e06169464b8f7311fa148c64a86c9158d06be8a39389211504c62d2918c81f70ee41dd802b001e28441ed800501f626e40be8087056a06ba043c3b914362444812845d20c6249c04382c081f70ee41dd802b001e28441ed80eb000a03ec1c98131056a0adc154877d036206be0d7924d276e027c1998bb721d106c63b1846300964ccc2549405099245748b98fd1040a13d4402860e835f4f945a341318f0631140988aff035e054c87f9386835f2bfc00783db0ec6118c02586a3280a46e479d8f2f0bc22c1455182c7011d04c63c182c10656386c098815315f24edca1f8a7c8263118c8b2933281f70ee41dd802b001e28441ed8005073203ec15282b5056e1df40cf9447026206120cfc76308c65364254805f136504c69268131276d03ee1cc83b900560eec00280fb057e2bfc00783db2942200c16d804b183a06149268131813e0ccc0984185a7ca2d4480940fb87320ee41dd802b07b6001433f847505820cac70d92d1281a35cc02580fb0263003c8c68af9276e0f9c50a88570a4645f4a5291ff14b2053207dd0d91dc23d548779473248a204a075c00f199a333c5af8bf11872494c7c7408f960a2b0c583864b2471018e031818d03063a62031ceaf030a3faa025c4631226162491990dd0a0645ea015c005077200ac03183d3125a012c140839907b61cf439882810cba3d4c1ee80b705620ad47f184d68097018c1dd8745033e09ec1c6802b07a624b41438c63011e16c430a858d05720af432e8779000a11d41dc8ce3200a148c9f9891b098218e431681e503be460c05684cd032e068c39f8e0b0e8e1af416183db01d6012c09880fb192d04c63b788e7109a0f1a047c745033e09ec1c6802b00c60f4c496828718c60acc15c82bd04d20ee41ed865d0ef2001423a83bb200a4fcc25d879d0c2a148c25684ab099a07940f1820b11ba04c419482c3221249349db809f011e0fa20cfc00500c600ac32e83d307320ddc1ba8ce3125a0d8c01b8171810e07f2031c063000a0a0401583d107321cc439e83b907b623ec32e877907761d140d78171036216c4343819f056e1a6415884a6836306bc031800507a20ee41dd87450b4a3d3a0d7c063050200140b8819f056a)))) (q (q (ReplayFast.packedGroup 6 0x3ee3cb843f19ea14a479c40a7877604745ec8127014e0eec08e8005014a18541dc83db026204dc582895b12be2a8c07d8b00826f085c1f48859109a2edc8ba413187761d140988aa328960e441c9836d026e082c91385e123fe412c47e890502f6213443090811f3d04de3aa9155257a1e7c2df85e10d8a416c579413186da1d5430a821707d2455495e879f10b2216c42b81971e82066c0ce85e109de22bc426884722fa45d4a8082c30bf225ec44e81310cda22342078544826332e47b28ca2824f0eec534811d800a029405380bd9936082c7749142814f029c1dc83bb1821029e1dc8bb507720014052800f0ef20eec21f8a4b014e361c0cb91750586534c08040a78e92213c42988e9120a1dbc3c585a10d8a00642c140a5814e0ee41dd80a5001e001405e8ccb17da27ec6638a7f13fa1d541b680fb16ba3bf4161917528da376c427885110a6213436c86d7108e22dc482885911be0e846fd91ff07d205742de904c81f70db43aa890b058e213c428885328da376c42388b7120a0cc419686d711be0e846fd91ff02ba16f444b40bd814e0ee41dd80a5000a02f414083d106a63bf418282c3016e003c08e822107d2216442691750bba2b0a05ec0a707720eec052800f017a03ec11083e910b2215c42688c122fa373c0938bf717e22c8c5ee864b058e507435a81970bb212bc8b98be6824f08841f4885722fa373c42d884710b221340da875506da455495e9175220e1edc7c783a1032e3d042f0815903421ff450288130da6330c7b28ca881f70ee41dd80a5001e29a205ec00f0bba2c145128ac315460884425890a814f0ee41dd80a5001e3042052c005014a3bf416182df07760ee437c80bd014e2fb44fd8c3114fe27f43aa917506da51b44278853109a211c4828859220e0e848ff8f8f07d20c4c0ae84ef24f5029e1dc8005014a3bf416180bd014e0b7c37c874901f6049c8c0917506da213c426884710b20e840c183e8824f16343a48a4122ea0db4427885311d2211c48291cf220e0e8490a8f8f243a29ec14981570bc21b1473e8a6c81f723e4911920309de239c478884d10c20fa41f380f5061a0cf44178ecb078e26446e640a7977629343a4921906da45d4609884f10a623a442389050ede473c1d0839f242a1e2c2c680a702ae0a4c2f08e26817b0eec05e8005014a3bf4161835305020eb41dc80fb016e047411083e910b2215c426917d22ea0f1c6e785d917ce2f740cb89aa823b2894524948d23ed03ee5e2875522ea214c48287b70f1a1e2c0388c28817b02940028efd06a60a041d683bb07720b0c1a980b7017a167c2cd85830a4a1c3c3628749135e549c50c40bd817a23e491192030bc21b14478905b10c20fa4110821b026d02f647c9223240617842f386c511ce416c42691751771029605280050ef20eec1dc91631d7e02f407d8f6b02a61494a1d80eb254903ee1dc83bb017a00141ed80a50ef2458c75f9113254a1494a1d84750d521be42dc84c101f644ac89184dd096a218c43f851101e603e477082bf21f503ee29284c109aa16c405689cc81d713048da89cc817b0eec1dc83db000a02f43a480eb293e2bec6b19181135e473c47388f1109a218484040eb81d600141dc83db017a03ec88941178586065ca6940fb8a4a1d243b788f110c20f6c89680fb07ce0cac4a7870e81f71d243b788e711f2488c2f086190d8a416c6168bbb183e0db4324940081d700141dc874917d2444c2928f230ede23948be91bb185623e491187b70bc21b1482d8c20817b0eec370865d1d4e4cbc0a985b12265029e61694cf14a102961dd918d014a001488985250e924abc26087db29c2475c50b843d26e20d7c6e286c5041e0e641348d632445029600283b9282e51ec370865d11f63a9c9058ce909761304997852526e21e0c50d943b07ea038c7848398805748a476b400587720f6c1dd80a5001e00ac4248004814b21dc002408fa3ca1304a6f402b99a6012a002c02b0772001400783bb19a60f6c025c23d2271001601583b907760014140804b19220f4464b825311fa240448288af109a1ee44308c1114ba522c5f88a491ce2085c21582711585012e0158749000a012c68183b90056001414083d10e92012c4ee876d228645fc47388f10d9e1b4442688611816326c1f380f503da0cac43282c329160f1c1e189930b7e06ec08e887c80970ee46478c0f0eda239c478884d10c20f4414082df22fe1b6c36e948b07ce0fa44cb8999148e08741098cae800b0eec01583b9000a324464b82530d9624043dc86ff18220ccc5a34005877600ac00283b9011e012c3a481b5014a1d243b683d307b61d148a1917f0bc21b1405393f308b61e744a98523191e4a1c023826908564e1c268921b016612ec6e28399028e00a40e781d517e618fc16985a501c6511c10440a791e22184472917d04a6302c1f38333168102963b688f110c2239442188e7109a2f446049355228645fc1b683c31b0e326c1f384ef07420c4408b85bf01ea23840af889a8097012c50a918d0982148c50b80cd20ca058a025c6a90096023e8a1808da2fe01c62f080638d8a416a025c7491f8a040460c88b10eda45fca57886711e208748698e4110c24a1c36580a507cd00ae00283b9077600ac03180711d62012c1e88281014e32b47a983dd016e148c98b801f0062) (q (ReplayFast.packedGroup 6 0x46b4283851b1736403437e832b0d8a385c35e86bb138a132c0f04357828a0ca611b92270a520d743da8d0d1c2d0c3e71d936527c50c1e5cc92df16850b2e4f185fb1da642fa13dc799079a0c1a038d22300e223e20a2c0050289093e88f868521b508368ba919b220d066608b927f10a61b141c6414584f60514007832905be0834127830f0e9e1db447388e5108642641b5826d04e62134503883b128a0d9c3a786a9082e45d46c3931b0742191c165819902ce031c411430f828a1d3c3b688f110c2239442188e7109a0dac134909906ce0b7c00786a926360c3c08b91751b0e522c45e80930c924a0c2e08356861f1d3c3b688e522fa0fb44e9424f841a0ca416f827b1e2e357412788f110c20e4c426883b049e051400786a91582250c1f483e7228645fc3d28dcb01ea0cbc0f686cf04da336a127c1451769083619482df028a09ec00786a90e921db447388e511e221348be884310c20d6410691751b0e441c1b68f4107d20f9c035824f061e03d466d81bb15661b3c7c7420d801e375c1068417032e53421acc1450e921db4472917d001e48548bf85e10d8a416c2724329828a09ec00787490eda239c47288f1107621348be884310c20d6496f83bb213210a41f481c512722a8412983288853521c1f6c65d082d0eee549860d16310d6613d81450e921db4478886111ce21340078359076208344c38ab3264a2a421d8c84d022d0d665b58b7725fa2c221abcae922ea361c88381610596044c3ff427b84f64abc13d87490eda23948be8145001e429c18ccf8f00e247fa144c44b0b2a158a13dc7970a5209ec1a9841f0e2106a679a85290f2e130418391d709aa016c05782f905e61c44a6989bf0352209a13dc27b051205144ca90a708a24aec54d4289a5be363a13dc14504f6003a09dc65d03fa13044f1813b1a8646f416880370512382c48e8e58860f1304a4287270e4a17442eb927f04021b94413852d1cb109ee18384c114ed0516002827b028a0eec1e68d5d11da0d64473884d10760c645cd83ed17ad0c666ae814507760f3418c88ec84f735740a283bb079a23b41ac835704f6320a1abc3cd06330d5c18c90c684f705141dd83cd1aba23b41ac88e710760ec41e683570a5209ea0a2c005028a2e646ae88e710762f546d691f0877700141dd814508523574472917d11ce213441d874908662d0c58e8d871ec606fca2f44339aba239c42688af25be2e643258f2d157a43145bb4429828a0eec0028d5d11ca45f43a48429153e3d8c55043bb800a0eec21984518bba52dc6c74433877652cc6c744299aba239c42692df1732242c55243bb8a520eec36287b4877714a40a28d5d11ce20ec5638b9925be41ca0fec0b5087a3df20a2c005028906e64d285dd08a105160fe8d5d11ce21340dc8145259a4b7c1b5826907760f3421443bb877617642ed8a9a87772d4c2ee8a98828b06e41dd81fd1aba23b43dc88e7109a20ec1f28433079a2d3496692dd04d2340c0a28f1d058638ec70a81bf159611462ec8aba889b45f41294145957e0512219ca5325be4b320dcc1b9079a07f46ae88e7109a429c6c7836b04d210a61a786ed05f906e626081b91a86107e362917e83730eec0fe81b90e72394c2f08d5d11ca45f46418ec31f8d0eee00285350f3207f41dd83cd255e52143938725083d0eee0fe8d8f25be0eec2ee8b3c877707f46ae88e511ce213454d8a9d15262a4432492830bb214e454c92931d1507f63bc81fd1f1a1c943cd83cd230a107c20b8c1887632acc560855923e107f60fe8e9f0762197420b83ba883f49fc729841d8d8a23ca20bcd5d11ce21348bf91750d8a11421d8cd5d11ce3a7c426883b07620eec1f583ed886647c21f5cb9b1a062e5a1ddc3eb16dd0c1e1838aaa87633a7c4d3866907760dac96f88691a060ec21ddcab11a062aca0fecf3503f90ec6550893b03fb14a43da86c503fa3ba494041fd846207f21d6cf932a5a22b21c9c8e711e220ec42688610c190e46161838a871b24147c7438b8d8a523a1bdc65d12ed0dde46d8f5a86eb2df41b1d2df164d0d0616183c286530dac1b3917f27f20f9c8ff91d30d9e07cc95f94ae86331b148504307a5be047216ccb9523e22f42144c01d051108e6330823885631e6c7fd40c780d246da054c0c701510a6e0028d8c851f14a44f9428981a2424a0edcd2103b50a1e0708f8685030de41bd427b9b561b1486342758b924e72133c76926324b7c9ec426189fa2372104c209173108e61bc950284370fec3c34211832a45d2104cd2d173507f611c88268387130493f94df0a06037c07241c1838235b20dcc4c124fe537c83284f7142d06de8f88c1883631e5ca4241af92ea279a0cfcfc70d8e4b920cec44302d5066e7be84d50a4e2bf20c8cc6d1922112c628418b858651b20c2c037136604842c2417d95ee3e6a0acc765055609820a6c4c113ad052670586bc828f140ca6f41378856141c8eb41318dfa049e2838ac6823b2a542ed8b3a822f361c08b917481f70b0ca69400587620012053cfe518f902969878c80800b029c052800510921eaa053c3b90776001405282891c42003c33c873b259221241ed82db01f63fb405340fb85120a3c04a910d12e5029e1dc83bb014a0f6c8e1908e814b02941dc83db000a0eec08e80a70f6603ec50a40a7814a0ee41ed8005014e) (ReplayFast.packedGroup 6 0x145ca72857f20fd1b662ac949b29023bec72e46cf897634cc72b46b58e861e1c359c73313591a6e25c8d748d2f4c5c46c85d080474f0c05b83d5050a09fc01145718d2e04d471d8839107630f442c85710f491a5e05b83d51f72078c10594c88d2b4ef42a54693816e1a4c42c883b109a38ec7c493e28d270fa41f3820b065638747a981972a2d158e3a185628d231d4c36492e889cb4124229949a88e323ec70541338e721cec099417d8736057c23a817d08e24e7c237946f006605d460d417da05a3584a23944f21363f2c0c38ef6813b0274272817c8d1f456c68e916c81b72fe406d8bee8d130e3479192df15f51a1e16386719eba38ea31cc15f11be412c42385e110b639fa31ac755073e4f448ff462d84d24f0230cc23d1cdd184e64d8f5b25be45fc8a192ad01ea07b418886cb21ed183e3aa922b073d18362ab85612079182e430884110a61832304caeb24a22b4a12cc73f04b204bc4c24605861627c22fec1e503c2048ca2845f9a5ba2c6a2f6c3eb001d148669b84a68a37148428d435987720d621a0c71b068225ea2f4c43b01d10a1e3e9828707e9176613785d888531bf421486ae8bcf43b432b91bd24fe13040e182cf0b824c5a2eeca7508d501ce21980728bb300145bc45cf84d20daa151ce8f18aa0a8c75a81891d290a8e62a82a31d010c0e16783028b93085ca7a447188e211bc0678fe68b8313dc37a45bd869e433a2cfc50316c5166e2ac86cb2901162e7e48a0c8b131324a0a4323a3e60c8a2c1c0b7041232cc93b8cad09e115e629c84a526f915d627b94de8ae7082493b45699e1615a22b5c9c90f1515a62918acf08763fd22b1c779204d152e96493270cb200da2a2d20311ce230442685448a931b142968ea08a3f12f428f45458d664c0229ac6550cb2196a296c65724fd149e80f8333256110e621c84411241147e2a693f12826174228dc8270e1514462158f7c8a0b3b149188ec689f3535459e440188024ce2272cf1b15ee0b9c7d344cb8cba382c07184f90d4d095e79480b71ea6408412b81e305062822255cbb7192e515464a437986f212aa072c5fd09720392100c0cf0976146c50b408f811e132c100443d887a02cc7be44dda0ea0f3c260801f016640147be84d50e72099c2328da31ca5023e04784cb9d16069c12d44bf84de1a22057cf7d0982475c0578e75235603920b1cf7d02c631fc8eb44b58bd22bd2256cd990f7e135a255c27911e90806729927f237a3a2c7c58201000512a693f8e8b1ca61b8c37281a51f1615a2252ce530982051a206c2c70819127e26091d71efa401400f913c88031b14200437b8ef20dea24ec2d103b506762938442804f09a409a8026826302d421e9386805f1b24098401b803600bc0ce448381ba037c37b4219845e08d410c43bf800a0efa233c1ab24fd11962218afd26d108663c181d909aa026c25d8218841302dc1ea8fb9041207820a3c1470d75114e002845288bb12fc01b445391c60fae00280da83b74ef40ed41278d923d8c467812711f9058e07084bb02c60f8e25d84f709a108260918c9e81b719a40a280db04120f8c1e780b7069e317c79482690586357447388af1e5a2e64942813503c6065c457884d1e5a38545cc43e3879e4e54119822d016e0d3c62f8f29059e038c25d9021262e14644a6845b253d08260a280db016e0822183c16d13063bac98b42d3803e008a133c79923c1036e06d83e305a6099c1f583070ee2114636488e7115e3e0421588ed0f7223049ce86fd085312bc28384d087d70fac5cd4417840e07fc62d4267828a036c3cc83cf0ed2260413385b71cca398c3c3419b898202b40cd92ca87d74b7c5a243e38ed22bec96f838d9472167c5c942d381b60e340a28da505a608b41f1865d07d6197439c84c11ca63a2c0e594051efa13546d1849d28250f8e0a28233045a036c1c68417098249fc8de90051c16000c4ae801f29be17548fe8f5e85a7369406d838d05a62cb446a83e30e721c94396865d175e35dc35f84c107d50f8e18f8b2d028a105c1ddc4c124fe10cc70594de85a705141dd82d3019602b41f142d3828a0eec6d282d301b60e3432e814507d61ce42608e8b27a6069c1f180b303550b4e169814501b60f3c0a28417098249fc8de9005000600c4100859285a7036c1c6814508520b4c2198417882e4aca219c4c1034a1752214c7390cba394c1f5c42907d50b4e0a283bb07c61e046d280db071a1de41e782d308a2077c2c9803128fe049480280db071a10ca228c451082e4602228c1970ee2239c42684510976134436086bb08560b0c7058e15008e2e5a228c77901c63e0c26085cf206a1cfc219c43307d64c348f14433898210a696f92b085a7132c36090050d760b4c27b8e0b0de90f8e85a94650246327c7be921e87770f3c71193f2871b036c0a283cf180e1da44c082670b6e398a1acc0b7046e08261e78cb318bd036e0a282090b1a036a104c145046e0f3c104877106af239c193c83b109a0c3a104c32706ae0822193c3270ee2239c426883b028a0f3c11b830e864f05143cd91e10e921dac47687b906b20c7c3cd83cf27e608dc19393031b910c9e3cd83cf27e6385c15f8d09046e36c430a81b5071a0324a618dd51add0c7e10383e3063e0c9c35e438d8f360f3c9f9862b1cc50d660a2879b23c20d5c11b83cf1e9a))) (q (ReplayFast.packedGroup 6 0x2134460864b273a361c4fc9376811b018c362802507aa0f4c58792b1164e1e443a083b725922c74046832b0e261804057d3270cfa19e426487390e761cb42eb82a7034e06ba046c3b724da2c72031c02507aa0f4c58792b1164e018c59f91511f520cac1db8b1d0bca0f9c13488590cfa19e442684c90e72541c6c34063804a0f5403183b71639018e01283d5164e1d5403192f306563ea2031c02507aa0f4c58792170cd2006c95885b9036a39347d4851d06560f9c92a83f728da216442d85e104da0c4441d884d0fce38ec6c381e727da044c29c92490c964dda012c02500c623dc0a2918d011a1b140cc8c83015e3aec27c40af804a018c47b8145231a066464192af0ef63d1c04686c5214e08e44ca80af06324b947d4832b07ce24bc42c42398332320c882808c8333023436292af0d961b247e388a525c90236957877b004a018c47b8145231a02344ca90a703324b9484a84f9033f1d54771408d80c623dc0cc92e50c9600948538f8f11fa23fc057884d09f2067c1e880931b1e10dc1b39377078a065c046419f804a429c7c780af09f21d5403188f703324b946ed82c3000a363c8fa92f304d243d20ccc025255e04ec85340af91fa20ec03188f7004a429c8cf80ae82771d543c583b111f9018e01290a70eaa4abc3bd813b00c6463484a84f903321e2c47e884d22ea361c48582c3032e534c972419982764abc362852d25ca1b2477c8c8280c7018c641841f1df204ea031c025214e1d549578f3d23fe3d8c3c585e100c64b9209dc025214e4abc09d918d001e05ae32b81988277265409d8783000a15fc1eb413b804a429c0028d8f0eaa4abc3ed877b1e8e320c2a5813b1f8e094c36588fd11fe47d4979883b108e09a4195833323e24fe4710867909f204d40ab823d02660bf46e391388277009485390ed0e1213e4134813786661792046c025214e1d6c95785390e3214f429f8e8b0bae4b9425786af1186231c1b0884710c2214c01290a706ce4abc2dc83cd132a45646c391f1140e51241f4827304da4cac1324025a55e1dec01281371e8e46346ae874911ca45f4197813b25ca4abc3bd8025026e3d1c8c6808d09f20b1c7ad80ae82774abc3bd8025026e3d1c8c6841f20b50236957877b004a04dc7a3918d1aba04ec472917d011a485209dc13b11ee4b9432592af0ef6009409b8f47231a3604134819f02d602d47d2419f827623dc957877b004a04dc7a3918d0e9242e42158d5d11ca45f447688b311ce230432582391f8e4e3c369819f052635e435842398062192c3bd82ad04720b0c6fd86b1095e1b1426889d70a4a147439385470fc105ae9578137129613a43bd80251e8e46346ae88e522fa239c460884d11da1d244ed819f1f8e05ac3e3827f065f17843c6427fa55e174ca3f819707320f141b48d8e833f402ca16416ba55e04dc4a584e9027623dc012876513ce1e041a9856682774abc3bd8025026e3d1c8c6894b0e863574472917d02d64b9409d8fc71ede195432c827f0882276c4bb416ba32e195c8de82d11d6611044ed413ba55e1dec01281371e8e09ac8c6413787660edc01292af0ef604dc47b87431af904de1db918d004a00146c792df25ba13e413481370656381c17e4137876e463464181371f8e4abc97792f125ca1b144524025804a02be0028d8e804b0ed427c813b1f8e1e0c0128085076e23dc023918c804b0ed427c8783004a15fc47b4025804a04ec7e383b509f2024c21b875706d21e0c1cd86490a86145c225842f085a0edc8c6876d250e4a3c93888e704da0c4c0358299109a059c40a8a072885009609d8fc7076a13e404984370eae0da43c1808511ee1924789827304da009423a83b7231a1db402388e7109a059c503853d0a7e4764035806d24e100961da84f90f060f2c0b58c83010a23dc1b4813b1f8e3c4c13682730c920cbc049843707364abc28b844b08a2273c4e5846f085602bc972819f004a22e445488c111a610a2237c6490eae39c42f988ad0a7a14fc44487a30fb21a32228c51702763f1c1da84f9012610dc22587831906021425a88f6886f21bc56c43cb8f0604ec7e383b509f2021447b843719060f2c09bd2af0e9641b48068047026e4b9221bc3b509f21e0c1b492af13c6024c0b5813b1f8e0edc2a18353231a11bc2d68e9b0e96343c8808fc3038a10da1e5c3b723190ed61bf816b07ca0b7c1eb416b8766265209dc13b132a0f341e5816b11ee0ed48c6829da29e4f020b5c4f925be0ef48c6413b8f064abc3bd858f09f234141db90ed11ee0aac0498765053a05ac228813b25c905ae0b582a7102e12448374451876e46346ae858f09f243b447b87830a861144641429d9b1e463496e826d05560f9433f839b255e16e474d85ad12b2439c11f829d214a20540e28885044228622c7c3e505be00141eb43cb87960f3c6c74191a5624a8c80f9311254e4aca087ca5715aa04f45c440858d66008c3a1800521da1d9c1428d891c42472c35a8085076e08f400283db029e043c2cd9138821f3a847ef40858046053c33e8093273e388416f86690b664e9c8ab90d71fb201b40c889250db21564a408e5d0092245c048824b122a09dc0878411010915fe142867d21da362435a8093273e26b439680230ece0014710827f029e163c2d791ed1fb21564a40949b1cba41b4363832b22e2) (q (ReplayFast.packedGroup 6 0xa40cb8d8710a624143c58f630d8a428464b402981622f643ed877b004a069405b8047079e387482b81e3045a04d40ed824101c20d1469a8f29059a3d4c25e82c304d200a45ce832322e909064dd8879262d06be0238025034a16f40588c8b17a21d24791876b11ce21340d741db808e00942e98403232106be3bd83cf11f217848ba8d870586065c7948e1d0ba61c9c1fe41a58162011c01292b1168e1dec0cc8b1d07d62cfc7228b4502d634b45a141998766011a058c3bd008d018e0f182c32081011e0318047033202c2023c0470162090401280b7000a06940ed8a0325ba06bc98641db804a280c96e838c834b090401280b703b6069413492dd071a06be3b8918704c9069612081db004a3d4c19581a5181e26bc3b8890d11ce141c4579277262e10ac2608f81181906960128f53065606bc0d28b9b202a090c01241db804a407c98880a525ba16440ed404780c602c40cc80630162090401280b704ba407c13c87491aba239c45788c1110e30bc2608f7d28f610ac0238c2c84f30094120901f0ef600145c092dd04d23d4c1958c0f07aa1e748a092f1232630bc362872524fd097612e80b084cb19cc28885f884bb009412bc3d51aba326c47388f1041621344308e1d07ce0cac0cb90d51e51090e1b4877112b232fc7794241804a008c60480050ae22e520fec0051729076e0d281af8c4a188412041a5921a188c3ef41999822001401283d50d262e720b8ce3b107230f41b483d507ba3d4c161832b079239ac0cb820b1c39058e0028b9c8167276c9ea80368163018c5a38b27016602c464d41179e1603a2059c06322862d1a058c61b1679021e1b487510da6193c87188fd109a059c9f185392569018e03181af010e02c45a083b7163a02cc5a2811710a604be48282528167021c03181af01622d040128b4301662cfc71a854b034e153c9de85d70bc212bc95040b3810e2d0c03183b7163a00145878163168902c61db8087004a06bc0028b0f06d2018c5a28b27163a02c459f812f016613045a181638d920662097c1af010e018c5a28b1d004a001458781a5032e361c427885306c224148f8813503b604bc0b881fc825f021c58e8063168a00940d78163025d07f604b8025035e069c3e38087163a065c6c38853120a1d749028037054a1a7c0eec6c51f1d076e0438b27004a06bc58e8005032e361c426885907ce0cac0d3809700c62d140d2875d0ef61d04a2d81db1af647bc01b41db810e2c9c58e8005161e065c6c3884d10b20f9c195884f108e0da41c38606816706bc0438b2700c617542f083df0bae153c2a68025000a2c3c1b480b101660eac221815107561d740ee81df012a1e0c01b91ed0926223a059c5d70a9e15342ea8025000a2c3c3ae81db107247c409a81dd03be025405980ad0f06134401b91ed2356125c44741db8baa178495c41a5800a2c3c1349159107245f461e8117025f4cec5a140b18eba1dec3a08e350e12152c32a8f6f04d2069c2a793bd024a20f42eb820b2275023e0d3854f1d15021e0d780630fb6021c0478005004a0f543bd8741004602dc058812f155e49dc98b84b9034a35d47a982790182276433381a70c22078c3af8124834b009405b83d5034a3e4470e81e327964ef464f412f804a02dc3ed800507aa146409780dd034a3e4470e81e3279640dc9de80c102a20f7400f82dc825f146448e8d751e523d4c166812f0b1210d40d380c0825f3d4c14189db00460f543bd87412042095c25e84270182069c092875f179d02c601280b70fb6023c1ea8741016204bc73a9413277a076c278851f018232b20edc0b700460f543bd84c90ba21cbc39e907705a62092097c02307aa49dc98b8929083212e4060844308ca0f747a98cad20a607d43f440b1804a008c3ed808f0ef61d047c8854723ca1d7c6ba8f291ea644648288283019a14dc93b89290519021e3ae808f000a00941ea87410fb602c412e812f0e72198432f94e7010e033407081db01ba184423182430b05076e3bd93bd018210c2097c69f0d46140467f40b18fb6023c1db8005004a02c49de812f159a34ea097c025076e023c05893bd0fb61d743a081db025e0a0c5ff412f87ba0092058c12f0162076e13c92c481631f6c3ae874103b6197c0fe81a7034a00dc06080b105fe0d0c6ba94fd04bf13fc15a86a083fb1ce41ea8e1d0bae3ca40fd869a83b70f543bd873f13ce172c058828313d60bfc0fd94da825f1f6c3ae800507aa1dec3a0873b025e0df40d38125068d04be39d875d003e09e412f888f0d3e167c0b690251aea184416084630115023e1db80250e824f0c3ed808f0eba19746d381db237a00141ea877b059e0b4409789e7050607f2097c37d025e049474e41fd87aa0074058837d060a1cfc48485cb03c1076e047865d0fb600940ed826506a20eea047c025011e07f413281db850609e40ed426587aa0c1417e80b1093907f63ed802506a207f439c84c120b60eec27b931683fb17449f684c31ae9023e01283d5016e13047be9317028e13d439c808f03fa3bd43318464835f4ac480f82390ae20092046c08d06360c1a046cf532a1a3ca2031c7410f22018c04680252a0a1dec0d78239800a4c420d7c0252a0a1dec2b8901e811b5214958406380c61b1401283d507a62c3c0468b3f076e2c740ccd2b11f1e04ec47e88ff1686) (ReplayFast.packedGroup 6 0x1c41cd8047014e003c01480eb25c63254643941f04de179484e91f481d702bc05280710736011c053800f0052242c163884f10a651b41b089050656467c9518c8b283e425c7c740af814a02cc053802919263c6464440a58166029c01480af014a324c9f5808704d21c2464740af804a00a40538071008e02bc80f81a70fb6242c429890523fe178434a40af808e009401482df014e01c41cd83db0e86003c96482db01d64b8c64a941f0fb6152c9de85e126be4954134832b015e083a075c90b058e213ca3683610656372c13482e7296219f47a280e9099e1e4438940b3814e0664038836d0052029c0cd81a6815b001407540a780e2023c05392a3047201c43aa8047203e00a405682c31d6e1b148fa82e125e502b604193c6814f011c038839b00520b7c01281b50cd2029c80f875506da02b48ba8d8701220b147a08005262206448cf826f107a0cc441c935f1b0a47d430d884309de16fc03488e12a02225a056c0710052213c1b0919f0471029e038808f898204ec362905b0d7e178416191ff240245d2038c071034a00a40598071011e2f5c19982df25660fdc0cc826f00e62f42047c0a700e200145b78029011e4fac5ea40a780e200145b780ad014e00a4134826f0e122f42059c071008e2ed2056c071000a2dbc9598087011e2f52053c07117a5023e038800516de4acc3ed80250052023c2a58bd108a609bc5ec93c7058603ea038c02905be02cc00280a70fb602b45cd819d191e021c0388c92833b00145cd8029033a324c9f5826904de1c24644419d800a2e6c012802905be41d4047865d051646f464482c3229102b605387db004a00a416f81db20ea130404781d30556197414591bd200a007c131822d015a13540ce8f7c845b2294374865d0eca11c41dd8205040e0eba0e9c0a703b600a416f800500e301cc1db8025011e1aa4023879d03a6096c21e80710465074e260927f094a051ca6f87270baa13dc0e993f283b700a40538005008e06640d380eb03b608b41db8c1125be15146048f0b18dd08b60238c0a83b700a40538199000a069c163867f1df60edc116419980520ccc00283e710ae45f412981db17320b1c7b187170331076e1f38859109a00a41fb87a504d209bc1638c870e123232053c0a5014e0edc95240a7808e00a416f8527000a4c4497892df0d8a1b2c95192f5014d01ce0398e20834f011c60640b383b60edc05940fb811e13048de89bf0e7210f402e8e528167001405980fb046502ce00287db008e00a416f802501d21964964932729c6045c2f4854b0a4a52c499182810166069c9de84d90e5a12e44b387831d3a04846a88c59082e4ffc912870e81f700a41208b9d06d209bc6528f15278e065c07d8c94848300a46ae92df11ca03ac8be8c9b242a186c5c94233808e3024645861718f501c60148071192205ac5ce407180524b7c5cc931900e108b664880871739076e1db8029004a4a94002931125be4a8c07494e329624b8c13493ea82d709bc3f78f9281d7011c5be40b18eb21b2c97940478766011a039c4c1050d011e02387db0162009401482df01d641d4047828b008e02c407588a50d8a01cc1f5816b17a106ae8a7836a81d703ac8bf807281d701cc075879907d602c40d58f0b0772076c5cc8bd5103642ba0edc0eb0f3200a403986c912922f5a0d5cc890d92321a075c07307d602c4012804700521da43bd83cf1c8e2f440b586c5114a321c364890b191230f490588e520b2480a058c0470ef600a416f80250fb602c43cc8e4504ce46440d59075098203ac93f93d3104d06ae0128047016201cc3bd8e091c8a00a416f87690d121dc447383b3109a0fac5e8890b190d02c60d583b3016106ae03980470a9245fa0d2c00516dd067e1b68b9903370b1c0cc40b180e60fac5e8800902d60094023802905be02c20b5c047005201cc741813b11fa24bc64340b18d8a3a84047819b08cd01ce03983bd02c501ce01280470ef601cc722819f192e069464a816b0161069601482c706d206620cfc025008e1dec3a183cf0f2901ce03983bd1915066636483c3235e214c38a89051ec501ce023877b004a0f3c71f8073033200a413785c300520b7c255419980e60094023802905be41d4075819b004a011c04787db035649fc0cc91bc833710f426e41998d8a009402383cf0ef638fc04784c100520b7c1b4809919d20c8468082d5139a098c0cc93d308661cbc1038d8302762f620ccc02904de11c464885790ea22d6a075c233033501ce02380250f3246441538267033212a4039899d1f220a3c0754199804a0f3c023877b1c7e3be40148c950d8a067c058c3b317b1011e00293110052011c1de92a50162029c38492df254502c60029311077a4a94023802925124a8c9fb8d030149011e02383bd2549011e134800527824c42014c199034a009402383cf016200a426093170fb609ec0d784f703b61c9c3c087251ca64f4c7c1831f043d076e2609317079e1f6c0d784f704f602dc7be808f0ef652140ed91bd29be0b4461d822d13120ee41be422d84f613047c19317016e3d4c30f840511b20eea0edc73b0e5a199435b898907b906be05b8f7d011e13043bd927f1d221afc39c873b0e4a1cb41678e8b0d2e262418240b1808e00940d285bd01624a941f592a2805306940588047035e0fac5ec8755192a))))) (q (q (q (ReplayFast.packedGroup 6 0xa321a1c56d268d0b8e17182e505ce37aa171cdbb05c636f219dc7810f0a101c36643358b26053a197c4970aee0cbc019833506731d042d942299aae0e54114432f892e15dc97540b98d9a02e2191c71d0ac90c7e7648ef70d0a3c3a18dcdff020e3f9a18cc7551a0d0c5e09a806286130e540a7421b877e52ec10d430789760f8c35d42f985f20c1c0028978860f239c4268a0685f3357417c41a98352009217fcc6500490be64f48025000a25e48188923138e281c42788472a020edc4c542f5800a2df2175c0990136034c06a8e7685d3026c22e42dd8b4a0092169cd61274a190205cd34701721cfa119ca3d04662ae2168d07b05fd09d60028b8e838316343b4802505a24e9c2918d5d019223b49db87b90382314c01580231e16463c9268ea12671070616881c12756357447388c1115e1da49d3874908ea16e485c8f2d110e09d4026840d167107060e080250b1a1da46299007274d07069d5864b05a200942c681c1016e284c169874d0eda42e48c488e7085609a419d42d3805231aa0e0c1c1000a0b4a0e0c0250b1a16643a6876d2172239c472842b115e45f456281c1168a1a4459d42d3971e4b7c59c42d185a236fc168859911610b4679082d105a60b74012858d05d20bac6968a0f19110bae0158f0b1a5a323a174c6d30c9e1d346ae928111da155c94542dd804a321c0158f0b19260b566818c8c85a70b449d582759aba23b43dc88e7118222bc012874d08ea16e42c690b91e5a0134507918f0d9209d2168c0250b1a31a46968a0f18d50b367968b98856300145cb427f86ce36d48f841f783ee072c6ad422587aa4fca0e0cf2d000a09bc51c409181220ef41db83da823309fc1294091945640c43a08793076e38943c381191dca019c0e08f5705e60be411290f121fa42f4048824b0612178c13983390f82334480e864b024e0ac43a98a3e82331e4c3a083b71c4a1e1c52b804f057a0afca2782b7095a42f488f90fd1eae405c86d844903ce07ac08c9088858b31948188a2d0ea641e473d832b0d8a0ef49798a2885773f4c01242b18d924cec1b3875511fa241441d88c102ce21848f886af082a04541f481c50fa90ab61c98d5c854f057c7bc42658dc209920fbc1f503ed0a7620d844282573c2c29a40b9825602e2102c1ef28cd05e6102817885231ba4819428f92523052146c0230c510a1e23a8c9c82c31d6c0b040138112004a140cbc718920edc628829d01fe45fc362887b1c0e3ada13fc6490d9623f447f8901115e22a43dc8e710d4a11dc37e427b8eb209e6365938a84cb1e4488e857c83bb1d746d381dc83931db447388ed10521ee40cac2e9032a4ce20e3c26504de0ccc17581c703920e220e3c83b10b2071c67c426584de20ac416836110ba48dc1c4415b84e2056c5d2425d9ce2113445642199a12080e721847b1c6507de0e5820283af097459141d386d628e20bad0310049045e3c9802481ff00ac01240bf8416514a029cd1100a619f205cc3a502e901763778678805700ac82392270a5201743cb80b92062454492d850303ba1bda05cc52900561e5c05c80e90bd2045c8af81d3296102e605f87090a5201743cb81d701fe07dc99380b883af02fc01587970a52489c02e870909aa13ec4b340bf8056489c2f085291e6a01743a1879704321dfc05f84d5245a1ea420c84250b9a13ec33a8061196217fc83c88b512ce0cac0eb834d07e625dc1eb800f072e3cbc30440bf8a521e5c05f42198056489c294805d0e861e5c0d887a9017f02fc38941d785ea1ad2015c79703ae18dc38982b90055075e3cb8a230c663cd44e04133856640aa015c05d0e861e5c384802b1e7e19e431b862f0e661c4c15881331ab6259a099c02b0cf21ccc3cb8f3f1e8e40c431b82651ac24544384805d03ae073409982190a95099e1ed9045188509961db802b8a521e5c385802b0cfa0994084870900ba120c2f4823a84cb0d74015c02b0f2e0fc41fd8e251c8d086606980d50ded00ae3cb870d0e12207c02e80e90056120c11d405d8f2e14a4389835300ba1de43a183fd0f2e14a49f9800504320f5a02ec65726461d0c3cb93f3244e41e4002835306ba0174a7183d683f72e643648b9a8197037c06580dd03f628043f640ff81fe508a12ec5d917e1096e294802484871e5c01240298d9200a2120c31b0812132c37942399f96432c7ef4233827a2dba0e7c04f0bf9052e1d984528247048ca12405780ae048c0e7814a845b14a4563420fa70600920eec6550cee370ca8541db8c2a00920e9c713057619dc9a884230a41018e1ea80b700c60f720d3c03500420a42078c0f1203a00fc6ec41998c9e1b4c0cc41a5a80a4e949a385d282f315ec0bc419d8b62054c7314199858e0db48d741919aca51ca0b1c0cd06360c5a0a8c04f09a504ee2b785ac81f7148c01240a58242014405240eb86ce42a48f840b385ce0702057d015192d02b6002814e814b00140a8407180ce07b42708aa7048a36e2023cd4b1a921e1a014c64b016e224c2838504804b02cc05280a700e202b4014802512160294163946d008e214c482832b0f22077438640ad814a02b2053c0051735011e038839b008e029c0078162804b029405980710736011c053800f004a4b8c6498b99192a1dec3c89162814b02940538071008e00a405781a726b63022057c0af014a) (ReplayFast.packedGroup 6 0xfa4142948b03760f54554404d86da045c0978751042231240268175188600145868a571d76057c36283a127a2438a026c6490ea2313c3658253269e088c18c88fd00d60a54446825d081e047c026840282eb05d41084117825e084408b819901fe312452b84250c920d9c3a895011d52057c42287bd209620ec426888d120a17dc8ac89450f4a14fc871826d06221b4c9244199822e0d9c09787510cfe313c3658253063223f447f883b109a230442391591c761e94a24839f074201240df811304960a5c0f78025033216e410292490ffa193c79583ab082a22320ccc4eb166a0f5410887410f26089430c8fd2822f04bc08b8c4f033208443a883b7077a3aec52b8bb30d8a1e7c871933d041623f455b828187aa0c9a0ccc5090421045e0978b350d961be433f82110e82045c0cc83d5044a18643c3419984221d0401283df156e2f2420d877b1f1a2eca08bc117042105ae32486cb21c629749a494f111fe240407a81990c4a22a440e86a51106143a097c3ad025e05ac14043ad800a04bc1c8c3df16d904be1d6812f189200141cd82df0422295c1de839116f50eb60028211025e312413d8c4f0f220f94324839b05be0e341d686c50da61c345cc867f07b63a5c15a824e875b04bc62487511f1e4bcc1d688fd05c236a2097c75101fe313c365938b01fe313c21387bd025d109e108841f14ae4724212c1751885107e1088005077a2dea20dc2530c16241220bc33307ed0f7e1db821087bb09bc807439184222cd40128bc704de40c46c2815f18850dd60af933b27a24fe2156c3bd042300145c48c51042200941568c4925be357447687b911ce2cd4626802f18ca313a156cc51042200941568c4c85f334b45cc42ad805634b4627422da19a0daa108cc510422413c1d98c51045a35744788861189e001415682f916f64bf412b8b0c85f331441088c4925be0ab41ba82f91eb60e448bf437598924b741348d5d11ce213441d83171c750c3e64d820b061d0ab6628822d000a313c1568aa91a063d6c8bf839115ad0ab60028b89055a049a1b1c04f1cbe0792116c211189231442298c51042208b401242f9800a31246288961161a2cdc592874905f108b61168c48842308441cd8669050203fc6278211000a31446ae88e522fa45fc12986c525ea2e320d2c253034908466288bc70e9e1db4472917d11ce21345e382111f1d0d463aa83271c610bd683c8024841f14ac4d8864309fa227c26a411d823a2aac96f8fc483572b4400d41a7a79a34a20d2cf8f23fe13bc1b3886110821ef41f383e922b2474c07a81ed07bd049e002804b024e30240d288ee824f2df40128127017230446ae88e710761b5471d412786c6303c05c8c111aba23b43dc88e71076012c093842b127e09c2093c04b016e0f5405c8c111aba239c42688af034a302c4d086731f0209a460683dd06060a4416188dd1e4e3852025c04b076e049c6048b2718224b7c17a4127817230446ae88e7107606946058005024e1c220d2c363181e1b2c025917f076e30420ccc7510d96192445188b31f26181434540b9876e012e0258c090172302c0d28bfb06c60464607404b80962c9c05c8c0b176a0d8c607819904a6303447e8657000a20ec33c8127927e2df2025c363181e02e460586cb07b64f0c02540b98172304410782f5017230440d58bb4817300945da875506c6303c1a88c090172049c60640b9a062300c5da8a4b02be1d740028b7d034a0d443bc865d0172069ca2b814f0daa3dea0d3c00516fa3024593826f1ffe069ca7b435186a200943c9903103ba53ca1a8c00521da2c9c1ba8c0c834b0d4460881a5004a4e04396932286eb0d8c6078bb516fa0d9c0cd435186a206960d28c11041f114c60441a5834a083c60541a5834a05d460141a5976a00145be836706c6303c3658c090c921d642a98a4b02be00943c985ab06ea2bd440c8c050aaa069481e437586c6303c60480250aa61114169825d0c1a10ac97091d486c70094632802b18122c9c0028b7d06ea30441b18c0b076e2ed48188367233e1d646018a4b1072057c42183a086eb00141ba8c0886c7001420b8c11004a00ac6048b7d05fe0d8a20bc02504ca00146068b7d076e2ed41b3802b18123c546328b26881b42048ac440998ea1b2463b44058e920ccc0e492ef17310be617c861288070be48ec43fd85f241aa1fdc2f90a8103de17c80f687e70be444b40c785f2031a1f1c2f90f590f7e17c927287a70be42ad43d185f2144a1e6c2f9221d0f2e17c87dc83670be40d9401785f2005a1e4c2f9096d031617c80c487770be4933407985f201e21dac2f925390ec617c890287570be43d3407f85f201fa150c2f905410e9617c8cae851b0be446b422d87560014116815907663574473883b074a09bc1d8828d05f2258459b8b250e92184a1d8c10f1c7508b611683a5800a2e22116c22d07560e9413789e5166908b6002822d189a0eac137826b18ca2cda116cd5d11ce2e645c686d304590eae00293c117110e961d28269000a0eac1468b3525be28ea1d5c005021e09a40028d5d11ce4a145c443a584d2056478b88af1e5a31321ccd48f19210e5ea058cd2872b18ac012438d84de25448ac438797562d6496f8cb680c7018c71b8ba486a347ec007434da6aa32aa1a3c20b0a0e514a1a2c4cf09921b3ca6f428d86a6)) (q (ReplayFast.packedGroup 6 0x3d8473690551c9d025600a82b31a12006c3928e111b920254736832521450056684801b005a005404d867f0f0a396c0738e6d0d32390c22f80d5056602ca073c7250e421b14073869c802b026c0168d09002a1a6472d8e6d01cf039c1598dc881cf1bec186809508ea12147198789202234c204ac03f0e8a1bec5cd830d0e863a941378c88802b006c0168d0908260a9404d867f0e861d1472d8e432532117c06a84df0d8a10ac70080151b9200fc4d487c10f86495c40684571c9e133404a8df91e8603c479b827681ab117c253804c81670c146e484cd007e26a472788350455026e00d8e10812b1ae43be403580360b8c68f8d1305c2346a016c0250a46026c0168d091b92398c04a80e6805b34240268e230136006c05983a705820abc01a802d1bfe080a059c0b3020a3424032809b003638446e48db1253239b4079830d09de0a346b740b39c463424032809b00360e9c27b804d003638446e482c10216080c26780d5016634c2085c6990a1600d42364105872a39a207dc7410b6e16cc31585b481e71d047d040e7809a006c3c28741090e12047148e03099e0c1469382e7050d03468118c94812b13cc3c28781009a52fc7ce80950aa6017c051c141008d028600d82c08137026c15987210e4a018404a86a3099204cc39285750d75026e07d804d0432013468494bf1cc609a439287210566026c736869f1ec21aec750409b9bca006c70887230e821d141978d6f0b6e18dc6d88181117e074c53440958e861244692403986160a7c4d4401b8072006c3a093a70b66398a022c04d0e86396c68484771c6624a40168055126d00e601c80990e4a026c3608785012a11d43a18741056a0afc15c8de51a1237e46988dc9123e162c172819112da0e6c2f6403980720afc051801b0f0a1e043a28db11a1201140c38d6f008e04a405040a3857e1d1400d87850f02042c6d88d09014606d40a781c5008d028e0718615007e139c7438d6f03d204a46c540a182420cd201cc7250e421e043a082b507fe0efc08280a1045e00e4a0580d111b9028608487210e52536c71681a703f20eba01cc2b5020a1c94390822f014200e4351846111b9028605182b5020a08bc30a82bf08ea042c68480a1007e1be43f3834b0a66136c72d80f3089d028e15a810507fe0afc23a801b021634240718615045e039c05188c90c5e396c73484e1231504163a083ff077e0424390872905ee1ebc1d740e78e4a502c00d83ff01c61c843c088dd045e03460688da717ea392471140e38e82067206ac7850f021d146848db1030e060402389b51add034606f80cf0a35028e0e08e62808b060415f8d088037028c00d4043a122009201cc7250e42035200dc6cd003605bc06f80dd01a20e6c02287250e421ca43c087410e4e0aac3139493057e232c10381ff28724ea42c285b70c861c1c086915d1e3e0de4a6e8ba1006e00e405a80431ade36c407781811b82362a021ccd919ce33840218cdc8037011439287210036034c06ac0e102c5006e02287250e421e143a2801b02120aac11d939501c611a4351401b808a0aac313801b004a1e0432280d50c85006e3a1801b0e4a1c8446240d5808a0aac39287210ade1a8a022c04501470fbc71140a18e8208f46698e6c808b009415f8d0905720ad402280a301aa1c943a0872714d20efc05085a51cc652541d1818d234a12c46d88e6d072e46a2050c741077e011405187250e4e028406f93bb234a3d8473694df19a502869128e22808b028c0b080451aba239c426872528162fd416187450f4a2e5a022c0450e4a028c0b0940b17ea02847838e6d0e861b2c64440a18e86028c022874b0e4a058419587210e4e051ca6f86bb0d8a14042c0858d0ed623b43dc8d5e808b1c94051816128161aa42a980451cda170437a850109fa136c7218e4f08220284259886a8143390c72d845511d611d422f8e3300aa0412022c0a302c23c5c39286c50d76502c5fa80a105de0bb469880451b91028645787250d8a1aec0ba8d311f26011602282bf056a34246f280e706261a141248e431ec211d404087c10f86497c3e7829901420e6c0da814482eb1c940a582c882c3028c099c23d1d4239b206ac7250132026c06980d50d8237e472786f11cda1ab44ef40a3857e028c085c2b91b91028e15a835d06be0d2c2a987290f0a1e043a287270d9a0e6c6f28d090266398c0a08047029e4e5408594ad1fb6028c544410b9cc61c1c0858e6d1b620c4c077818d0e0904ce1ae82b50e821b346f2806b1a120e6c2a981330e0e39b418989f1103a281443881610b6e18ac31b8e691b6213bc0f680ef0769058623a849708b2390a099cfdb05ba04be026845f1a12396c3f184851c65043e167940b0601013600282ad021e01341088b89004a2fec8188c4314ae0edc0998c49025e313c5e392db171200941088ad5178e2cd41ba9457189904be01282112062310c3a98b890f2604bc13782f506a62cd2087cb89042200940da8369076e40c40878c4314ae0e1441c883b1086216446f94fb176501360268c4a826708443ae802520621c240998f6e825f0fdca8f8f3280c704d4031411f908a216447e91d311be05841f391ff1f1e0c4c07a85f507f5045e2af83d2809b013408b80050721013608b812f009a03fc62786cb04a60c6447e8905000a21344308b0d083e) (q (ReplayFast.packedGroup 6 0xb609e8ada8037006c1de8a14803700b43a4801b0df230644db884f11fe45d47c782c30d8a3adc204401b877a285400d802d828a31c200dc3bd0036331401592ce803731dc00d802b045a06e200dc005077a2eac5d68145174e001401592cc802b52c429293231e1610ec32b805909b100263a4917f1eb24f0495686d100920b846a7400781ea07b41d240038e4e1e043c28721000e00242c680150036126401c8015000e006c00184990059006e0018e6d0006006c3c0871100121d04018803d015d00c6004858d007600c43a2814f0f0200d4322403b8006006c3a087810e22002401d8553013e39b401ece110df6396a01dc0090f0a1e040514031800e005424a80090b1a1c843c287810e4e00c401cc5530b0e050401f4031800e00540018495005b4a6400487411fe60adc3f54015800e00546888007002a0744026800900061c9439087850f0238cc02384790282390c2a9803b28dd005600180070e4a1c8400a804d0012390c23e8e5a8013000c00d87810e1a00247318007057a001c24d84a108ea000c73680071c8638cc6e482b700ea3792004c0090006001c03b87850f021d043a28e63009e16cc2bb92991cda390c15e80452a26019402381e50b350026731802d0006001c00d878100121c34018803908ea009430a862f0006006c7368d6f1c22396c7218db100d207ac1868fb301f2137c44183c88073000c00d8781000e1d0c3c287410e8a01347368d6f1c22396c721830d09c601a437d80f908ee38cc4948d97193e36c4023817b03d604441e8863b07a500c6083862b1bcd00260168007093600244f784c70c561342016c003000e1c943a0802d1cc6128c07d85b3056e4ea418d402d805a00c400180070e4a1c8401c83390b6a005600a803b856e1a7a00ac0151ec2134201cc0070936390a018c02d0006006c3c087110e421c9c7338e0d1ad2161431e8e611caa38f418684ef00d207cc37d80f916ca17446cc8475036500b62228003253216d400382b70fd6319c6b785611cd1000e00382bd005a001c018801b0f02128c38984a10936010439287210e8238ac0018b47012a241c2684003805a001c01884a300061d0425080410e8a49dca4d4031800600b4020800700361d0c3c287810e821d1473181410aa600c424c8dc9173a322c1378153168e02247a88fa301a900c60018e630282154c0168041000e006c3a187850e821d14534949b02a606245ce8c8b0112372401c8db104de08bc06a8b468007000c7318025000e00b425184a1007a1d14052814f006200d60ea84d880631e0401d864280071634016800700361e143a0874500aa0c1401e814f0bfa02240188153249a08bc01a895d00063d42018c02d000e1e143a28089056e51440908031029e4e542fe903700a2006c182858d0e421ca43a0818529461fe400183af006a1b3470b8afa80ab1d040208a69000e1e143c08745008e01bc0528db1030635ba016c0550082001c3c287410e8a073ca4d802c80ab0104003801b0f0a1d0408182bd0116013c00f8055060a2d1c01a832105ae1ae426b40418d8a488c20e80070d8a1e143c0858d1aba23b43dc80251ea2015c0e8804d0082011a02bc58d000e1c843a087271ea2141c29784990b021bf404f40418b2a0502016c02d007900fe0528046807b1e043c280468077001c00d87210e523434a8e833a807339a47318e430aae0502016c745029d00560038743295100263a0813a800f001c12d80070036168a003c007003600b468484130166026c00a8009007200f404087c100ce1d0472d86fb1b6237940c3830b14d203dc94040398012001c00d802d1a12104c059809b0e861d1405080391a8a053c2b9822880731d0c3c287810e8a1bec6d880471cda053c4fa8229272a32cc09082f1015635bc6fc818100e2388c3fc8e68801300b472d8d090166013404d801500361c9439087850f021d1401d867f265a1a7c351846101c60b046f28039008e053c9ca822f046a25f400440398e861d043a2803d00720e6c1df823709c900ee04d80070df6006c0168d09082602cc00a87850f021d146f28e6d00761f04a3980811a6200f4037804680770c2c033803b1cd213846e680791c46362c0f986831add00ee4108e228013006c3a187210e521e143c087410e8a053c4fa822903aa4e54090830118b20c8410f83be800f03c43a087451736006c0168d09082602cc04d80150e86002418580e707ca0ecc19f80db10660d9c1228a051c320204003803d008252f480d87591072210c1d08dd11b2234e46d0814f041208a2004c01b082637746ca80091ba61b341d48d530302299a004cd95009a006c39287850f020f941d98407001200ec04087c90f9649d4441833f19ca1cd40618de91bc214543fc88210c2a4cb47c5403b8e861d1401e803b007e34f468b8db7029e015c78f822881e3006c0168d09082602cc04d801501ce0f941f88dd306160cfc419824528e6020401e8d3f0e8a053c0ea8d2281cf00546f2801b005a342420980b301360c2c078833d1066091450280e71fdd03c63a187451736194496f8c8881cf0e6c36640d580060bf2059cd09005a396c2ce80a18142005601680151cb5025600d8e111b920b846fc40158566006c00a80951b260e9c71140958566006c0168d09082600547088dc91bf2025423a845f025e) (ReplayFast.packedGroup 6 0x2184472884311ce20ec0258bd127f20fa40bd91f0804f01341dc802707d6417c90188e7107600fc5e88d41026a00941f58bd1079e480c473884d046e4a4c0ef403fa0920b6201ec003204d009e1dc83eb1729006e2ed8011804e006c05c8010804f0ef4008401b800a00f400d802716e5006e00d803f007a01040028bab033e2c42023c36d03350106002801b007e1d5401e8bab16220ccc13d8ba900821b149c540418316523a00dc03f00221d5401e801b000a2eac4bf8041008e1b143658ba90eba523c6a18fe305860a4c10640479f1e0c64482819710c23f8478f404187aa2e6404686c91cde0aea01fc0250eaa39ec83c86c506564bca01ec03f007a03fc638403d802200943c9803f004e01949c1804d007a015c02394f320620774020403d80ca009401f803d00221e4c6388c7729e60ccc9b5903103ba31d2032c027007a31dc639827b1799010601e804117a900fe0328011007a09bc63b8137007d019601e826f0022019413293eb18e9019601e826f0fde3e4c6394057804e2f82028c367107900f601e8b3a808311d4008865929f222845f1403d8ae2006a016c0f507e5009e1db8011808200f463c801b0022003c354802729c600b46ae40458656207a013cc7908a6004663c8027008a00940088d5d11ce22bc7c0842b118201042628d7e808b010407f802700220b1c63c80051eb62e9a013c01b008a31e46ae88e7107601040138051000a010407f8ba680a3006c0228011102231e2022c03d165231e464d8d5d11e221841f380f512d223948be921503da010437c917f061a004436b83a4802331e46ae88f110c223948be88ed1166239c426839b0e92010437c803d003606d40228057165225a464d83e722fe48540f6830d01ea13bc02883bb19b64974008825503420f1202bcc791aba006c020805729c600b43bc88e522fa00f401292df087e2dfc64d8f4b2429015e0228c791aba23c443088e522fa23b445988e7109a20ec1cd874900821be401e801b036a30945ab8c9b07ce45fc90a81ed065a0cc4277800500a22e641708dca805b239c41d80410df200f46108005174e372c1b4802c808b011402b405187860f1c38d837306e206844008d4d11320a8406286df00da1a32022c01b18f23574473883b0082009e6e580271c75010600d8045004601940228c790082357447388c1115e006c0028b9900a2490c5d3406598f2006c02280639aba239c426883b00b3372c71d8269062d011663c8041008a016403180651a5a2d5a032cc79007a4b7c61093351969018e0318c791aba239c41d8dcb00b1018e63c8045008200f46ae88e522fa239c46082690e92018c38480651ec62d5a032c33305c230949908c2280c731e413494d725de1c2465d4059808a31e401e8041000a2dfc5cc9335162101461668ba6808b01140028baa808b31e4020837f070e330402882690e1209ac65e404198f200140208045070e00140228bab007a309c63c801b1aba239c41d8369070609a401c4045803600f463c805900c64b7c0328b291aba239c4268045062e3d62032cc7900b2018c96f86a900a209b4032896900df3574478886111ca45f4473884d27c63d6c64d921507ce45fc0f8831101ea13bc66d406580b231e40318d5d11e2218447687b911ce20ec457804502b6006a031c06300af001401e805716fd018e01e800516fe31e46ae88f110c24bf45884059808200145d3803d18421aa463c800980123d6a022c269008a31e402080051aba23b402c806325ba31c2031c7b9174e10045884059808a015e63c82570035011663c8041000a00f461092dd16fd0106002803d18f201045bf862d1c4101067108c7900823574473883b000a24fc5d54041808a09a463c8051008101568fd804c80a34f0463c404598f2006c01187091aba2394478917d10c24bf41298b548083006c01180051622357447388ed10521ee40ca933904d21c243658ba8807b00f4020834d007a01040028ba718f2006c1e7823706ae3572020c14b18f100f600d803d008231e400d85bd000a0f3c012802b046e2eac5ac8cc11aba239c4268f5926ca5242020cc791a5a31d201ec563004900ee36286cb073100e603181708037006c458402d91e22184473884d07d20f9c42f83c2803700145558adb00363574478860b0079006e00d8127005a2f341db8c78805b010401d8217005a01340128c79270600147788038808300ec10b8c7900820112023cbe101fe2f92022c02d009a00942d580051756477c2978b7321c23eba020c03b18f23bc401fc3b7179900ee01d8c79005a01340128005155a2a6401f8af10056477c9b08aed15760f74574403f805a0134012938315de1d4400d8279159100ee016804d004a31e49c185ab003633f401d8af115922bbc3a886cb0f3e0d1ca78403b800a006c012802d009a33f49c1803b16fe2ea45d5821714b900ee00d83b702023bc460c402d800a2aac0168a1515b61d242d08b8a805b0094818803b15d200b4577844b02fa0bea016c02d004a1e4ca79403b800a053c01d813d005a009400d8127042e40c463085971f2a0edc6b082a7179900b6016803d042e2b6a01ec01b020100b601285a71b7e00ec016858d076e00f43f9818f02be306201ec02d107606da01dc005172100e652e8ba8806b03d41d24031823205aa00dc3b30035)))) (q (q (ReplayFast.packedGroup 6 0x13402582690e123fe402084390156401426080110012323c6648c6a809742cc00a4027803a005400682692165006e00e802b004e006c02a403fa3f6007200dc01d0cae017444887790e92165400d8d5d11da1ee401f82690e123fe421c804101562ce4633923b18d5010600e80151c0e09f201fcd5d11ce20ec6e58014803700745eb800d00362c72013c0150736173c006d4b1001900760128d5d004e001401f80271aba239c41d8017181221344788861002a23948be801c804f0ecc01280170e9200545e880272426480c473884d1b0e06fc56f83cf046e0c9a013c027004a1e6c2c68957002a005c00290491eb100560028017172a012c002801521da03fc020865703862aaa020c00500810056002801500832e646ae88e522fa1d24012802b1ec62e6a00ac0150096001432b8aab004a3c9429691bd0056080409593ae802b005432b804b000a2aac29691fb237a0c841fa800c802b012c0028b991aba239c46080150082191c991805680970094002805917360be400280591736017c0118b0f0ac6012c19994d705621c24134840480bf005c0fe4059802e009401581fc807f005c0938b9507262b7a017c65d1bea033406e82cf0291007e2fd941b0b4a18fc77781f6803b02346e54015802a00fa00dc2690391005e02c8d5d11ce2304325801f00364b7413488af1f0210ac894801d009a09b4139864d005e1dec2dc884d107623c401286150102049c03180171c76044c9f14017802e0e4c42a405980363574473805f06fe213441d801f00b2397471d402f8036114c6ae88e71076372c134884d003e016400e801100be23b43dc85db15c63b340178ae113ca2b9202fc14b0d52017c00d8d5d11ce20ec478801f05be049c6e5826d00de018e305894680bf017c00f401d803e007402fc0630035007600e8d5d11ce20ec71d801a803b007c334801d004a06ac098801b06fe114c6ae88e522fa23b43dc88e70ab2340c01787492902397484680d50a724b741c08377112900760128cfd003d006e0028d5d11ce006c5cc88ed0f7200740178b9a803b0bfc00f401b803e006c0d4801b003e1de400e8093006f0294012401d8036090c0a5800508a6006c0ac801f1aba2394445917d0a860134008801d17060a24601401da42a326c2f08f71173d006e02f8005003a025c04c894129a6006a00ec0051736017c229801f06f23574472917d006e007455584c113b61ec42e840379aba02f447687b9006e02d455584c1029a135439c85071b6649fa05ec9e3155502be36180c080bf007c3bc814b00be029c057802480bf007c22983791aba23b43dc88e7115e1be400f8779013602dc1ea876905d61e7405e82691ea609c4181832b0dfe1c043628507035e116c7af88dd03ca078402f8122817b02dc1ea866f0ce6191c215810f24ee09c426b830711ba14ac14182e903460782050c3cf017101de2e88010803f052c0028127003e01dc6ae92df11e22e6c43092fc803f049c00280771aba239c472884d22fa007c5cd917f242a1d246818f630d8a2c4c5cc88a50cba004435e85bf21a9007e96e8d5d11e22184472917d11ce213441d8025003e02360da8c9b1eb23d6c9f1830f242a0f9c10580f50226243c3c185e1100219046f692750b1a40746fe8f9680ef009405e8126803f009400283d71aba23948be88e7107622bc080801f04de02340508077085619b438d88ab0709028600283d71aba239c472917d003e0404137808d0ef602940508393024d028654f8d2d15410236426801106d251141e2401f820209a400283d7028a357447687b911ce22bc33481051f0219b45cc86470ef202840818b9b023a130493f91bd038640143628ce90eca007c13186ff011a0cac6b59258820b040400283d71aba239c4608669085619ac0818b9915561dec052804082070f5c08e80778ef2127c8eb873900ee394a080c0051aba23948be88e7109a20ec4578f2d0cde1c6c1c18341173103ee12683e280eb1e6403a40f99c724f8a059c60705820a7405940db8a02036a030c061125224da07bca2f012228d2079d38318cd000e001820e81e3000c11240e780060902071c00304b1036e00185dc81ab000c1bd40c9800606c2061c0031e6102e600193f28167000c14d40af8006111a055c00313a902960018edc8147000ca4b40a18006512a04fc00328b5026e0019192812b000c44f408d80062092045c0032411022600181248103000c7c640778006468203ac0030f0d01c6001873e80cb3b3c83e81812011015e0068269000a013402b85a1276a0dac51e4057801a09a48598005007e2e6c5b7877111ca45f46fe825317320fb45cb400d80ca009c02b803f004a000c0079027046e1cac399867b1ab23d340648e251efe27bc46691db1d42003435340659c42009a02bc0271c42003c013803f0e123a846ae88e522fa015c2c6802503820b2c0384057800a00fc013870900ca0b54002803f004e1c240328d5d11ca45f447687b91d42003c37e850700ae01c67c78c1880cb2e6c5728bd71692299a02bc0030ef600943cd80050ed24c042f0821b0c8501065cd8b0f058e520a01fc0ff004f114c013804d20be07f490188e51086239c41d803f05be01045e89069024d010690188f110c22394421917d148624ac52791ff034a4c6c1f3830b07f900fe530920311e2) (q (ReplayFast.packedGroup 6 0xbc019802716de28e40af8217014a03441f48a5d0bea17dc42d88570fea211c8be819307420e7401fcf8f00f60dbc189807e804f0054004802f000a00cc09387930072154c0138a3d007a298c3ae91ed007e071c9c98a6103ba299201fc009145643b40488a60807b005420d8126804f00540178005006600e409382171de204f4002814f0aa6009c5e9808f0d9608e2013c009002a00140a787930aa61d748f68f991ac2356c31786370b5200867ce8d9908d6008421091c5004e01da019c015024e00cc5cd4039801200942ed8039076e00540938bcb14b63bc413a4039801200542d3875f0f26017402f81648067299c7788bd6805f0edc00440279b3211ac00f803300c5007600e8eed016a3bda011d153015a3c1200fc041063a02a401f401d815202ac89f4017944e09bc5214015802e0092004c025002e007c00280570046007404180150012008c137804a8047372c41d8859002a009c09392fd0095005600e804505d61de4002801500ae008c078836900121e7401c82691b963c4c41c8093187a1d9432e8291005e237478f8fb9032e022470a82c3015d00e601c8126803b009c00e8047003a012c01386c90062049a01dc07309a9009e0228026802b014c0da804506d2009c09380550eaa009430a803d07aa01d4045832b066e0234161803b003a00541a8809784161e7a046c3c3278e213c4268049108e21649fc877707d100ee17e803b0c01022e9b5946d016249b400e82c30716024a01ec04b026e0ccc96d803c80eb1d541ea82df1c76499441c820b22fa210c61e835104a653b201ec00904d202c401e406f80e619746a186c10d8a0b0c2b54045824e001400f80570ae2012c02280e9001209bc6e593c7107e20e4161808b114645f44bd866e808b03fc004826f07ee0114012406586ce1d54239406383ea06b201fd07122d6171c8b0403d8e12024a00dc343001d005e01f879b0142006c00b8f4d0a0e0ecc1e78237007a0ef43cd801d0652009c8d6852306c633c472380090912025c739403d877a0d6400f40178bc2006c00283bd00de1e6c01f83cf06b2028470b801d040e345403a8e47001200f400b868703f500f600e93630f1e4394046401b807a0d3c1ae83bd01321e6c0318231019a180c32082b5057e0fe405c816d00364ea435086610aee4bec03240cd877a007c3cd83cf01420ecc15f812d069e50341ae806302da08c41de809900360196045806480c70d241de80630a56034c01e83bd00c60d6c281825e80c7246400f403f877a007a01ec0cd007a195c4fb403d86ba0ef4031803d11a20d7419583bd0dfe009a01ec03d00de255201ec34f06ba0ef4002803f077a00f400f40cd877a0d3c002806f0199034e7a6801e819b024c004864900ae4b0c025406f800a03341de806e81a30c8c82540cd826a08dc1e781df252a00f2020cf0d19e63ab201fc0410ef207ec01f40c98d8a0cac860404d89160132060c48d009902f6247804c816b11dc02640ad88f60132055c47f009902a6242804c80f701ec02640a58b2e0132047c44b0099021e2dc855080231754008408189720042039c4c10021017e2fd801080bb151c008405989e6378a023c04700520022023c023003d00fe00e8b9b008e016401883b300b900c69c58717033500ae42c811f07d1007e01280870ef600ac0408073004e007c0048127007e0074047805f0062024a02fc087007e007402980051d1a0b0c0378670807f00fc00fc073004e00ac876801e807f01cc01386c9004a021c3bd802b0102014c0048127007e182c4638905273a1e2c2578753042a017a039c02518ca00ae0028025010e00ac01380c901b20f5a015c05300560024025826f010e01cc00e808f00aa0ecc20b812680e7012c01580091e32014e002805680570094043802b004e007c384865500e619dc0298f0b0cb2196c9c480a5095e00740458dee814b021c012802b004e007c9648655014a1c2403980ab260a1cbc16d867700a63c2c32c865b015217443e680ad019a285c31886330c560264a2c82a2815b24c4159930a80e700ac03940ab81be0392054c2151ffa175c0bc85d4814b195478590ed0cee1c2432c92c900a636642569463028602a40de40538bf6029200fc025010e014c21d8523270e007ca5882850ad1014e04386f9009a1964055919702d2018c11e87f10d1e041c02940ab815a19d40e18063047a0c2405540ad9c42018c11e80ad01573f7c002806e814b1dec2a38f650ec6038c2e840098012322a01dc009007502660048a68812f00240eb409380123242046c0091761022e0048bb6810f002450a406f8012526a031c00919a5017e0048c6c80bb00245c3405980122de202bc009173901560048bd8809700245a3404180122c5a01fc00915cd009e0048c96803b002464a401b86ba005200bc00916d21b245b3401580120342007c5d3002100369de8010801300740048d89009a00342d0801512b2002400e802301fe43b4002859b22fd0036004801d004603fc87680151162179c531808714c900260128d5d11ce20ec00e8015001224fc006400980120ecc0934009803a00ac004800f0caa005a007c3e5001e007400b812b25ea0aaca1794391daa11a404586f301a60a2a00bcea122fd002600e802b002a005c35487790cae224402e801b240623944458027007e) (ReplayFast.packedGroup 6 0x3a01dc367070601446c2935f0bca20e40f68331187a225408d855f079608841f985c51b0d00d61b3884f10a621341b087f7120a21648f8811523fe0fa408b83e680172114423883b109a216c20640018da61b2c3628001001603240918062801703fc04693c300b900061b386cb0dba1d4401a80690002002c05d94491b0a211c13b885b101e33dc1f340358d8a1b2c369803b006a03641b386db0dba1d4400391d327f21a0414a868502ae01542f081f3003e216442d883b02ce21cc1c291590a72045402482770b0a202c2c682dd19d601e41e68ff100f6103c026401f87d2007c1f3403b86ce1b4c36d86cb0dba1d44362803b0095015695e801f24a900ee07f8123145e25ac01d404b809601549e18a3512de00ea02ac9ff00762a12025ca8b141600ee00388de806b00d46538b4f2786328201ac0ff02462d2a010d3530d961b1463581231671007e0f58034800f1ef4423890510b61e341f4800707cd00761b388fd11fe241441d884710c20e1490393f8802b129c00e4003818a039402a80d5000a00bc00180a1002a049c08e80e90c5e053c01080f7003e365c4948d0b0096197405c869d0d461b1414980570076135420c808700e20d94027905d0465013e7ea804f1d25015e04a805b05e60a3a025c02f01ca000c09080a114f2005406a811d018a007c40b89291b2e049c074862f004203dc02b9079260a012c02d87c680970184025405781aa039400180a1018a047400a812701d218bc0108121056a042435086a3015a1e8439c865f01963a8a025c00505a20b5c025404f81563f2a025c14f215a22ac7df401f81aa039400180a1023a005409380e90c5e008433f801f003a0adc15f82bd19de436c7ab90bd17b643f2008d115225a02a4772400381ca0354012811d0c5e18dc001804f00ae012c0084057809e009400180e50c6e035408e8150809f009401780270006039431b80e901aa04746cc804f225a02d488f404f804e4452025c1cb09a5000e0128235045e039431b80d5023a031402a88170096000c7058154809727b404d80b700c234ba001c02f01ca015400181330129000e06a8025018a047407280051fee18dc31780e9005e012c00181e3095a135407082a90efe027c35187390fd9012e06a8025023a031449489ed01ca365c117922100961df416b83150165012e0e680d5004a031408e8929045e488401b80e50c6e205c6cb8235005e03a401c820b009e0ad402580e70289013e4949221000a27b47008ff701660a4c0cb802f000a017c04e805707d2216442b884d22fa4f8c5cc8b0926762c52001c0d5004a031408e89ed05ae08bc01780af01ca18dc40b88dd000a38044948d9701d218bc02a820b06fa013c3bf81d90006030c2568e7b0d3a020409581250c8e14ec002802f019a0fa4856885b163a4ddc587404f8266041a00fc12f009e007c00e40c58caa4c8c072802501d201ce32c813080af022c02e807300ae0d9c307405f804e28e4856865300bd025607e80950379008e324802304da09cc07a80c704de0d9c3aa80c500d6512482e88450d96059c19e92750c3616ec2ef40c581ea008c0f68367074a031412988090c3623f447f82271076211c27640c783da0d9c3aa84ef0bd63e3c47e88ff1076059c42391f127f205ec06388072989008e32483670eaa4d7c8ff86352096449495e826d04de09cc47e806b052e07ac07a883b23e2392c063880710660ed4113833d0a1a475200ec01d0045007e6cc8dc30023007c00841459b861a820a1c0e30c81039606a80e50283038c01240f781aa223a011c0232289028e7fb838f0145002607b8008827709940044015802a351a099c0150c3904c6a7c8008825f00540fb412d858a0022095c01504cd04a600a8e1a824f00546ad4125802a46a2091cebb0011048600a924e823f515c004411da702002208cd37f0011044e00a8bbe82234e0c004410fa7220022086d2170011042e7608008820f3f4c0044105802a091a081cd9b0011040600a83d681e716ac00440e98b4e0022072d1ed0011038e3c9800881bf1dcc00440dd8ec2002206cc75f001103563ae800881a7005461a40cf802a300a066c015024d032600a8c36817f005461540af802a0f82056c0150475028600a823e813300545274093802a2e0a048c0151709023600a8c3e8117005458c4089802a2daa03bc015177901d600a8bc280e700545854063802a2caa02fc0151451017600a8b3080af005459740558eea0022029c009206203ca025c0151db1011e00480bf14b900a600a80090f26049c5eb8029163a0d548bb4029802603c45ea80290025011600483b720622f2a009c013157101060098a18807b00243c9893c807300243c994c31ac2190a019d0310011006e00483b7280a530c00d4027802a0f6a009c025002a0024002802f0072154c09380272706004c019803d16de28e42e48b96807b002400a802f000a00e42a98027002600cc9c18127267a00f201fc0090b564e0c06785311c0900f601e8a628027002400a85ab27061e4c009852f21f1009e00a8009005e00e4093802701fe00fc0208a3d14c20b1413791f501921792020c015267a049a01fc015000a1d4c0938b6f1472057c10b80a501a20fa42fa85f710b6215c3fa8847207645f40c983a1073a023c01f4027802a001401c8753024e))) (q (ReplayFast.packedGroup 6 0x94294803320f2489c15f814f001e00546858929006e05cc436812d05be0402007c9ef1d710006008864900020024006838d001e04b401240118002002c0068a61001f003c0664001805e002c5e88009005e00343a88001002200946328045163a023c25f4011819a009404b810e801f00044b8400d804a003c0a7800d006628e401780090486004c0668e7b0a5203b483c8a5f0d8a00e415f8d9910da013c10593850465003e0198a39005e002407f824300263cd473d852901da41e492d80df057e009c67a8011013e036c66a8261001d004e0128009048603cc076400f8066005468586431252028c0b9886c801b3194004400b81fe002600c80cd001e001451c8013005e0024134801b026e28aa004c005005e003c00480cd004a00cc00c8013001628e40208e2106d2005c5158333272603e492889330b7e003200bca2703362912005ca39145a002c0178a3e801704dc9c982690015004e004802501c60212004c025019a004c002800f147215c400780051472004c00c8033001200bc00b801b882e289a004c3670eaa15c4004833325b649540588a6f003617bc0378a8080130024088852301e6011c518401b945e4e4c5414019801e299a009c041001f00140178019001e2f5c00991c9006a31aa009c019019a00747c791ff09de0d9c4f08845108e20ec426885b07060fa41f38213043a0c3484083a4801f006400780cd027204fc09e801f004a00cc010820b02f6061c1098189043a004c1b3801d26763e3c3aa93f923fe36140d286d109de211c43a885b07ce0ccc37d80c1017a00ec036855d081603ec38f4013806603340098bcb0ea6006c7b186c9006223f41408b1c8037004c0198bcb01c603345ea811f163a0ccc92883f70bc209bc00d86428043003c00c80cd004a00cc07183e914ba216c42e8857108e1ee48be8021000600b42f086430a0e008c8bb802880372f5400d8bd0805304f401d803d239200a2011cf632676008a01ec13d007600f48e48b1c807b43b4824811f190d00ee56c8c69023e2ce2016c78d23fe008e3a98bca80432f4c8e48c66803f009400c800f019a038c019811101e600fc00f8367003a094c31c8c66803f038c066898d17a6000452e82d3041605ec0c4814320261fe481f4019801e007c00c8023041600d4012811d0e8e0084066802d0d8a1e7a016c17f073635840018b970002009c80c4021803e0e6c0138019004a03cc011801f073600d46b0820b2026057c0108ba314ba014a011c0250232006600f802d02be00940198023073603442f78019004e405a016c02500662e3a011c0a5171d007e0178b6e801f003c017800516de00940198005005e003c00f8b9916e22e6c5c78f6311fe211ca80401f804a00bc0028027003e047c0a78fbe803f003c0538005003e003c0128b0f019a047401180dd04f62dba011c11d01e6044406e809316ea148c01e401f804a00bc00f81291f5600140198177001e00cc5b78935171d007e002802f001e03345b78b0f003e1d5413d833325e62e645cb80250d8a43f47da865d00662cb481b846b02150086002802f0112057c067401f96de4e4c587401b9bee195c03983448033038c00d82d2801f00d4007802f17ae2f2c3a986711c760b0c41c917d0f163d8c12986c517aa523c5e9400f819a47c441c8843004a00cc8e480250c2a47c441d88591072210c8be8c6b13864fe4075875523fe3e3c8ee8253001e05742f885bb0626094403f400fa3e220ec42c8839108645f49fc80eb23fe3e3c0ae84ef06260f9c01683e8801b1784006854a8017388453840078bc21d5442693e322ea065c2df86ab001e14e41e040018d8a001c0868001005e1b2c5eb4007800200bc3658bd7000a00bc369867f0d8a090c003800b1731001e01780010da62f54000802f0d8a090c00386db0dba19fc385870d00920cac1a582bf056a0c7c12783e71f5604141ec885903ce20ec0338fad01de0ec403c923d0f8201f41c4828d13e24002003c0010d961b14003802f000a022403a824301fe048c386807701160ae415a826f21561a148644007800e000436586c5005e043403a400780021b2c33f86c5005e044c03a824300921c2a000c005000e000436586c50122043400380010d9602443698b9904860e6c33f86c500171c2c3868049056a009c1274007806a00040028a39000e1b2c33f8043174600940af80a5011e038c068903b0bc217bc42d83e90416050c321801b00b240b2003c001000a1b2c362810d17350006066801900d6002c000864906ce1b6c36586dd0ea2001c9fc8055003e21640b3855f006a008200cc00106ce1b7406691d301d6019442288471076216c8ac83e7038a008a005d35300030e6c36986cb0cfe1b14000800b0192034c121870d0e160d2c15f82b5013200ec342801900920c7c127810514f2035c816404989e63d8423684230d7500ee00580010d8a1b2c064809904861c3415a82bf06961d441cd827f21b604d40828a7910d900d601980248033032400c81db017d002e00086cb0da603fc04686c51d6e0b0c0058839187a45d2005c08322b100060008367006a002c8e9403586ce1b6c36e87510d0200ec427884d06c2211c42c93f907d2392c01a403b8ea21b7436d800100d61a0401d917500920b8492a40498bc20d9c6c39081032e21640b394010a72) (q (ReplayFast.packedGroup 2 0xbc13793eb17aa2ff46c2400f819a00bc0068a6117a2010c4b840018002298c0018001190a0334006802f17a625c4362800f02462d041378d85004a057c0198c66801f03340008bd3190a00346478ea125b62d040a080f0800700240128003028214a4000803320f2444415f9481029e013a001c0030206) (ReplayFast.packedGroup 1 0x13000a002c000800300120034066800f004a002409d802f036a1854019801118ca2c74515896516862ce41b38971003a47fc003802a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38759 : (runProg 6 (evenMask 217) (s38759,get4 s38759 0) p38759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h42 h46 h52 h63 h64 h76 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3447,(R (R Z7225 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4682,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1650 92),Z5591,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2432,Z6504,Z2432,Z2432⟩⟩,⟨⟨(R Z164 u20 20),Z3691,(R (R Z7442 u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),(R Z4889 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,(R (R Z5771 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2626,Z6733,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z364 71),Z3884,Z7714,(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),Z5045,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2022 71),Z6012,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6873,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z551,Z4300,Z551,Z551⟩,⟨Z1296,Z5345,Z1296,Z1296⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨(R u126 Z3200 126),Z7057,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3519,Z7269,(R u65 Z23 65)⟩,⟨Z777,(R Z4746 u76 76),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5626,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2465 46),(R Z6592 u31 31),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,Z7480,(R Z269 u38 38)⟩,⟨Z943,Z4934,Z943,Z943⟩,⟨Z1859,Z5804,Z1859,Z1859⟩,⟨(R Z2662 u116 116),Z6759,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4010 u42 42) u76 76) u106 106),(R Z7782 u31 31),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2062,Z6060,Z2062,Z2062⟩,⟨(R u121 Z2949 121),Z6905,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z621,(R (R Z4432 u42 42) u106 106),Z621,Z621⟩,⟨(R (R Z1364 u28 28) u31 31),Z5383,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2262,Z6318,Z2262,Z2262⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R (R Z7290 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z808,(R Z4806 u76 76),Z808,Z808⟩,⟨(R u102 Z1757 102),Z5648,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2503 u110 110),Z6644,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z313 7),Z3803,Z7546,(R u7 Z313 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4963,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5832,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2770 u118 118),Z6801,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z457,Z4060,(R (R Z7806 u52 52) u116 116),Z457⟩,⟨(R Z1208 u20 20),(R (R Z5272 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2100 57),Z6138,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6955,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u46 Z661 46),Z4506,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u29 Z1464 29),Z5439,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u46 Z2302 46),(R Z6368 u31 31),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3351,(R Z7144 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R (R Z7368 u31 31) u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R (R Z5753 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z6690,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3841,(R (R Z7616 u52 52) u116 116),(R u71 Z332 71)⟩,⟨Z1077,(R (R Z5016 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,(R Z6852 u31 31),Z2852,Z2852⟩⟩,⟨⟨Z512,Z4205,(R (R Z7835 u52 52) u116 116),Z512⟩,⟨Z1228,Z5303,Z1228,Z1228⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z7023,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4577 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1604 u127 127),Z5482,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,Z6438,Z2401,Z2401⟩,⟨Z3412,Z7174,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7237,(R u1 Z7 1)⟩,⟨Z754,Z4702,Z754,Z754⟩,⟨Z1659,(R (R Z5611 u42 42) u106 106),Z1659,Z1659⟩,⟨(R Z2448 u127 127),Z6514,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3706,(R (R (R Z7459 u31 31) u52 52) u116 116),(R u84 Z186 84)⟩,⟨(R u84 Z905 84),(R Z4894 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R (R Z5776 u42 42) u106 106),Z1836,Z1836⟩,⟨(R Z2634 u52 52),Z6741,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3935 u42 42) u106 106),(R (R Z7728 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),Z5193,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R (R Z6022 u52 52) u116 116),Z2035,Z2035⟩,⟨Z2924,(R (R Z6879 u52 52) u116 116),Z2924,Z2924⟩⟩,⟨⟨Z559,(R (R Z4330 u42 42) u106 106),Z559,Z559⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5353 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2240,Z6284,Z2240,Z2240⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7066 u52 52) u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,Z7274,(R u65 Z27 65)⟩,⟨Z782,(R Z4771 u76 76),Z782,Z782⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R Z2479 u64 64),Z6602,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u102 Z286 102),Z3763,(R (R Z7488 u52 52) u116 116),(R u102 Z286 102)⟩,⟨(R u84 Z950 84),Z4940,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1868 u116 116),Z5812,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2719,Z6764,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),(R Z4022 u76 76),(R Z7786 u31 31),(R u65 Z424 65)⟩,⟨Z1177,Z5239,Z1177,Z1177⟩,⟨(R u102 Z2070 102),Z6076,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2953 121),Z6917,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z638,Z4462,Z638,Z638⟩,⟨(R u92 Z1373 92),Z5392,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2276,Z6328,Z2276,Z2276⟩,⟨Z3322,(R Z7109 u31 31),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,Z7296,(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4811 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R Z5666 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u57 Z2509 57),Z6654,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3821,(R (R Z7550 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u29 Z1041 29),Z4983,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u102 Z1951 102),Z5845,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2827 63),(R (R Z6816 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z483,(R (R Z4082 u42 42) u106 106),(R (R Z7815 u52 52) u116 116),Z483⟩,⟨(R u84 Z1213 84),Z5277,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2123 121),(R (R Z6162 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6978,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4558 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5446,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2332,(R (R Z6394 u52 52) u116 116),Z2332,Z2332⟩,⟨Z3357,Z7154,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,Z7379,(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R (R (R Z4866 u42 42) u76 76) u106 106),Z864,Z864⟩,⟨Z1808,(R (R Z5757 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2560,(R (R Z6702 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R Z7634 u31 31),(R u7 Z336 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5021,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5972,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨Z531,Z4221,(R (R Z7844 u52 52) u116 116),Z531⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5310,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2216,Z6218,Z2216,Z2216⟩,⟨Z3071,(R (R Z7032 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4583 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5488,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u63 Z2407 63),Z6446,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3422,Z7184,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7259 u31 31),(R u1 Z15 1)⟩,⟨Z762,Z4724,Z762,Z762⟩,⟨(R u1 Z1672 1),(R (R Z5615 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u127 127),(R (R Z6526 u52 52) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,Z7465,(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z4921,Z915,Z915⟩,⟨Z1845,(R (R Z5781 u42 42) u106 106),Z1845,Z1845⟩,⟨Z2652,Z6745,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z389 1),(R Z3974 u76 76),(R Z7771 u31 31),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5200,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u38 38),Z6044,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2928 u118 118),Z6885,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R Z570 u28 28),Z4341,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1325 92),(R (R Z5374 u42 42) u106 106),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2248,Z6294,Z2248,Z2248⟩,⟨(R u126 Z3301 126),Z7075,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7278,(R u65 Z31 65)⟩,⟨Z794,(R Z4779 u76 76),Z794,Z794⟩,⟨(R (R Z1734 u38 38) u42 42),Z5636,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2488,Z6620,Z2488,Z2488⟩⟩,⟨⟨Z290,Z3778,(R (R Z7510 u52 52) u116 116),Z290⟩,⟨(R u84 Z997 84),Z4947,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1893 u38 38),Z5820,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6786,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4034 u76 76),(R Z7791 u31 31),(R u65 Z431 65)⟩,⟨Z1196,Z5244,Z1196,Z1196⟩,⟨Z2074,(R (R Z6094 u52 52) u116 116),Z2074,Z2074⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4476 u42 42) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5413,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6342 u52 52) u116 116),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3326,(R Z7119 u31 31),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,Z7314,(R u65 Z63 65)⟩,⟨(R u1 Z825 1),(R Z4833 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1779,(R (R Z5670 u42 42) u106 106),Z1779,Z1779⟩,⟨(R u57 Z2521 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3827,(R (R Z7555 u52 52) u116 116),(R u71 Z324 71)⟩,⟨Z1056,Z4988,Z1056,Z1056⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5863,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u63 Z2834 63),(R Z6830 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4092,Z7824,(R (R Z490 u76 76) u106 106)⟩,⟨(R u84 Z1220 84),Z5283,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2131 u106 106),Z6180,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6990 u52 52) u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z684,(R (R Z4564 u42 42) u106 106),Z684,Z684⟩,⟨(R u126 Z1544 126),(R (R Z5467 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2342 u110 110),Z6408,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3375,Z7160,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3651,(R (R Z7390 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z883,(R Z4872 u76 76),Z883,Z883⟩,⟨Z1816,(R (R Z5762 u42 42) u106 106),Z1816,Z1816⟩,⟨(R (R Z2585 u54 54) u58 58),Z6715,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R (R (R Z7658 u31 31) u52 52) u116 116),(R u7 Z340 7)⟩,⟨Z1108,Z5033,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5988,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2874,Z6864,Z2874,Z2874⟩⟩,⟨⟨(R Z540 u76 76),Z4246,(R (R Z7851 u52 52) u116 116),(R Z540 u76 76)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5318,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2221,(R (R Z6228 u52 52) u116 116),Z2221,Z2221⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7042,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4602,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1638 92),Z5497,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u63 Z2415 63),Z6468,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R Z7264 u31 31),(R u65 Z19 65)⟩,⟨Z771,(R (R (R Z4741 u42 42) u76 76) u106 106),Z771,Z771⟩,⟨(R u65 Z1692 65),Z5621,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2456 46),(R Z6578 u31 31),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3749,Z7471,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z4929,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1851,Z5793,Z1851,Z1851⟩,⟨Z2658,(R Z6755 u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z401 1),(R Z3988 u76 76),(R Z7776 u31 31),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),Z5209,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2057 102),Z6052,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2945 57),Z6897,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u29 Z602 29),Z4359,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨Z1339,(R (R Z5378 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2252,Z6304,Z2252,Z2252⟩,⟨(R u126 Z3305 126),(R (R Z7080 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z35,Z3563,(R (R Z7285 u52 52) u116 116),Z35⟩,⟨Z804,(R (R (R Z4789 u42 42) u76 76) u106 106),Z804,Z804⟩,⟨(R u102 Z1744 102),Z5641,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2499,Z6632,Z2499,Z2499⟩⟩,⟨⟨Z294,Z3786,(R Z7533 u31 31),Z294⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4956 u42 42) u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u102 Z1899 102),Z5826,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,(R (R Z6791 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z443,Z4055,(R (R (R Z7796 u31 31) u52 52) u116 116),Z443⟩,⟨(R Z1203 u20 20),(R (R Z5268 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,Z4490,Z654,Z654⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5435,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2295,Z6352,Z2295,Z2295⟩,⟨Z3335,(R Z7139 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z7349,(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R Z4842 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5691,Z1790,Z1790⟩,⟨(R u121 Z2541 121),Z6680,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3832,(R Z7601 u31 31),(R u71 Z328 71)⟩,⟨(R Z1073 u93 93),(R (R Z5012 u42 42) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5954,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u63 Z2840 63),(R Z6848 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z496,Z4108,(R (R Z7830 u52 52) u116 116),Z496⟩,⟨Z1224,Z5289,Z1224,Z1224⟩,⟨Z2196,Z6192,Z2196,Z2196⟩,⟨(R u57 Z3033 57),(R (R Z7014 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z692,(R (R Z4569 u42 42) u106 106),Z692,Z692⟩,⟨(R Z1600 u93 93),(R (R Z5471 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6424,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,(R (R Z7168 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z152,Z3663,(R (R Z7421 u52 52) u116 116),Z152⟩,⟨(R u84 Z891 84),(R Z4881 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,(R (R Z5766 u42 42) u106 106),Z1820,Z1820⟩,⟨(R (R Z2608 u116 116) u118 118),Z6720,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R (R Z7683 u52 52) u116 116),(R u7 Z344 7)⟩,⟨Z1116,Z5038,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z6002,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6869,Z2878,Z2878⟩⟩,⟨⟨Z545,(R (R Z4275 u42 42) u106 106),Z545,Z545⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6244,Z2226,Z2226⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7049,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4660,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u92 Z1643 92),Z5506,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2423,(R (R Z6486 u52 52) u116 116),Z2423,Z2423⟩,⟨Z3441,Z7204,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7227,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4686,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u92 Z1651 92),(R (R Z5608 u42 42) u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2434,Z6506,Z2434,Z2434⟩⟩,⟨⟨(R Z165 u20 20),Z3696,(R Z7455 u31 31),(R Z165 u20 20)⟩,⟨(R u84 Z902 84),(R Z4890 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1829,(R (R Z5772 u42 42) u106 106),Z1829,Z1829⟩,⟨Z2629,Z6736,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z365 71),Z3885,(R (R Z7716 u52 52) u116 116),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),Z5048,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),Z6014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2912,Z6874,Z2912,Z2912⟩⟩,⟨⟨Z553,Z4306,Z553,Z553⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5347,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u126 Z3203 126),(R Z7059 u31 31),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3521,(R (R Z7270 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z778,(R Z4747 u76 76),Z778,Z778⟩,⟨(R u65 Z1701 65),Z5627,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2467 46),(R (R (R Z6594 u31 31) u52 52) u116 116),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z270 u38 38),Z3757,Z7483,(R Z270 u38 38)⟩,⟨(R u84 Z945 84),Z4935,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1862,Z5805,Z1862,Z1862⟩,⟨(R Z2663 u116 116),Z6760,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4011 u42 42) u76 76) u106 106),(R Z7783 u31 31),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5220,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2067 102),(R Z6066 u31 31),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2950 121),Z6906,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z626,Z4434,Z626,Z626⟩,⟨(R (R Z1366 u28 28) u31 31),Z5387,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2263 u42 42),Z6320,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R (R Z7292 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R Z809 u76 76),(R Z4807 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1762 u106 106),(R (R Z5663 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2504 u110 110),(R (R Z6646 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z316 7),Z3805,Z7547,(R u7 Z316 7)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨Z1911,Z5833,Z1911,Z1911⟩,⟨Z2771,Z6802,Z2771,Z2771⟩⟩,⟨⟨Z461,Z4061,Z7809,Z461⟩,⟨(R u84 Z1209 84),(R (R Z5273 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2102 57),Z6146,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6957 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,(R (R Z4553 u42 42) u106 106),Z663,Z663⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5440,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2304 46),Z6378,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z7371,Z87⟩,⟨(R u65 Z854 65),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R (R Z5754 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u121 Z2550 121),(R (R Z6694 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3854,(R (R Z7621 u52 52) u116 116),(R u71 Z333 71)⟩,⟨Z1079,(R (R Z5017 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5964,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2854,(R Z6853 u31 31),Z2854,Z2854⟩⟩,⟨⟨Z514,Z4206,Z7837,Z514⟩,⟨Z1232,Z5304,Z1232,Z1232⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z7024,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4579 u42 42) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5483,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,Z7241,(R u1 Z10 1)⟩,⟨Z758,Z4709,Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5612 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2449,Z6516,Z2449,Z2449⟩⟩,⟨⟨(R Z189 u76 76),Z3716,(R Z7460 u31 31),(R Z189 u76 76)⟩,⟨(R u84 Z906 84),(R Z4898 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1842 u52 52),(R (R Z5777 u42 42) u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2635 u52 52),Z6742,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3939,(R (R Z7730 u52 52) u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),Z5195,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R (R Z6024 u52 52) u116 116),Z2036,Z2036⟩,⟨(R (R Z2925 u116 116) u118 118),Z6880,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z561,(R (R Z4331 u42 42) u106 106),Z561,Z561⟩,⟨(R u92 Z1315 92),Z5356,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2241,(R (R Z6286 u52 52) u116 116),Z2241,Z2241⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7069,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,Z7275,(R u65 Z28 65)⟩,⟨Z783,(R (R (R Z4774 u42 42) u76 76) u106 106),Z783,Z783⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨Z2485,Z6612,Z2485,Z2485⟩⟩,⟨⟨Z287,Z3764,(R (R Z7499 u52 52) u116 116),Z287⟩,⟨(R u84 Z952 84),(R (R Z4942 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1869 u116 116),Z5817,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2732,Z6773,Z2732,Z2732⟩⟩,⟨⟨(R u65 Z427 65),(R Z4025 u76 76),(R Z7787 u31 31),(R u65 Z427 65)⟩,⟨Z1182,Z5241,Z1182,Z1182⟩,⟨(R u102 Z2071 102),Z6080,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2954 121),Z6918,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4473 u42 42) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1374 92),Z5394,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2285,Z6332,Z2285,Z2285⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z7298 u31 31),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4828 u42 42) u76 76) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z5667 u42 42) u106 106),Z1773,Z1773⟩,⟨(R u57 Z2512 57),Z6656,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z320 71),Z3823,Z7552,(R u71 Z320 71)⟩,⟨Z1046,Z4984,Z1046,Z1046⟩,⟨(R u102 Z1954 102),Z5848,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2830 63),Z6818,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4084 u42 42) u106 106),(R (R Z7817 u52 52) u116 116),(R Z487 u76 76)⟩,⟨(R u84 Z1215 84),Z5279,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2125 121),(R (R Z6164 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R (R Z6980 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,(R (R Z4561 u42 42) u106 106),Z680,Z680⟩,⟨(R u126 Z1539 126),(R (R Z5464 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,(R (R Z6396 u52 52) u116 116),Z2334,Z2334⟩,⟨Z3359,(R (R Z7156 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,Z7383,(R u7 (R u1 Z100 1) 7)⟩,⟨Z871,(R Z4868 u76 76),Z871,Z871⟩,⟨Z1813,(R (R Z5758 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2570,(R (R Z6704 u52 52) u116 116),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z337 7),Z3861,Z7639,(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5027,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,Z6858,Z2864,Z2864⟩⟩,⟨⟨Z532,Z4229,(R (R Z7846 u52 52) u116 116),Z532⟩,⟨(R u57 Z1244 57),Z5314,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7038,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4584 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5491,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2409 63),Z6450,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R Z7193 u31 31),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R Z7261 u31 31),(R u1 Z16 1)⟩,⟨Z764,(R Z4734 u76 76),Z764,Z764⟩,⟨(R u1 Z1674 1),Z5618,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2453 u127 127),(R (R Z6528 u52 52) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3726,(R (R Z7466 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4922,Z917,Z917⟩,⟨Z1846,(R (R Z5783 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2655,(R (R Z6746 u52 52) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),(R Z3976 u76 76),(R Z7772 u31 31),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),Z5203,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u38 38),Z6046,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6889,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R Z571 u28 28),Z4349,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u92 Z1326 92),(R (R Z5375 u42 42) u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2249,Z6296,Z2249,Z2249⟩,⟨(R u126 Z3302 126),Z7076,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7279,(R u65 Z32 65)⟩,⟨Z798,(R Z4780 u76 76),Z798,Z798⟩,⟨(R Z1736 u42 42),Z5638,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2489,(R (R Z6622 u52 52) u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u102 Z291 102),Z3780,(R Z7513 u31 31),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4949,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1894 u38 38),Z5821,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6787,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z436,(R Z4036 u76 76),(R (R (R Z7792 u31 31) u52 52) u116 116),Z436⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨Z2075,(R (R Z6096 u52 52) u116 116),Z2075,Z2075⟩,⟨(R u121 Z2958 121),Z6928,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4478,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5431,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6344 u52 52) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7316,(R u65 Z64 65)⟩,⟨(R u1 Z827 1),(R Z4834 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1782,Z5673,Z1782,Z1782⟩,⟨(R u57 Z2522 57),Z6672,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3828,Z7556,(R u71 Z325 71)⟩,⟨Z1062,Z4989,Z1062,Z1062⟩,⟨(R (R u102 Z1972 102) u110 110),Z5864,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 Z2836 63),Z6834,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z491 u106 106),Z4096,(R (R Z7825 u52 52) u116 116),(R Z491 u106 106)⟩,⟨(R u84 Z1221 84),Z5285,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7003 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z686,(R (R Z4565 u42 42) u106 106),Z686,Z686⟩,⟨(R u126 Z1545 126),(R (R Z5468 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2344 u110 110),(R Z6414 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3378,(R (R Z7161 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R (R Z7393 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R Z4874 u76 76),Z884,Z884⟩,⟨Z1817,(R (R Z5763 u42 42) u106 106),Z1817,Z1817⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6716,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R Z7659 u31 31),(R u7 Z341 7)⟩,⟨Z1110,Z5034,Z1110,Z1110⟩,⟨(R u71 Z2010 71),(R Z5994 u31 31),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2875 u127 127),Z6865,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4248,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5319,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2222,Z6232,Z2222,Z2222⟩,⟨(R u92 Z3107 92),(R Z7044 u31 31),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1639 92),Z5499,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u63 Z2417 63),Z6472,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3433,Z7199,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7265,(R u65 Z20 65)⟩,⟨Z774,(R Z4743 u76 76),Z774,Z774⟩,⟨(R u65 Z1694 65),Z5622,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2458 46),(R Z6580 u31 31),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3752,(R (R Z7472 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),Z4930,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1853,Z5794,Z1853,Z1853⟩,⟨Z2659,Z6756,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z402 1),(R Z3990 u76 76),(R Z7777 u31 31),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2058 102),Z6054,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2946 57),(R (R Z6899 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u29 Z605 29),Z4362,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1341,(R (R Z5379 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2259,Z6308,Z2259,Z2259⟩,⟨(R u126 Z3306 126),Z7083,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7287,(R u1 Z36 1)⟩,⟨(R Z805 u76 76),(R Z4797 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1750 102),Z5643,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2500,Z6636,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z303 7),Z3787,(R Z7535 u31 31),(R u7 Z303 7)⟩,⟨(R u84 Z1008 84),Z4958,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1900 102),Z5828,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2766 u118 118),Z6794,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z446,Z4056,Z7799,Z446⟩,⟨(R Z1204 u20 20),(R (R Z5269 u42 42) u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),Z6942,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4494,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5436,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u46 Z2296 46),Z6354,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3337,(R Z7140 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7351 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4859 u42 42) u76 76) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z5698,Z1791,Z1791⟩,⟨(R u121 Z2542 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R (R (R Z7603 u31 31) u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R Z1074 u93 93),(R (R Z5013 u42 42) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R u63 Z2842 63),(R Z6849 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z497,Z4113,(R (R Z7832 u52 52) u116 116),Z497⟩,⟨(R u84 Z1225 84),Z5293,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2198,(R Z6198 u31 31),Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z7018,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z695,(R (R Z4570 u42 42) u106 106),Z695,Z695⟩,⟨(R (R Z1601 u93 93) u127 127),Z5476,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6428,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3386,Z7169,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z159,Z3665,Z7430,Z159⟩,⟨(R u84 Z892 84),(R Z4884 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R (R Z5768 u42 42) u106 106),Z1822,Z1822⟩,⟨(R Z2611 u118 118),Z6725,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R Z7701 u31 31),(R u71 Z361 71)⟩,⟨Z1119,Z5039,Z1119,Z1119⟩,⟨(R u71 Z2018 71),Z6004,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6870,Z2888,Z2888⟩⟩,⟨⟨Z547,(R (R Z4276 u42 42) u106 106),Z547,Z547⟩,⟨(R u121 Z1277 121),Z5340,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6248,Z2228,Z2228⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7051 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4665,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1644 92),(R (R Z5588 u42 42) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2428,(R (R Z6488 u52 52) u116 116),Z2428,Z2428⟩,⟨Z3443,Z7208,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7231,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4695,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R (R Z5609 u42 42) u106 106),Z1652,Z1652⟩,⟨Z2438,Z6508,Z2438,Z2438⟩⟩,⟨⟨(R Z166 u20 20),Z3701,(R Z7456 u31 31),(R Z166 u20 20)⟩,⟨(R u84 Z903 84),(R Z4891 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R (R Z5774 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2632,(R Z6739 u31 31),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z366 71),Z3886,(R (R Z7721 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R Z1128 u118 118),Z5052,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2024,Z6016,Z2024,Z2024⟩,⟨Z2913,(R (R Z6876 u52 52) u116 116),Z2913,Z2913⟩⟩,⟨⟨Z555,Z4322,Z555,Z555⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5349,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨(R u126 Z3206 126),Z7062,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3522,Z7272,(R u65 Z25 65)⟩,⟨Z779,(R Z4749 u76 76),Z779,Z779⟩,⟨(R u65 Z1703 65),Z5628,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 Z2469 46),(R (R (R Z6596 u31 31) u52 52) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z271 u38 38),Z3758,(R (R Z7484 u52 52) u116 116),(R Z271 u38 38)⟩,⟨(R u84 Z947 84),Z4937,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1865 u116 116),Z5807,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2664 u116 116),Z6761,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4012 u42 42) u76 76) u106 106),(R Z7784 u31 31),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5235,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2068 102),(R Z6068 u31 31),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2951 121),Z6911,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,Z4436,Z629,Z629⟩,⟨(R u92 Z1370 92),Z5390,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2273,Z6322,Z2273,Z2273⟩,⟨Z3320,(R (R Z7105 u52 52) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,Z7293,(R u1 Z41 1)⟩,⟨(R Z810 u76 76),(R Z4809 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,(R (R Z5664 u42 42) u106 106),Z1765,Z1765⟩,⟨(R Z2506 u110 110),(R (R Z6648 u52 52) u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z317 7),Z3806,Z7548,(R u7 Z317 7)⟩,⟨(R u29 Z1025 29),(R (R Z4981 u42 42) u106 106),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1914,Z5835,Z1914,Z1914⟩,⟨Z2825,(R (R Z6804 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R Z462 u42 42),Z4064,(R (R Z7810 u52 52) u116 116),(R Z462 u42 42)⟩,⟨Z1210,(R (R Z5274 u42 42) u106 106),Z1210,Z1210⟩,⟨(R Z2105 u42 42),Z6150,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6973 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4554 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5441,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2308,Z6380,Z2308,Z2308⟩,⟨Z3353,Z7148,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7375 u52 52) u116 116),Z88⟩,⟨(R u65 Z856 65),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,(R (R Z5755 u42 42) u106 106),Z1802,Z1802⟩,⟨(R u121 Z2551 121),(R (R Z6696 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z3858,Z7627,Z334⟩,⟨Z1082,(R (R Z5018 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R (R (R Z6854 u31 31) u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z515,(R (R Z4213 u42 42) u106 106),(R (R Z7838 u52 52) u116 116),Z515⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R (R Z7025 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4581 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,Z5485,Z1606,Z1606⟩,⟨Z2403,(R (R Z6442 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3415,Z7181,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7244,(R u1 Z11 1)⟩,⟨Z759,Z4716,Z759,Z759⟩,⟨(R u1 Z1666 1),(R (R Z5613 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u127 127),Z6518,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨Z908,(R Z4899 u76 76),Z908,Z908⟩,⟨(R Z1843 u52 52),(R (R Z5779 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2637 u52 52),Z6743,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3947,(R Z7769 u31 31),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5196,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,Z6036,Z2038,Z2038⟩,⟨(R (R Z2926 u116 116) u118 118),(R (R Z6881 u52 52) u116 116),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z564,(R (R Z4332 u42 42) u106 106),Z564,Z564⟩,⟨(R u92 Z1316 92),Z5358,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2242,(R (R Z6288 u52 52) u116 116),Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7070,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R (R Z7276 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z787,(R Z4775 u76 76),Z787,Z787⟩,⟨Z1715,Z5633,Z1715,Z1715⟩,⟨Z2486,Z6614,Z2486,Z2486⟩⟩,⟨⟨(R u102 Z288 102),Z3775,(R Z7503 u31 31),(R u102 Z288 102)⟩,⟨Z958,Z4944,Z958,Z958⟩,⟨(R Z1870 u116 116),Z5818,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2735,(R (R Z6777 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),(R Z4028 u76 76),(R (R (R Z7789 u31 31) u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1184,Z5242,Z1184,Z1184⟩,⟨(R u102 Z2072 102),Z6084,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2955 121),Z6920,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z647,(R (R Z4474 u42 42) u106 106),Z647,Z647⟩,⟨(R u92 Z1377 92),Z5395,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2289 u106 106),Z6336,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3324,Z7114,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z7301,(R u1 Z45 1)⟩,⟨(R u1 Z821 1),(R Z4831 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1776,(R (R Z5668 u42 42) u106 106),Z1776,Z1776⟩,⟨(R u57 Z2515 57),Z6664,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3824,Z7553,(R u71 Z321 71)⟩,⟨Z1050,Z4986,Z1050,Z1050⟩,⟨(R u102 Z1957 102),Z5858,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2831,(R (R Z6827 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4086,Z7819,(R (R Z488 u76 76) u106 106)⟩,⟨Z1217,Z5281,Z1217,Z1217⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z6983 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z681,(R (R Z4562 u42 42) u106 106),Z681,Z681⟩,⟨(R u126 Z1541 126),(R (R Z5465 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6400,Z2336,Z2336⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,Z7384,(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,(R Z4869 u76 76),Z873,Z873⟩,⟨Z1814,(R (R Z5759 u42 42) u106 106),Z1814,Z1814⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6710 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R (R Z7641 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2872 u127 127),(R (R Z6861 u52 52) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z535,Z4232,(R (R Z7848 u52 52) u116 116),Z535⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5315,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7039,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4590,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1633 92),Z5492,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u63 Z2411 63),Z6452,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3427,Z7195,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7262 u31 31),(R u1 Z17 1)⟩,⟨Z769,(R Z4735 u76 76),Z769,Z769⟩,⟨(R u1 Z1677 1),Z5619,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2454,(R Z6572 u31 31),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3743,Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,(R (R Z4927 u42 42) u106 106),Z932,Z932⟩,⟨Z1848,(R (R Z5784 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2656,Z6749,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z396 1),(R Z3982 u76 76),(R (R (R Z7774 u31 31) u52 52) u116 116),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),Z5205,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,Z6048,Z2055,Z2055⟩,⟨(R u57 Z2939 57),(R Z6892 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4356,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1328 92),(R (R Z5376 u42 42) u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2250,Z6298,Z2250,Z2250⟩,⟨(R u126 Z3303 126),Z7078,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R (R Z7281 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z799,(R Z4781 u76 76),Z799,Z799⟩,⟨(R u102 Z1739 102),Z5639,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2497,(R (R Z6624 u52 52) u116 116),Z2497,Z2497⟩⟩,⟨⟨(R u102 Z292 102),Z3783,Z7518,(R u102 Z292 102)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4950,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1895 u38 38),Z5824,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6789,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R Z4038 u76 76),(R Z7793 u31 31),Z440⟩,⟨Z1198,(R (R Z5248 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2076,Z6100,Z2076,Z2076⟩,⟨(R u121 Z2959 121),Z6934,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z652,Z4482,Z652,Z652⟩,⟨(R u92 Z1427 92),(R (R Z5433 u42 42) u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2293 u76 76),Z6348,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3328,(R (R Z7126 u52 52) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7337,(R u65 Z65 65)⟩,⟨(R u1 Z828 1),(R Z4836 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,Z5675,Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z6674,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3829,Z7561,(R u71 Z326 71)⟩,⟨(R Z1070 u93 93),(R (R Z4992 u42 42) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5866,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2838,Z6835,Z2838,Z2838⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4100,Z7827,(R (R Z492 u76 76) u106 106)⟩,⟨Z1222,Z5287,Z1222,Z1222⟩,⟨Z2190,Z6184,Z2190,Z2190⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7005 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z689,(R (R Z4566 u42 42) u106 106),Z689,Z689⟩,⟨(R u126 Z1546 126),(R (R Z5469 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u110 110),(R Z6416 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,(R (R Z7165 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3660,Z7394,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z885 u20 20),(R Z4876 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,(R (R Z5764 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2596,Z6717,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R (R Z7671 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1113,Z5036,Z1113,Z1113⟩,⟨(R u71 Z2012 71),(R Z5996 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),Z6866,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4266,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),Z5322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6236,Z2223,Z2223⟩,⟨(R u92 Z3116 92),Z7046,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u71 Z733 71),Z4633,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z5500,Z1640,Z1640⟩,⟨(R u63 Z2418 63),Z6476,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3434,(R (R Z7200 u52 52) u116 116),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7266,(R u65 Z21 65)⟩,⟨Z775,(R Z4744 u76 76),Z775,Z775⟩,⟨(R u65 Z1695 65),Z5623,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6584 u31 31),Z2461,Z2461⟩⟩,⟨⟨Z247,Z3753,Z7475,Z247⟩,⟨(R Z941 u20 20),Z4932,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1855,Z5799,Z1855,Z1855⟩,⟨(R Z2660 u116 116),Z6757,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4002 u76 76),(R Z7778 u31 31),(R u1 Z404 1)⟩,⟨(R u71 Z1167 71),(R (R Z5212 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2059 102),Z6056,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u29 Z609 29),Z4422,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5380 u42 42) u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2260,(R Z6314 u31 31),Z2260,Z2260⟩,⟨(R Z3315 u127 127),Z7084,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R (R Z7288 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R Z806 u76 76),(R (R (R Z4803 u42 42) u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1751 102),Z5644,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2501 u110 110),Z6638,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R (R (R Z7537 u31 31) u52 52) u116 116),(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4959,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u102 Z1902 102),Z5829,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2767 u118 118),Z6795,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z452,Z4057,Z7800,Z452⟩,⟨(R Z1205 u20 20),(R (R Z5270 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2097 57),Z6118,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z6950 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4498,Z657,Z657⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5437,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2297 46),Z6358,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3339,(R Z7141 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R Z7364 u31 31),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,Z5699,Z1794,Z1794⟩,⟨(R u121 Z2544 121),(R (R Z6684 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3835,(R (R Z7610 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R Z1075 u93 93),(R (R Z5014 u42 42) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1981 7),Z5958,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2843 63),(R Z6850 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z499,Z4114,Z7833,Z499⟩,⟨(R u84 Z1226 84),Z5296,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2200,(R Z6200 u31 31),Z2200,Z2200⟩,⟨(R u121 Z3046 121),(R (R Z7020 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4571 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5479,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6430,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3388,(R (R Z7170 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3666,Z7433,(R Z162 u20 20)⟩,⟨(R u84 Z894 84),(R Z4885 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,(R (R Z5769 u42 42) u106 106),Z1823,Z1823⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6729 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R (R (R Z7703 u31 31) u52 52) u116 116),(R u71 Z362 71)⟩,⟨(R Z1124 u118 118),Z5040,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2019 71),Z6006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6871,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z548,Z4278,Z548,Z548⟩,⟨(R Z1282 u93 93),(R (R Z5342 u42 42) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2232,Z6252,Z2232,Z2232⟩,⟨(R u126 Z3195 126),Z7054,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4667,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,Z5589,Z1646,Z1646⟩,⟨Z2429,Z6492,Z2429,Z2429⟩,⟨Z3445,Z7209,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7232,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4699,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1656,(R (R Z5610 u42 42) u106 106),Z1656,Z1656⟩,⟨Z2440,Z6512,Z2440,Z2440⟩⟩,⟨⟨(R u84 Z183 84),Z3703,(R Z7457 u31 31),(R u84 Z183 84)⟩,⟨(R u84 Z904 84),(R Z4892 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,(R (R Z5775 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2633,Z6740,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z367 71),(R Z3895 u76 76),Z7727,(R u71 Z367 71)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨Z2914,Z6878,Z2914,Z2914⟩⟩,⟨⟨Z557,(R (R Z4329 u42 42) u106 106),Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5350,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,Z6276,Z2239,Z2239⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),Z7064,(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,Z7273,(R u65 Z26 65)⟩,⟨Z780,(R Z4769 u76 76),Z780,Z780⟩,⟨(R u65 Z1704 65),Z5629,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z6600 u31 31),Z2472,Z2472⟩⟩,⟨⟨(R Z272 u38 38),Z3762,Z7485,(R Z272 u38 38)⟩,⟨(R u84 Z948 84),Z4939,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1867 u116 116),Z5811,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2665,(R (R Z6762 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z422 65),(R Z4014 u76 76),(R (R (R Z7785 u31 31) u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5237 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2069 102),Z6074,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2952 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,Z4450,Z632,Z632⟩,⟨(R u92 Z1372 92),Z5391,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2274,Z6324,Z2274,Z2274⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7295,(R u1 Z42 1)⟩,⟨Z811,(R Z4810 u76 76),Z811,Z811⟩,⟨Z1770,(R (R Z5665 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2507,Z6652,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z318 71),Z3809,Z7549,(R u71 Z318 71)⟩,⟨(R u29 Z1032 29),Z4982,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨Z2826,Z6814,Z2826,Z2826⟩⟩,⟨⟨Z472,(R (R Z4081 u42 42) u106 106),(R (R Z7813 u52 52) u116 116),Z472⟩,⟨Z1212,(R (R Z5275 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u121 Z2121 121),Z6160,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4555 u42 42) u106 106),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R Z5444 u42 42) u106 106),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨Z2310,Z6392,Z2310,Z2310⟩,⟨Z3355,(R (R Z7150 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,Z7377,(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R (R (R Z4865 u42 42) u76 76) u106 106),Z859,Z859⟩,⟨Z1805,(R (R Z5756 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2556,Z6698,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R (R Z7628 u52 52) u116 116),(R u7 Z335 7)⟩,⟨Z1088,(R (R Z5019 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5970,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2858,(R Z6855 u31 31),Z2858,Z2858⟩⟩,⟨⟨Z519,(R (R Z4216 u42 42) u106 106),Z7839,Z519⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z6212,Z2213,Z2213⟩,⟨(R u121 Z3060 121),Z7031,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R (R Z4582 u42 42) u106 106),Z705,Z705⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5486,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u63 Z2404 63),(R (R Z6444 u52 52) u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R Z7258 u31 31),(R u1 Z13 1)⟩,⟨Z761,Z4722,Z761,Z761⟩,⟨(R u1 Z1668 1),(R (R Z5614 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2451 u127 127),Z6524,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,Z7463,(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z4901 u76 76),Z910,Z910⟩,⟨(R Z1844 u52 52),(R (R Z5780 u42 42) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2651,Z6744,Z2651,Z2651⟩⟩,⟨⟨Z387,Z3955,(R Z7770 u31 31),Z387⟩,⟨(R u7 Z1141 7),(R (R Z5198 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),Z6040,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z6883 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z569 u28 28),Z4334,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1317 92),(R (R Z5373 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2247,Z6292,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7073 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7277,(R u65 Z30 65)⟩,⟨Z788,(R Z4778 u76 76),Z788,Z788⟩,⟨Z1728,Z5634,Z1728,Z1728⟩,⟨Z2487,Z6616,Z2487,Z2487⟩⟩,⟨⟨(R u102 Z289 102),Z3776,Z7508,(R u102 Z289 102)⟩,⟨Z969,Z4945,Z969,Z969⟩,⟨Z1871,Z5819,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6784 u31 31),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4030 u76 76),(R Z7790 u31 31),(R u65 Z430 65)⟩,⟨Z1191,Z5243,Z1191,Z1191⟩,⟨Z2073,Z6092,Z2073,Z2073⟩,⟨(R u121 Z2956 121),(R Z6923 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4475 u42 42) u106 106),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1393,Z5409,Z1393,Z1393⟩,⟨(R (R Z2290 u76 76) u106 106),Z6340,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3325,(R (R Z7116 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7303,(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R Z4832 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,(R (R Z5669 u42 42) u106 106),Z1777,Z1777⟩,⟨(R u57 Z2518 57),(R (R Z6666 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3826,Z7554,(R u71 Z322 71)⟩,⟨Z1053,Z4987,Z1053,Z1053⟩,⟨(R u102 Z1963 102),Z5860,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2833 63),Z6828,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4088,(R (R Z7821 u52 52) u116 116),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1219 84),Z5282,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,(R (R Z4563 u42 42) u106 106),Z683,Z683⟩,⟨(R u126 Z1542 126),(R (R Z5466 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3373,Z7159,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3649,(R (R Z7386 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z4870 u76 76),Z882,Z882⟩,⟨Z1815,(R (R Z5761 u42 42) u106 106),Z1815,Z1815⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6712 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R Z7656 u31 31),(R u7 Z339 7)⟩,⟨Z1105,Z5031,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5984,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2873 u127 127),Z6863,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z538,Z4241,(R (R Z7849 u52 52) u116 116),Z538⟩,⟨(R u57 Z1250 57),(R (R Z5317 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2220,(R (R Z6226 u52 52) u116 116),Z2220,Z2220⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7041,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4594,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1637 92),Z5496,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u63 Z2413 63),(R Z6460 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,Z7196,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R (R Z7263 u31 31) u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z770,(R Z4738 u76 76),Z770,Z770⟩,⟨(R u65 Z1689 65),Z5620,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2455 46),(R Z6576 u31 31),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3747,Z7470,(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4928,Z935,Z935⟩,⟨Z1849,(R (R Z5786 u42 42) u106 106),Z1849,Z1849⟩,⟨Z2657,Z6753,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),(R Z3986 u76 76),(R Z7775 u31 31),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5206,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2056 u38 38),Z6050,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z599,Z4357,Z599,Z599⟩,⟨Z1331,(R (R Z5377 u42 42) u106 106),Z1331,Z1331⟩,⟨Z2251,Z6300,Z2251,Z2251⟩,⟨(R u126 Z3304 126),Z7079,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7284,(R u65 Z34 65)⟩,⟨Z800,(R Z4782 u76 76),Z800,Z800⟩,⟨Z1741,Z5640,Z1741,Z1741⟩,⟨Z2498,Z6628,Z2498,Z2498⟩⟩,⟨⟨(R u102 Z293 102),Z3784,(R (R Z7520 u52 52) u116 116),(R u102 Z293 102)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4954,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1897,Z5825,Z1897,Z1897⟩,⟨Z2758,Z6790,Z2758,Z2758⟩⟩,⟨⟨Z441,(R Z4042 u76 76),(R Z7795 u31 31),Z441⟩,⟨Z1202,Z5253,Z1202,Z1202⟩,⟨Z2081,Z6108,Z2081,Z2081⟩,⟨(R u121 Z2960 121),(R Z6937 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z653,Z4486,Z653,Z653⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5434,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6350,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3333,(R Z7137 u31 31),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,Z7339,(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4839 u42 42) u76 76) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5685,Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z6676,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R (R Z7562 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1072,Z4997,Z1072,Z1072⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5869,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u63 Z2839 63),(R (R Z6837 u52 52) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,Z4102,(R (R Z7828 u52 52) u116 116),Z493⟩,⟨Z1223,Z5288,Z1223,Z1223⟩,⟨Z2194,Z6188,Z2194,Z2194⟩,⟨(R u57 Z3032 57),(R (R (R Z7007 u31 31) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z690,(R (R Z4567 u42 42) u106 106),Z690,Z690⟩,⟨(R Z1547 u93 93),(R (R Z5470 u42 42) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2346 u110 110),Z6420,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,Z7167,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3661,Z7405,Z141⟩,⟨(R Z887 u20 20),(R Z4879 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R (R Z5765 u42 42) u106 106),Z1819,Z1819⟩,⟨(R (R Z2607 u116 116) u118 118),Z6719,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R (R Z7676 u52 52) u116 116),(R u7 Z343 7)⟩,⟨Z1114,Z5037,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z5998,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),(R (R Z6867 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4274 u42 42) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1271 121),Z5324,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z6240,Z2224,Z2224⟩,⟨(R Z3118 u116 116),Z7047,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4654,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,Z5504,Z1642,Z1642⟩,⟨(R u63 Z2420 63),Z6484,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3437,Z7203,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,Z7267,(R u65 Z22 65)⟩,⟨Z776,(R Z4745 u76 76),Z776,Z776⟩,⟨(R u65 Z1698 65),Z5625,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z6588 u31 31),Z2463,Z2463⟩⟩,⟨⟨Z268,Z3754,(R (R Z7477 u52 52) u116 116),Z268⟩,⟨(R Z942 u20 20),Z4933,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,Z5800,Z1857,Z1857⟩,⟨(R Z2661 u116 116),Z6758,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4009 u42 42) u76 76) u106 106),(R (R (R Z7780 u31 31) u52 52) u116 116),(R u1 Z405 1)⟩,⟨(R u71 Z1169 71),Z5215,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z6058,Z2061,Z2061⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6903,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u29 Z615 29),(R (R Z4430 u42 42) u106 106),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5382,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2261,(R Z6316 u31 31),Z2261,Z2261⟩,⟨Z3317,(R Z7086 u31 31),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,Z7289,(R u1 Z38 1)⟩,⟨(R Z807 u76 76),(R Z4804 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1754,Z5647,Z1754,Z1754⟩,⟨(R Z2502 u110 110),Z6642,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z306 7),Z3801,Z7540,(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4961,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u102 Z1903 102),Z5830,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2769 u118 118),Z6800,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z454,Z4059,(R (R Z7801 u52 52) u116 116),Z454⟩,⟨(R Z1207 u20 20),(R (R Z5271 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2099 57),(R Z6134 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2964 121),Z6953,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u46 Z659 46),Z4502,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5438,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R u46 Z2299 46),Z6360,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,(R (R (R Z7143 u31 31) u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R Z7366 u31 31),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,Z5702,Z1796,Z1796⟩,⟨(R u121 Z2547 121),Z6688,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3837,Z7614,(R u71 Z331 71)⟩,⟨Z1076,(R (R Z5015 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5960,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R Z6851 u31 31),Z2848,Z2848⟩⟩,⟨⟨Z503,Z4115,Z7834,Z503⟩,⟨(R u84 Z1227 84),Z5301,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2202,Z6202,Z2202,Z2202⟩,⟨(R u121 Z3047 121),Z7022,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4576 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5481,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6432,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3390,(R (R Z7172 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z163,Z3689,(R Z7435 u31 31),Z163⟩,⟨Z897,(R Z4887 u76 76),Z897,Z897⟩,⟨Z1825,(R (R Z5770 u42 42) u106 106),Z1825,Z1825⟩,⟨Z2613,Z6731,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R (R Z7710 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),Z5042,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),Z6008,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6872 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z550,Z4284,Z550,Z550⟩,⟨Z1288,Z5344,Z1288,Z1288⟩,⟨Z2233,(R Z6260 u31 31),Z2233,Z2233⟩,⟨(R u126 Z3199 126),Z7056,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4681,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1649 92),Z5590,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2431,(R Z6500 u31 31),Z2431,Z2431⟩,⟨Z3446,(R (R Z7213 u52 52) u116 116),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38759 ok38759)
