import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s31767 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 6778429485) (lf 1053947873035206720) (lf 6778429485) (lf 6778429485)) (node (lf 6107619411) (lf 1103492972534120516) (lf 6107619411) (lf 6107619411)) (node (lf 3416479) (lf 8560036929110215540756) (lf 3416479) (lf 3416479))) (node (node (lf 1400971) (lf 8486484144393913319452) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1130480481410842632) (lf 11879702699) (lf 11879702699)) (node (lf 1810651) (lf 8191029983444245594120) (lf 1810651) (lf 1810651)) (node (lf 3473723) (lf 7010483408616565243930) (lf 3473723) (lf 3473723))) (node (node (lf 1237015) (lf 128654404042796) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 1130512368053829652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8121032805) (lf 8560145008904202862600) (lf 8121032805) (lf 8121032805)) (node (lf 3359091) (lf 8781505954281794551846) (lf 3359091) (lf 3359091))) (node (node (lf 86322065875085) (lf 105565330604086) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543875) (lf 1130531060557086752) (lf 15369543875) (lf 15369543875)) (node (lf 1728691) (lf 7305658327697637818380) (lf 1728691) (lf 1728691)) (node (lf 425995) (lf 999917876880851032) (lf 425995) (lf 425995)))) (node (node (node (lf 1597573) (lf 774704902646890524) (lf 1597573) (lf 1597573)) (node (lf 860199) (lf 125351037157448) (lf 860199) (lf 860199)) (node (lf 102762974726246480931749908) (lf 1130531063375659082) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 647185) (lf 1035922479140732972) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 1130511267736879112) (lf 106114751783085) (lf 106114751783085)) (node (lf 6913040483) (lf 828750301493461000) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 7305766421785276301338) (lf 3342661) (lf 3342661))) (node (node (lf 12416458903) (lf 128649974464564) (lf 12416458903) (lf 12416458903)) (node (lf 864796144030826654) (lf 138001058545686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13355938164705535279146) (lf 8191327221019652587528) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3416479) (lf 7969786166841337839658) (lf 3416479) (lf 3416479))) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (node (lf 13356253318) (lf 1130525563401519142) (lf 13356253318) (lf 13356253318)) (node (lf 7986798679) (lf 909828289194442764) (lf 7986798679) (lf 7986798679)) (node (lf 105562444922938) (lf 8781695118660283990078) (lf 105562444922938) (lf 105562444922938)))) (node (node (node (lf 4630585349) (lf 8043600157037493141532) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 125358553464916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106603593) (lf 828739306377019400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 7231844335302459260950) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 1026915279751823404) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1103466580496564236) (lf 1499191) (lf 1499191)) (node (lf 107598678076773038304280644) (lf 7969741112153366380552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391829) (lf 7969786161343779700768) (lf 3391829) (lf 3391829))) (node (node (lf 972865490509791368) (lf 1026937269984591924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557171377) (lf 1130491477735243802) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927759) (lf 8191020978444014092300) (lf 7449927759) (lf 7449927759)) (node (lf 819740903416971292) (lf 1071957878195994672) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 12819095703) (lf 589882) (lf 12819095703) (lf 12819095703)) (node (lf 99135754527523827993837576) (lf 1130511270421233712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1121531563521933496) (lf 8191327223218675843084) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1035933476740448320))) (node (node (node (lf 581639) (lf 8486367050803601473564) (lf 581639) (lf 581639)) (node (lf 103365905588394) (lf 8634103167064992415834) (lf 103365905588394) (lf 103365905588394)) (node (lf 12765570287955625001034) (lf 7305577260705321746440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309867) (lf 891813891356016662) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 8043735273822407524396) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131407277777063) (lf 7969786148149640167432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 1117018059967332404) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 1130531060154433562) (lf 5570650179) (lf 5570650179)) (node (lf 679987) (lf 7969687071156861091852) (lf 679987) (lf 679987)) (node (lf 864785690750451723) (lf 909831590682116158) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 352291) (lf 1117012562409111610) (lf 352291) (lf 352291)) (node (lf 1663117) (lf 138003608961118) (lf 1663117) (lf 1663117)) (node (lf 7986733119) (lf 7453178241490100633620) (lf 7986733119) (lf 7986733119)) (lf 1138774)))) (node (node (node (node (lf 548871) (lf 16643981323) (lf 548871) (lf 548871)) (node (lf 6912663591) (lf 125357211287616) (lf 6912663591) (lf 6912663591)) (node (lf 14698586323) (lf 1130531062973005892) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 8560054943508725055508) (lf 3383707) (lf 3383707))) (node (node (lf 80999653353768227677749252) (lf 128653330300956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1130485978969063432) (lf 11745452199) (lf 11745452199)) (node (lf 1810589) (lf 6125012661583527231496) (lf 1810589) (lf 1810589)) (node (lf 3244351) (lf 7969714100451206758426) (lf 3244351) (lf 3244351))) (node (node (lf 10256777044238822162438) (lf 9150620983040286703660) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12684992669) (lf 1103509461987557396) (lf 12684992669) (lf 12684992669)) (node (lf 136904835916005) (lf 7969876220142187741192) (lf 136904835916005) (lf 136904835916005)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 9150449851752004452406) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 101166210785318) (lf 15369543813) (lf 15369543813)) (node (lf 958549) (lf 828755799320117260) (lf 958549) (lf 958549)) (node (lf 136348770959412) (lf 1071978769453793374) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1597575) (lf 94568469331996) (lf 1597575) (lf 1597575)) (node (lf 401417) (lf 1117012562409111624) (lf 401417) (lf 401417)) (node (lf 9003002018649834406084) (lf 1103509466550960216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 8560181044298291658772) (lf 3326223) (lf 3326223))) (node (node (lf 647199) (lf 7084369473998944649260) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 1130514566271811592) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 7453205256490795139080) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 8191246166121964421146) (lf 3260743) (lf 3260743))) (node (node (lf 14564139159) (lf 981890277923356724) (lf 14564139159) (lf 14564139159)) (node (lf 864796144030826654) (lf 1130511268676403222) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 129207851638955) (lf 5534689831825006821388) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539325) (lf 7453340383171314171946) (lf 3539325) (lf 3539325))) (node (node (lf 4228112411) (lf 8634112154473037873206) (lf 4228112411) (lf 4228112411)) (node (lf 126457193447558) (lf 138001058709546) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130743) (lf 8191210129628363997196) (lf 16712130743) (lf 16712130743)) (node (lf 1138746) (lf 8191327255104513048646) (lf 1138746) (lf 1138746)))) (node (node (node (lf 4630683653) (lf 8633895967397272535068) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981793255562) (lf 14630469718) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549287205854937160) (lf 7453115184498247565320) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326235) (lf 828753600967917590) (lf 3326235) (lf 3326235))) (node (node (lf 1543675923) (lf 864785692227010604) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 1130496974353940492) (lf 65425170161687) (lf 65425170161687)) (node (lf 134155788370116) (lf 6494019600652427411464) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 7453340377673756033056) (lf 3539285) (lf 3539285))) (node (node (lf 1269787) (lf 126450683002932) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 1130500273828397082) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943791) (lf 7010438364923710062604) (lf 16040943791) (lf 16040943791)) (node (lf 85770967367708) (lf 7305793455477668479024) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 1318945) (lf 136347495497786) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1130525564072607792) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056427) (lf 8781695091172493295628) (lf 2056427) (lf 2056427)) (lf 1105992))) (node (node (node (lf 1630343) (lf 1026906483658915868) (lf 1630343) (lf 1630343)) (node (lf 103365905588364) (lf 126459138850916) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410684874907) (lf 8781316786604770230280) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 7305766419586253045782) (lf 3309873) (lf 3309873))) (node (node (lf 46732801187861) (lf 8634031084182186917932) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1130488178797658132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870068535266394278) (lf 882806691161735176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 882806693175001126) (lf 3539301) (lf 3539301))) (node (node (lf 981871590588432522) (lf 954863182198292534) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1130496975696117792) (lf 14161584323) (lf 14161584323)) (node (lf 2007267) (lf 6272613637970259607564) (lf 2007267) (lf 2007267)) (node (lf 11543085063) (lf 1071961177267748926) (lf 11543085063) (lf 11543085063))) (node (node (lf 11476983971) (lf 16643981370) (lf 11476983971) (lf 11476983971)) (node (lf 1810573) (lf 1103489673596534846) (lf 1810573) (lf 1810573)) (node (lf 210014640521278) (lf 828750302298767380) (lf 210014640521278) (lf 210014640521278)) (lf 14630838362)))) (node (node (node (node (lf 286739) (lf 1117018061242564708) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 8486529200181396406336) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))) (node (node (lf 9887652997285959254020) (lf 8634112140179386712092) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 1103473177297993736) (lf 16040452263) (lf 16040452263)) (node (lf 6376087631) (lf 7231817306008113594376) (lf 6376087631) (lf 6376087631)) (node (lf 3375425) (lf 7453232287984164061210) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 12214255668) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 1103469879702585366) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 7969885227341442498568) (lf 1925227) (lf 1925227)) (node (lf 3449251) (lf 7969903258232626429990) (lf 3449251) (lf 3449251))) (node (node (lf 6936696433977169445004) (lf 116560447045686) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47833655337027) (lf 1103489671985922086) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253)) (node (lf 954863185621057590) (lf 8560172060188781084734) (lf 954863185621057590) (lf 954863185621057590)))) (node (node (node (lf 1335443) (lf 9150359765465805717532) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 16643981384) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1130534363923857512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277077) (lf 8781695095570539806740) (lf 3277077) (lf 3277077))) (node (node (lf 1433739) (lf 100067101294636) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 1103503963624030216) (lf 3691405331) (lf 3691405331)) (node (lf 15504007363) (lf 8781370829800298774536) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 6494001599448057430048) (lf 3490121) (lf 3490121))) (node (node (lf 12416360585) (lf 1053947873035026484) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028272) (lf 1103500666028621846) (lf 175926223028272) (lf 175926223028272)) (node (lf 1126029114627145898) (lf 6272559594774731063308) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3441023) (lf 8560199070791429079082) (lf 3441023) (lf 3441023))) (node (node (lf 6375858207) (lf 981890277923356730) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 1130514568553513002) (lf 57730333745223) (lf 57730333745223)) (node (lf 13872496543863466164312) (lf 7969876222341210996748) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 128649974464523) (lf 8781695132953935151192) (lf 128649974464523) (lf 128649974464523)))) (node (node (node (lf 13221568645) (lf 10469457948) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 15704342614) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794139) (lf 8781280757807751200776) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7969741119849947774998) (lf 3244321) (lf 3244321))) (node (node (lf 3422773267) (lf 8486367059599694495788) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 1130507969470382092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 61029942616103) (lf 7453250292487068925960) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277145) (lf 6494019617145101828134) (lf 3277145) (lf 3277145))) (node (node (lf 50031738740763) (lf 1035947767908483124) (lf 50031738740763) (lf 50031738740763)) (node (lf 869298094524989600) (lf 1103489671180615706) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040927409) (lf 6125012663782550487052) (lf 16040927409) (lf 16040927409)) (node (lf 1026906483658555399) (lf 8191246178216592326704) (lf 1026906483658555399) (lf 1026906483658555399))) (node (node (lf 1297071879269629968) (lf 119852807929914) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12175328519692063694858) (lf 134703329247300) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056413) (lf 8559964871516177481748) (lf 2056413) (lf 2056413)) (lf 136348770959432))) (node (node (node (lf 9195012228) (lf 954848888681562140) (lf 9195012228) (lf 9195012228)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 6272568599774962565128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 7453367393773962166294) (lf 3522869) (lf 3522869))) (node (node (lf 10537312403) (lf 1035922479141011500) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1103475377126588436) (lf 16711622839) (lf 16711622839)) (node (lf 9076870067985174806694) (lf 999900281473581064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 999900283486847014) (lf 3391851) (lf 3391851))) (node (node (lf 51129505521691) (lf 1026920777309962294) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 1103486373048336416) (lf 15235375299) (lf 15235375299)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651)) (node (lf 1053936880133685292) (lf 1044942878038360132) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 15235113123) (lf 954868679756546112) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1103500668712976446) (lf 6375989323) (lf 6375989323)) (node (lf 3219847) (lf 7453205263087864905748) (lf 3219847) (lf 3219847)) (lf 1035947770123173978)))) (node (node (node (node (lf 1106053) (lf 1117021359777448042) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1026937269984591944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51133264076821) (lf 1130534361642156102) (lf 51133264076821) (lf 51133264076821)) (node (lf 3244301) (lf 909828289731313684) (lf 3244301) (lf 3244301))) (node (node (lf 11611119757) (lf 954857684640104492) (lf 11611119757) (lf 11611119757)) (node (lf 4362477613) (lf 134702523547656) (lf 4362477613) (lf 4362477613)) (node (lf 14967062686) (lf 8191047997842755108872) (lf 14967062686) (lf 14967062686)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 10134659209) (lf 5771837492) (lf 10134659209) (lf 10134659209)) (node (lf 4228341815) (lf 1130496975025029142) (lf 4228341815) (lf 4228341815)) (node (lf 61030076801099) (lf 7969903241739952013320) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 8191327237512327004198) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1116992771199778870) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 909818392046288934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 7231916387398939181068) (lf 8121147447) (lf 8121147447)) (node (lf 1026920779927552054) (lf 8781541996272953114686) (lf 1026920779927552054) (lf 1026920779927552054)))) (node (node (node (lf 1089541) (lf 1053928081825628188) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 14227783764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641372183) (lf 5903588682303826657288) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 7231817313704694988822) (lf 3277079) (lf 3277079))) (node (node (lf 95668115947654) (lf 864785690750566444) (lf 95668115947654) (lf 95668115947654)) (node (lf 12282388627) (lf 1103512759717183496) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 7010510420318724866056) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 8560036935707285307424) (lf 3260747) (lf 3260747))) (node (node (lf 14563942537) (lf 125351037042740) (lf 14563942537) (lf 14563942537)) (node (lf 106115691421857) (lf 1130531059885998102) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 9060401163) (lf 909828291610361904) (lf 9060401163) (lf 9060401163))) (node (node (lf 14966595743) (lf 1053947873035026490) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 1130531061228175402) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905775456473) (lf 8560181039900245147660) (lf 136905775456473) (lf 136905775456473)) (lf 105558888153099))) (node (node (node (lf 1105927) (lf 7822284264148849655836) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1117021358502264918) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133398212635) (lf 6124985639985762959368) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 7231916392896497319958) (lf 3309863) (lf 3309863))) (node (node (lf 12013707411) (lf 11543314476) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1130514566540247052) (lf 105015777091735) (lf 105015777091735)) (node (lf 108203214782563847118798918) (lf 7010555456314998652936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178845) (lf 828759099599880230) (lf 3178845) (lf 3178845))) (node (node (lf 85232590957989897477251082) (lf 15435874356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570601027) (lf 1103500666297057306) (lf 5570601027) (lf 5570601027)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931)) (node (lf 1053928084040663068) (lf 8560262124484747264048) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 12953329821) (lf 14630469690) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 138002266783818) (lf 15772377291) (lf 15772377291)) (node (lf 1810621) (lf 828747003763834900) (lf 1810621) (lf 1810621)) (lf 1035944471588290644))) (node (node (node (lf 352267) (lf 981870486714236956) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 138000118751274) (lf 7449468971) (lf 7449468971)) (node (lf 6241869853) (lf 7231799291609604079624) (lf 6241869853) (lf 6241869853)) (node (lf 3522871) (lf 8560262110191096102934) (lf 3522871) (lf 3522871))) (node (node (lf 14295474325) (lf 8486484153190006341676) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 138001058529300) (lf 34638576050203) (lf 34638576050203)) (node (lf 66527500755017) (lf 7305766411889671651336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 7453340380972290916390) (lf 3285391) (lf 3285391))) (node (node (lf 10478164980977407000588) (lf 864791188845625398) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 1130514567882424352) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056403) (lf 6494001588452941152268) (lf 2056403) (lf 2056403)) (node (lf 9060401204) (lf 1044943977549987910) (lf 9060401204) (lf 9060401204))) (node (node (lf 6778429475) (lf 116561118134336) (lf 6778429475) (lf 6778429475)) (node (lf 7449862223) (lf 1130531062570352702) (lf 7449862223) (lf 7449862223)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391)) (lf 15301640199))))) (node (node (node (node (node (lf 286725) (lf 15704342539) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (node (lf 5839151171) (lf 1103500669115629636) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 8781397857995132813332) (lf 3449251) (lf 3449251))) (node (node (lf 1663115) (lf 8634058096983858167836) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1103463281693196296) (lf 11879702695) (lf 11879702695)) (node (lf 14832853149) (lf 8559964864919107715080) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 7231844337501482516506) (lf 3506491) (lf 3506491))) (node (node (lf 47832446984211) (lf 136350985551916) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414162721943142426) (lf 1130514567077117972) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7047258185) (lf 8781505937789120135176) (lf 7047258185) (lf 7047258185)) (node (lf 3391859) (lf 7453367402570055188518) (lf 3391859) (lf 3391859))) (node (node (lf 103914386186389) (lf 8412580088802280210486) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 1130534359092019232) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224480056518695862450) (lf 7453232280287582666764) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1138740) (lf 1044953873154637912) (lf 1138740) (lf 1138740)))) (node (node (node (lf 1138823) (lf 7822194192156302082076) (lf 1138823) (lf 1138823)) (node (lf 3288653833) (lf 14630469704) (lf 3288653833) (lf 3288653833)) (node (lf 102762974726248130400518164) (lf 1130534361910591562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244303) (lf 8560172037099036901396) (lf 3244303) (lf 3244303))) (node (node (lf 253963) (lf 1053936877918650412) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1103490769484300296) (lf 11879702701) (lf 11879702701)) (node (lf 7181475939) (lf 7010483398720960593928) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7453340374375221149722) (lf 3162439) (lf 3162439))) (node (node (lf 14563942551) (lf 105557948629044) (lf 14563942551) (lf 14563942551)) (node (lf 105565935550638) (lf 1103486372377247766) (lf 105565935550638) (lf 105565935550638)) (node (lf 13355929156955920744490) (lf 8560262102494514708488) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441021) (lf 855785095679164458) (lf 3441021) (lf 3441021))) (node (node (lf 4228128799) (lf 128655075131446) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 1130531060959739942) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798647) (lf 1044936278015803404) (lf 7986798647) (lf 7986798647)) (node (lf 9060401210) (lf 7969885260326791331908) (lf 9060401210) (lf 9060401210)))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 126458065109076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882133) (lf 7010393326728413020168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7453205264187376533526) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 1035922479140782124) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 1130488178260787212) (lf 34638307680279) (lf 34638307680279)) (node (lf 128108474425541) (lf 8191102041038283653128) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424597) (lf 909828290536620064) (lf 3424597) (lf 3424597))) (node (node (lf 972878685320429716) (lf 1035944469373550644) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557171361) (lf 1103473178505953306) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449927727) (lf 8559955859918876213260) (lf 7449927727) (lf 7449927727)) (node (lf 85771235573788) (lf 7453340386469849055280) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 14966579351) (lf 125351037042746) (lf 14966579351) (lf 14966579351)) (node (lf 12101532535098123534344) (lf 1130512369932877872) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1121531563521802424) (lf 8560262104693537964044) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1053947873035026443))) (node (node (node (lf 1122439) (lf 8633941003393546321948) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 9150612001129799385178) (lf 96768634470540) (lf 96768634470540)) (node (lf 12765570287955625000986) (lf 7453151213295266594824) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326251) (lf 909828289865531414) (lf 3326251) (lf 3326251))) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1130534357749841932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108608413863) (lf 8560081958509419560968) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 7969786164642314584102) (lf 3391845) (lf 3391845))) (node (node (lf 8043492070650799079562) (lf 1117021358502264884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644392003) (lf 1130534358689366042) (lf 6644392003) (lf 6644392003)) (node (lf 13651122103079349665842) (lf 8191048000041778364428) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94563771711499) (lf 972881985465417790) (lf 94563771711499) (lf 94563771711499))) (node (node (lf 2886000675) (lf 15301640250) (lf 2886000675) (lf 2886000675)) (node (lf 13624713357) (lf 134705745166440) (lf 13624713357) (lf 13624713357)) (node (lf 7449862207) (lf 7969687075554907602964) (lf 7449862207) (lf 7449862207)) (lf 126452897726550)))) (node (node (node (node (lf 155659) (lf 16644137080) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 126456722931776) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295916739) (lf 1103512763743715396) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 828759098391920660) (lf 3178761) (lf 3178761))) (node (node (lf 9887580933094851559428) (lf 136349911810076) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 1130488177992351752) (lf 12819226795) (lf 12819226795)) (node (lf 1826911) (lf 6272586614173472079880) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 6272640667264605274138) (lf 3277119) (lf 3277119))) (node (node (lf 10256777044239291965446) (lf 9150638997438796218412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565801250972) (lf 1130534358286712852) (lf 105565801250972) (lf 105565801250972)) (node (lf 16712016103) (lf 8191237149027105013768) (lf 16712016103) (lf 16712016103)) (node (lf 3375481) (lf 7969885243834116915238) (lf 3375481) (lf 3375481))) (node (node (lf 103914654638221) (lf 981884780365283382) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 134702523793446) (lf 125908377182341) (lf 125908377182341)) (node (lf 958517) (lf 7010528436916257636364) (lf 958517) (lf 958517)) (node (lf 100059450884107) (lf 1071984267011932264) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 1204363) (lf 8412490002516081475612) (lf 1204363) (lf 1204363)) (node (lf 860209) (lf 15301640264) (lf 860209) (lf 860209)) (node (lf 9003002018649834406036) (lf 1130534362850115672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773))) (node (node (lf 647215) (lf 819749695013699628) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 972852294155173896) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 7969714090555602108424) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 8191264180520473935898) (lf 3342663) (lf 3342663))) (node (node (lf 10805747849) (lf 12885426228) (lf 10805747849) (lf 10805747849)) (node (lf 105015575691422) (lf 1103490770423824406) (lf 105015575691422) (lf 105015575691422)) (node (lf 1126030764498763978) (lf 5682263784414951669772) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3359103) (lf 7969876238833885413418) (lf 3359103) (lf 3359103))) (node (node (lf 6375596059) (lf 105557948629050) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1130507971483648042) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781943) (lf 8560145011103226118156) (lf 16577781943) (lf 16577781943)) (node (lf 125353654517818) (lf 8560262136579375169606) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 565253) (lf 864776894657544220) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 1053962166686400598) (lf 1417261) (lf 1417261)) (node (lf 1549304248486510664) (lf 7969624018563054534664) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3490077) (lf 7231871356900223533078) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 8043645201829859950636) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 1130500272888872972) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155989721284) (lf 828755799051681800) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359063) (lf 8560181050895361425440) (lf 3359063) (lf 3359063))) (node (node (lf 32437539397651) (lf 128649974693940) (lf 32437539397651) (lf 32437539397651)) (node (lf 869299194305118368) (lf 134702523695130) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911023) (lf 7231799293808627335180) (lf 16040911023) (lf 16040911023)) (node (lf 981870490002604060) (lf 7453367408067613327408) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 35736342749213) (lf 14227767354) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979607107) (lf 1130531061630828592) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056411) (lf 5682272796012252938260) (lf 2056411) (lf 2056411)) (lf 1138760))) (node (node (node (lf 1122313) (lf 1035913683047874588) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675210) (lf 5682272789415183171592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 7969849206241004863510) (lf 3375413) (lf 3375413))) (node (node (lf 10182836931262867980292) (lf 9150539918246993887276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 1130491477332590612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8781695141208057757862) (lf 891813890416492552) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424615) (lf 891813892429758502) (lf 3424615) (lf 3424615))) (node (node (lf 1286173) (lf 100061329965110) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1130500274231050272) (lf 13624729795) (lf 13624729795)) (node (lf 2007251) (lf 828750301761896460) (lf 2007251) (lf 2007251)) (node (lf 11543085067) (lf 891820490707484740) (lf 11543085067) (lf 11543085067))) (node (node (lf 12013854883) (lf 1053967664244621370) (lf 12013854883) (lf 12013854883)) (node (lf 14832672909) (lf 1130511271360757822) (lf 14832672909) (lf 14832672909)) (node (lf 3162371) (lf 7010483405318030360596) (lf 3162371) (lf 3162371)) (lf 14630469643)))) (node (node (node (node (lf 548883) (lf 1053968765970890854) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 8634103152771341254720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 1130525565549002822) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 8560081965106489327636) (lf 3326217) (lf 3326217))) (node (node (lf 95118293049477) (lf 819749693805723692) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1130494775062216712) (lf 16040583343) (lf 16040583343)) (node (lf 12913148743045081579550) (lf 7305604282303086018568) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408193) (lf 8191102050933888303130) (lf 3408193) (lf 3408193))) (node (node (lf 12282224791) (lf 1026920777309929524) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 1130491477466808342) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030211084363) (lf 8191246156226359771144) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473785) (lf 8191264187117543702566) (lf 3473785) (lf 3473785))) (node (node (lf 8117288054694580748428) (lf 981884780365398070) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 1130511269750145062) (lf 47834058006599) (lf 47834058006599)) (node (lf 991351) (lf 8191120057635816423436) (lf 991351) (lf 991351)) (node (lf 100064618528822) (lf 7969885257028256448574) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1597587) (lf 85766739230748) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1035953265466703944) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 5460866824533992112136) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 5903651740395191353366) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 8412535047308448284716) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 1130525561388253192) (lf 3959840803) (lf 3959840803)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 828753601639006240) (lf 3162443) (lf 3162443))) (node (node (lf 14563844233) (lf 116553870278708) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028256) (lf 1103503964563554326) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315742821) (lf 6493920523659648335884) (lf 7315742821) (lf 7315742821)) (node (lf 3539327) (lf 855785096081817648) (lf 3539327) (lf 3539327))) (node (node (lf 10805829787) (lf 12885426234) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 1103500667370799146) (lf 48933166964745) (lf 48933166964745)) (node (lf 1693419988264583272) (lf 8560172032700990390284) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 128652189450298))) (node (node (node (lf 10000375941) (lf 1026906483658801180) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 16643981398) (lf 3020251149) (lf 3020251149)) (node (lf 52233044189211) (lf 5534689829625983565832) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277089) (lf 8191102048734865047574) (lf 3277089) (lf 3277089))) (node (node (lf 5570256915) (lf 8633941012189639344172) (lf 5570256915) (lf 5570256915)) (node (lf 11437512780695877238806) (lf 1103489670241091596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 57731273252903) (lf 7969759126551875895304) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 828755801064947750) (lf 3359067) (lf 3359067))) (node (node (lf 50031738707987) (lf 1053962166686400564) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 1958065) (lf 6272586616372495335436) (lf 1958065) (lf 1958065)) (node (lf 1026906486007955484) (lf 8560181059691454447664) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 10805829789) (lf 704570) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 134703463465030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 6125012668180596998164) (lf 2056381) (lf 2056381)) (lf 116557292945492))) (node (node (node (lf 1138699) (lf 8043735265026314502172) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 9150621013826612281444) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 6493929528659879837704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 8560172038198548529174) (lf 3359031) (lf 3359031))) (node (node (lf 14295408787) (lf 1116987273641639980) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 1130496974890811412) (lf 16711688377) (lf 16711688377)) (node (lf 1908841) (lf 1044936277747367944) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 1044936279760633894) (lf 3441003) (lf 3441003))) (node (node (lf 15944730714125) (lf 1035927976698921014) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 7453205258689818394636) (lf 2023635) (lf 2023635)) (node (lf 1116987274648551468) (lf 1071964475802632260) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1017911383730471075) (lf 12885491776) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 7449731147) (lf 1130522266477199422) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907)) (lf 1035947770391609434)))) (node (node (node (node (lf 1138821) (lf 774704901304713244) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1053958868151468104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 1103500669518282826) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 1044936278552674324) (lf 3260685) (lf 3260685))) (node (node (lf 774704907278172292) (lf 981879282806980652) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288702993) (lf 138001058430984) (lf 3288702993) (lf 3288702993)) (node (lf 1826974) (lf 6125039683181291503624) (lf 1826974) (lf 1826974)) (node (lf 3178821) (lf 7453277323980437848090) (lf 3178821) (lf 3178821))) (node (node (lf 12416376981) (lf 119852807700532) (lf 12416376981) (lf 12416376981)) (node (lf 96111964126363120197550110) (lf 1103478675795738646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 8191264170624869285896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 8560262118987189125158) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 119858981978166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 1103492970520854566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974951) (lf 7305703363693911605260) (lf 974951) (lf 974951)) (node (lf 1035927979182309430) (lf 8191327250706466537534) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 872488965) (lf 819740897981153308) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1026937269984608340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511432038939215151174) (lf 6124949611188743929864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 7305604289999667413014) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 954857684640153644) (lf 1140957193) (lf 1140957193)) (node (lf 100067571941522) (lf 1130534357481406472) (lf 100067571941522) (lf 100067571941522)) (node (lf 6778806341) (lf 7231871349203642138632) (lf 6778806341) (lf 6778806341)) (node (lf 3293515) (lf 7453250305681208459296) (lf 3293515) (lf 3293515))) (node (node (lf 14564139169) (lf 136347495497780) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 1103512760656707606) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551)) (node (lf 774704907143184412) (lf 972878686393663536) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10671579287) (lf 1116998268757737530) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1130534359763107882) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775325369) (lf 8781541968785162420236) (lf 136905775325369) (lf 136905775325369)) (lf 12886007872))) (node (node (node (lf 73735) (lf 864776896133988380) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 125358956118106) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909905947) (lf 6493920521460625080328) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 1035922479140896812) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1103500665357533196) (lf 101717107859607) (lf 101717107859607)) (node (lf 108203214782563847118798886) (lf 7231916385199915925512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 7010555472807673069606) (lf 3211615) (lf 3211615))) (node (node (lf 85232590957989897410068490) (lf 15704342580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1130522264061280282) (lf 5033746499) (lf 5033746499)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899)) (node (lf 1116978478555529244) (lf 8781623053369664536624) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 105563922088092) (lf 1026940568519524410) (lf 105563922088092) (lf 105563922088092)) (node (lf 1053962173196812426) (lf 134704671424600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 137455329837244) (lf 7010456383720266088468) (lf 137455329837244) (lf 137455329837244)) (lf 119855827861590))) (node (node (node (lf 614411) (lf 10469687324) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 138003608412254) (lf 4228243495) (lf 4228243495)) (node (lf 6241820701) (lf 7305586267904576503816) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 6125039693076896153626) (lf 3359035) (lf 3359035))) (node (node (lf 14295408773) (lf 8634058105779951190060) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 1103486372243030036) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032807) (lf 7453340364479616499720) (lf 8121032807) (lf 8121032807)) (node (lf 3309935) (lf 7969849215037097885734) (lf 3309935) (lf 3309935))) (node (node (lf 88521223397525) (lf 7822284278442500816950) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868501719538221060) (lf 1103500666699710496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056371) (lf 828753600296828940) (lf 2056371) (lf 2056371)) (node (lf 119856096297012) (lf 1071965575314260038) (lf 119856096297012) (lf 119856096297012))) (node (node (lf 434221) (lf 8486457142587358347328) (lf 434221) (lf 434221)) (node (lf 1728595) (lf 1130534361105285182) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443)) (lf 15301927012))))) (node (node (node (node (node (lf 548869) (lf 15704612970) (lf 548869) (lf 548869)) (node (lf 3691307043) (lf 8634058116775067467840) (lf 3691307043) (lf 3691307043)) (node (lf 5839151123) (lf 1130525565414785092) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 6494019607249497178132) (lf 3514795) (lf 3514795))) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1130484879457419272) (lf 12819243183) (lf 12819243183)) (node (lf 1810645) (lf 8781325793804024987656) (lf 1810645) (lf 1810645)) (node (lf 3522875) (lf 7305631313796454940698) (lf 3522875) (lf 3522875))) (node (node (lf 10256632915856606773254) (lf 8486529189186280128556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 1103500665894404116) (lf 12953559213) (lf 12953559213)) (node (lf 8121032777) (lf 7305793433487435923464) (lf 8121032777) (lf 8121032777)) (node (lf 3473779) (lf 8560172046994641551398) (lf 3473779) (lf 3473779))) (node (node (lf 103914386186381) (lf 8486367065097252634678) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674949) (lf 1130496976098770982) (lf 15369674949) (lf 15369674949)) (node (lf 991349) (lf 8191102043237306908684) (lf 991349) (lf 991349)) (node (lf 125353654517812) (lf 1071975470918910040) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 1204359) (lf 774704903586414620) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 1035947767908483144) (lf 7046832167) (lf 7046832167)) (node (lf 119311307530437) (lf 1103503968992739416) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 7453376399873705295892) (lf 3260687) (lf 3260687))) (node (node (lf 385035) (lf 1116987273641361452) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 1130512367248523272) (lf 12953460909) (lf 12953460909)) (node (lf 7181492323) (lf 7231844327605877866504) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 8191210137324945391642) (lf 3211591) (lf 3211591))) (node (node (lf 12416376969) (lf 954868679756480564) (lf 12416376969) (lf 12416376969)) (node (lf 105565935550622) (lf 1130507970141470742) (lf 105565935550622) (lf 105565935550622)) (node (lf 13355938164155175485482) (lf 8781623031379431981064) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473789) (lf 909828291207708714) (lf 3473789) (lf 3473789))) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 1130534359494672422) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986667575) (lf 7305766414088694906892) (lf 7986667575) (lf 7986667575)) (node (lf 5771837451) (lf 8781695121958818873412) (lf 5771837451) (lf 5771837451)))) (node (node (node (lf 106501) (lf 8412535038512355262492) (lf 106501) (lf 106501)) (node (lf 1053937981860438154) (lf 128657088397396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66526426882121) (lf 7231754255613330292744) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 8560009908611962896406) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 1053936877918699564) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1130491476795719692) (lf 30239992635415) (lf 30239992635415)) (node (lf 1099005867797004484) (lf 8560036922513145774088) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3473749) (lf 972878685319921696) (lf 3473749) (lf 3473749))) (node (node (lf 972878685320429704) (lf 1117009263874179124) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557105825) (lf 1130494776270176282) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503516619794991923246) (lf 8781316788803793485836) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235688476) (lf 7969849220534656024624) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 14966841503) (lf 126450682888250) (lf 14966841503) (lf 14966841503)) (node (lf 12101532535098123517960) (lf 1130514568956166192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9187586568371679461560) (lf 8781623033578455236620) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116998270033264704))) (node (node (node (lf 1237127) (lf 954848888547246108) (lf 1237127) (lf 1237127)) (node (lf 846773498580123788) (lf 8634112174264247173210) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12765561280206010400794) (lf 8191020976244990836744) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178801) (lf 999900282413105174) (lf 3178801) (lf 3178801))) (node (node (lf 1220629) (lf 8412670155297269645356) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1103464382010146836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407143297191) (lf 8781442887394336833544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 8560081975002093977638) (lf 3424613) (lf 3424613))) (node (node (lf 981871590655615114) (lf 864791188308705334) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356277955) (lf 1103473178908606496) (lf 13356277955) (lf 13356277955)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669)) (node (lf 981879282806915079) (lf 999903583229689918) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 3422904355) (lf 15435874362) (lf 3422904355) (lf 3422904355)) (node (lf 1810629) (lf 138004280049768) (lf 1810629) (lf 1810629)) (node (lf 210014640652382) (lf 6272613642368306118676) (lf 210014640652382) (lf 210014640652382)) (lf 126450683002891)))) (node (node (node (node (lf 286731) (lf 1035953267681312868) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 128655746220096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916691) (lf 1130534361507938372) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 7231916391796985692180) (lf 3211529) (lf 3211529))) (node (node (lf 9887652990688889487364) (lf 8486529180390187106332) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1103469878763061256) (lf 16040452267) (lf 16040452267)) (node (lf 52232909938767) (lf 828747002958528520) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309887) (lf 828753601236353050) (lf 3309887) (lf 3309887))) (node (node (lf 84023517546408279781031942) (lf 100059450884148) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1103466581167652886) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 8781532959386884407304) (lf 16712016101) (lf 16712016101)) (node (lf 3408249) (lf 8191246172719034187814) (lf 3408249) (lf 3408249))) (node (node (lf 103914386137229) (lf 12214403126) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 138001058676774) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040053) (lf 7305676342096147333132) (lf 2040053) (lf 2040053)) (node (lf 100064886734902) (lf 7305793463174249873470) (lf 100064886734902) (lf 100064886734902)))) (node (node (node (lf 1335435) (lf 8486276978811053899804) (lf 1335435) (lf 1335435)) (node (lf 860169) (lf 15435874376) (lf 860169) (lf 860169)) (node (lf 9002984002601856041108) (lf 1130531064717836382) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 8781559987581718446100) (lf 3195157) (lf 3195157))) (node (node (lf 81605370723245044590002182) (lf 819749695953223724) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 1103500665089097736) (lf 3557187603) (lf 3557187603)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 8781559990880253329434) (lf 3408201) (lf 3408201))) (node (node (lf 12416458901) (lf 1026926274868150324) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 1126030764498763946) (lf 5903624713299868942348) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3383707) (lf 7969885246033140170794) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 954868679756480570) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 1130511270018580522) (lf 57729259987013) (lf 57729259987013)) (node (lf 136356019617974) (lf 8781505939988143390732) (lf 136356019617974) (lf 136356019617974)) (node (lf 126453166161978) (lf 8560289158177139441734) (lf 126453166161978) (lf 126453166161978)))) (node (node (node (lf 9463472261) (lf 85766739279900) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 15301640278) (lf 3288703019) (lf 3288703019)) (node (lf 16711885013) (lf 8190984947447971807240) (lf 16711885013) (lf 16711885013)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 134702523580428) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892455) (lf 7010528434717234380808) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 8191327234213792120864) (lf 3490135) (lf 3490135))) (node (node (lf 50029725442067) (lf 14630469684) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194305052832) (lf 138001058578458) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407344877742) (lf 7453160222693544607756) (lf 131407344877742) (lf 131407344877742)) (node (lf 10469212171) (lf 7969876242132420296752) (lf 10469212171) (lf 10469212171))) (node (node (lf 10625612834976808796176) (lf 1053958868151468090) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175256455500754599946) (lf 1130534360165761072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 893021) (lf 6124994653782087483412) (lf 893021) (lf 893021)) (lf 125351037042699))) (node (node (node (lf 4899086345) (lf 1053928081825792028) (lf 4899086345) (lf 4899086345)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 5903633718300100444168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 8191210135125922136086) (lf 3391797) (lf 3391797))) (node (node (lf 10182981046450943836164) (lf 981879282807259180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 1103473178103300116) (lf 12953526455) (lf 12953526455)) (node (lf 9076843046387410583718) (lf 909828288926007304) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))) (node (node (lf 18143888236565) (lf 981884780365168694) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 134702523744288) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 7010483400919983849484) (lf 2007219) (lf 2007219)) (node (lf 11543863340) (lf 972885284000301124) (lf 11543863340) (lf 11543863340))) (node (node (lf 15235080355) (lf 1053968763756265530) (lf 15235080355) (lf 15235080355)) (node (lf 120959836651660) (lf 1130512370872401982) (lf 120959836651660) (lf 120959836651660)) (node (lf 3187075) (lf 7231844334202947633172) (lf 3187075) (lf 3187075)) (lf 14630871130)))) (node (node (node (node (lf 548899) (lf 1117019160485757030) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 9150639008433912496192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995625029) (lf 1103509465343000646) (lf 51132995625029) (lf 51132995625029)) (node (lf 3178765) (lf 8781442893991406600212) (lf 3178765) (lf 3178765))) (node (node (lf 10537246853) (lf 94561892728876) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 1130496974085505032) (lf 1450033) (lf 1450033)) (node (lf 1827034) (lf 7453178234893030866952) (lf 1827034) (lf 1827034)) (node (lf 3440961) (lf 6494019610548032061466) (lf 3440961) (lf 3440961))) (node (node (lf 819742003734659206) (lf 105557411708980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 1103473178237517846) (lf 4362592311) (lf 4362592311)) (node (lf 61030211084331) (lf 8560181037701221892104) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506553) (lf 8560199068592405823526) (lf 3506553) (lf 3506553))) (node (node (lf 8117414157133615939732) (lf 12214517814) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687899719) (lf 1103490771497566246) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495)) (node (lf 12214919222) (lf 8191246185913173721150) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 1597603) (lf 10469408796) (lf 1597603) (lf 1597603)) (node (lf 32438747488291) (lf 1117018059967332424) (lf 32438747488291) (lf 32438747488291)) (node (lf 52232775720983) (lf 5534653800828964536328) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 828747003898052630) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 8486322023603420708908) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 1103509461182251016) (lf 3959840787) (lf 3959840787)) (node (lf 15772442819) (lf 6494001586253917896712) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 7305658338692754096160) (lf 3195211) (lf 3195211))) (node (node (lf 14564139157) (lf 119852807815220) (lf 14564139157) (lf 14564139157)) (node (lf 175926222913568) (lf 1130525562327777302) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315742765) (lf 828743704692031500) (lf 7315742765) (lf 7315742765)) (node (lf 85771235328007) (lf 882806693846089776) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 10805829783) (lf 1026926274868150330) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 1130525563669954602) (lf 57729259986953) (lf 57729259986953)) (node (lf 1693419988264583256) (lf 7453376395475658784780) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348770959418))) (node (node (node (lf 13221601413) (lf 1053928081825677340) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 1053967664244621398) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 5682263782215928414216) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227943) (lf 8560036930209727168534) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 954857684640268332) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 1103490769752735756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 56631493189671) (lf 8191120055436793167880) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 7453250308979743342630) (lf 3391835) (lf 3391835))) (node (node (lf 85231410240267290920763402) (lf 1117012562409111604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 1130512368456482842) (lf 4765294659) (lf 4765294659)) (node (lf 1908913) (lf 6493947545257412608012) (lf 1908913) (lf 1908913)) (node (lf 1035913685262712860) (lf 7969903263730184568880) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 106113677910173) (lf 125351037157434) (lf 106113677910173) (lf 106113677910173)) (node (lf 14698504387) (lf 138001998348358) (lf 14698504387) (lf 14698504387)) (node (lf 2007261) (lf 6272586620770541846548) (lf 2007261) (lf 2007261)) (lf 14228185172))) (node (node (node (lf 106507) (lf 116558702215196) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 137998776573974) (lf 3154468903) (lf 3154468903)) (node (lf 1810525) (lf 828744803935240200) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 8191246163922941165590) (lf 3408183) (lf 3408183))) (node (node (lf 117108525670547) (lf 119858310889516) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1130500273425743892) (lf 136352328261814) (lf 136352328261814)) (node (lf 66527500755045) (lf 1071957875511640072) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 1071957877524906022) (lf 3457387) (lf 3457387))) (node (node (lf 51129237069837) (lf 1053942375476838454) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734143692867) (lf 1130511269347491872) (lf 46734143692867) (lf 46734143692867)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603)) (node (lf 100064618266676) (lf 972886383511928902) (lf 100064618266676) (lf 100064618266676))) (node (node (lf 434211) (lf 1026926274868215872) (lf 434211) (lf 434211)) (node (lf 6375989319) (lf 1130525565012131902) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 6272640663966070390804) (lf 3252619) (lf 3252619)) (lf 1053962168901124186)))) (node (node (node (node (lf 1204357) (lf 774704901707366428) (lf 1204357) (lf 1204357)) (node (lf 401447) (lf 1117009263874179144) (lf 401447) (lf 401447)) (node (lf 102762974726248130400632900) (lf 1130525565817438282) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453))) (node (node (lf 253969) (lf 11543150636) (lf 253969) (lf 253969)) (node (lf 4362477585) (lf 1130507969201946632) (lf 4362477585) (lf 4362477585)) (node (lf 14967062686) (lf 6272613635771236352008) (lf 14967062686) (lf 14967062686)) (node (lf 3195205) (lf 909828290133966874) (lf 3195205) (lf 3195205))) (node (node (lf 14563860629) (lf 475188) (lf 14563860629) (lf 14563860629)) (node (lf 106115691372719) (lf 1130500273559961622) (lf 106115691372719) (lf 106115691372719)) (node (lf 13355938164705535475786) (lf 8560199052099731406856) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375485) (lf 828759099868315690) (lf 3375485) (lf 3375485))) (node (node (lf 1302559) (lf 8486484158687564480566) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1130514568285077542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974935) (lf 7453277316283856453644) (lf 974935) (lf 974935)) (node (lf 1053942377691824182) (lf 8560262132181328658494) (lf 1053942377691824182) (lf 1053942377691824182)))) (node (node (node (lf 1409359877) (lf 7084369465202851627036) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1053958868151484500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511405016791359471638) (lf 6272523563778688778248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 7453178242589612261398) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 981879282807029804) (lf 2214731789) (lf 2214731789)) (node (lf 3557187605) (lf 1130484879725854732) (lf 3557187605) (lf 3557187605)) (node (lf 7047258181) (lf 7305658325498614562824) (lf 7047258181) (lf 7047258181)) (node (lf 3342667) (lf 7305703374689027883040) (lf 3342667) (lf 3342667))) (node (node (lf 14564139145) (lf 116554004594740) (lf 14564139145) (lf 14564139145)) (node (lf 106115691389089) (lf 1130534358420930582) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527)) (node (lf 85771235524636) (lf 999900284157935664) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 12819095707) (lf 116553870278714) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 138001058758704) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835801273) (lf 8191264172823892541452) (lf 136904835801273) (lf 136904835801273)) (lf 12885426187))) (node (node (node (lf 188423) (lf 8043645193033766928412) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 128657491050586) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232909840411) (lf 828743704423596040) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 7453277321781414592534) (lf 3244331) (lf 3244331))) (node (node (lf 10403111059) (lf 1116987273641525292) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1130525561656688652) (lf 105015642742935) (lf 105015642742935)) (node (lf 108203214755541699262988326) (lf 7305703361494888349704) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277151) (lf 7231916401692590342182) (lf 3277151) (lf 3277151))) (node (node (lf 120407194837147) (lf 16643981364) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 1130525562596212762) (lf 5570617411) (lf 5570617411)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091)) (node (lf 94561892663303) (lf 882809992917844030) (lf 94561892663303) (lf 94561892663303))) (node (node (lf 1335331) (lf 1035947767908483130) (lf 1335331) (lf 1335331)) (node (lf 1663173) (lf 138003206307928) (lf 1663173) (lf 1663173)) (node (lf 7986864223) (lf 7231817312605183361044) (lf 7986864223) (lf 7986864223)) (lf 1106006))) (node (node (node (lf 1155211) (lf 1035913683047989276) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 138004682154094) (lf 7449468967) (lf 7449468967)) (node (lf 1567303803656110108) (lf 7453160220494521352200) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803))) (node (node (lf 117108525670533) (lf 9150566939844758159404) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629418) (lf 1130507970007253012) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047274569) (lf 7969849198544423469064) (lf 7047274569) (lf 7047274569)) (node (lf 3342703) (lf 8191210143922015158310) (lf 3342703) (lf 3342703))) (node (node (lf 88521223397517) (lf 864791189785149494) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940565910645915652) (lf 1130525562998865952) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859795) (lf 7010510422517748121612) (lf 1859795) (lf 1859795)) (node (lf 425991) (lf 972888582535184458) (lf 425991) (lf 425991))) (node (node (lf 827437) (lf 8634031095177303195712) (lf 827437) (lf 827437)) (node (lf 5839167571) (lf 1103490773510832196) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7305658332095684329492) (lf 3318163) (lf 3318163)) (lf 15301640203))))) (node (node (node (node (node (lf 155655) (lf 16644104312) (lf 155655) (lf 155655)) (node (lf 3691372583) (lf 9150566950839874437184) (lf 3691372583) (lf 3691372583)) (node (lf 102157552558725185994768402) (lf 1103509465208782916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567))) (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040468655) (lf 1103464381204840456) (lf 16040468655) (lf 16040468655)) (node (lf 14832803997) (lf 5903651732698609958920) (lf 14832803997) (lf 14832803997)) (node (lf 3211583) (lf 7453205266386399789082) (lf 3211583) (lf 3211583))) (node (node (lf 10256777031044682629126) (lf 9150611975841031946284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 1130525562193559572) (lf 12953559197) (lf 12953559197)) (node (lf 15638257893) (lf 7453367386077380771848) (lf 15638257893) (lf 15638257893)) (node (lf 3506547) (lf 8781532975879558823974) (lf 3506547) (lf 3506547))) (node (node (lf 121506572230797) (lf 8633941017687197483062) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 1130500274633703462) (lf 14295801989) (lf 14295801989)) (node (lf 958565) (lf 8560036924712169029644) (lf 958565) (lf 958565)) (node (lf 126452897726516) (lf 1044957171689521246) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 1335431) (lf 8043555121041219354652) (lf 1335431) (lf 1335431)) (node (lf 7046750217) (lf 1053962166686400584) (lf 7046750217) (lf 7046750217)) (node (lf 119311307415701) (lf 1130525566756962392) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 8191246162823429537812) (lf 3293455) (lf 3293455))) (node (node (lf 647179) (lf 819749694074175532) (lf 647179) (lf 647179)) (node (lf 105564995961004) (lf 1103492968507588616) (lf 105564995961004) (lf 105564995961004)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 7305793443383040573466) (lf 3227975) (lf 3227975))) (node (node (lf 14563860617) (lf 105558888153140) (lf 14563860617) (lf 14563860617)) (node (lf 105565935485086) (lf 1103489670912180246) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407411765419) (lf 8781695088973470040072) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506557) (lf 972878685991010346) (lf 3506557) (lf 3506557))) (node (node (lf 2080595991) (lf 8634103147273783115830) (lf 2080595991) (lf 2080595991)) (node (lf 15436669062) (lf 1130500274902138922) (lf 15436669062) (lf 15436669062)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791)) (node (lf 119856096297018) (lf 8781560015069509140550) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 172037) (lf 8486322014807327686684) (lf 172037) (lf 172037)) (node (lf 1053936882281627786) (lf 136353669906516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 66526426865737) (lf 7305541231908302716936) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 6494001593950499291158) (lf 3293467) (lf 3293467))) (node (node (lf 1204243) (lf 864785691287486508) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1130494775330652172) (lf 34638307581975) (lf 34638307581975)) (node (lf 134155989721314) (lf 8781397851398063046664) (lf 134155989721314) (lf 134155989721314)) (node (lf 3490133) (lf 1044936279357980704) (lf 3490133) (lf 3490133))) (node (node (lf 972878685320413320) (lf 704564) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288670369) (lf 1130496975293464602) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943847) (lf 5682272791614206427148) (lf 16040943847) (lf 16040943847)) (node (lf 954848891969896476) (lf 8560145030894435418160) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 8191210140627843104918) (lf 128649974579258) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 1130522265537675312) (lf 1663051) (lf 1663051)) (node (lf 1121530463204868280) (lf 8781650055176219508748) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 9060401224))) (node (node (node (lf 1368199) (lf 10469572636) (lf 1368199) (lf 1368199)) (node (lf 103365704237196) (lf 9150639022727563657306) (lf 103365704237196) (lf 103365704237196)) (node (lf 122610245001371) (lf 8559955857719852957704) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 1044936278686892054) (lf 3211569) (lf 3211569))) (node (node (lf 29139004465171) (lf 8486457131592242069548) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 1103466581033435156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266394310) (lf 855785093397463048) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))) (node (node (lf 981870491076804746) (lf 100060390441014) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 1130494776672829472) (lf 13624713411) (lf 13624713411)) (node (lf 2056437) (lf 6125039685380314759180) (lf 2056437) (lf 2056437)) (node (lf 981879286095626284) (lf 1044939579503476798) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 6644129827) (lf 15704342586) (lf 6644129827) (lf 6644129827)) (node (lf 1613965) (lf 138004682702958) (lf 1613965) (lf 1613965)) (node (lf 210014640652350) (lf 6493974571253223391252) (lf 210014640652350) (lf 210014640652350)) (lf 136348502523990)))) (node (node (node (node (lf 548875) (lf 1035953267949748324) (lf 548875) (lf 548875)) (node (lf 100617059360931) (lf 136352327729216) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698569923) (lf 1130514570432561222) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7305703368091958116372) (lf 3227913) (lf 3227913))) (node (node (lf 9887652997286160605194) (lf 8634103132980131954716) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226791) (lf 1130491476527284232) (lf 12819226791) (lf 12819226791)) (node (lf 6376087639) (lf 7010456377123196321800) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 7231871359099246788634) (lf 3350935) (lf 3350935))) (node (node (lf 10671546515) (lf 864791188308672564) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 1130488178931875862) (lf 35738356244535) (lf 35738356244535)) (node (lf 136355080093924) (lf 7453376393276635529224) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424633) (lf 8560181054193896308774) (lf 3424633) (lf 3424633))) (node (node (lf 121506572181645) (lf 954863182332723254) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1130507971215212582) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 7453250294686092181516) (lf 2007269) (lf 2007269)) (node (lf 100064618414134) (lf 7969876249829001691198) (lf 100064618414134) (lf 100064618414134)))) (node (node (node (lf 1597579) (lf 8633850931400998748188) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 15704342600) (lf 7046832137) (lf 7046832137)) (node (lf 9003002017000365523092) (lf 1130534363252768862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 8560289130689348747284) (lf 3227925) (lf 3227925))) (node (node (lf 1302667) (lf 8043600165833586163756) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 1130522262853320712) (lf 3959873587) (lf 3959873587)) (node (lf 15772475619) (lf 8560009900915381501960) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 8781650062872800903194) (lf 3457353) (lf 3457353))) (node (node (lf 14563942549) (lf 1035933474257109044) (lf 14563942549) (lf 14563942549)) (node (lf 35738356162593) (lf 1130514567211335702) (lf 35738356162593) (lf 35738356162593)) (node (lf 1126030764498567338) (lf 6124985642184786214924) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408255) (lf 8560181056392919564330) (lf 3408255) (lf 3408255))) (node (node (lf 6375596055) (lf 105558888153146) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1130512369530224682) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929)) (node (lf 128649974464519) (lf 8560289168072744091736) (lf 128649974464519) (lf 128649974464519)))) (node (node (node (lf 10000343173) (lf 981870486714007580) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 15435874390) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644776148) (lf 8559919828922833928200) (lf 16644776148) (lf 16644776148)) (node (lf 3211553) (lf 7453232285785140805654) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 8412580083304722071596) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 138001058463756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 61029942616135) (lf 7305676339897124077576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 8781623044573571514400) (lf 3178841) (lf 3178841))) (node (node (lf 50031738724379) (lf 1026940568519524404) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194036617376) (lf 1130507970409906202) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1958121) (lf 8781325796003048243212) (lf 1958121) (lf 1958121)) (node (lf 10470121500) (lf 7969885249331675054128) (lf 10470121500) (lf 10470121500))) (node (node (lf 1297054836638056464) (lf 1117009263874179130) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12175328513094792527882) (lf 138001461477438) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 208914994790492) (lf 7453160227091591118868) (lf 208914994790492) (lf 208914994790492)) (lf 126452897726536))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548503068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 6124994647185017716744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 7305793441184017317910) (lf 3424565) (lf 3424565))) (node (node (lf 10182981059645083369476) (lf 11543429164) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 1130494775867523092) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076870068535266164902) (lf 972878683709308936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539303) (lf 972878685722574886) (lf 3539303) (lf 3539303))) (node (node (lf 18143888236557) (lf 12214288438) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 138001058627616) (lf 15235342531) (lf 15235342531)) (node (lf 2056439) (lf 7231844329804901122060) (lf 2056439) (lf 2056439)) (node (lf 1053936879865249836) (lf 999906881764573252) (lf 1053936879865249836) (lf 1053936879865249836))) (node (node (lf 12013887651) (lf 1117021358502264890) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1130514569895690302) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7305631310497920057364) (lf 3195139) (lf 3195139)) (lf 1026940570868416602)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160754192486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 14227767368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734814781461) (lf 1130531063107223622) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 891813891221798932) (lf 3195149) (lf 3195149))) (node (node (lf 11610988677) (lf 94562832252972) (lf 11610988677) (lf 11610988677)) (node (lf 4362477615) (lf 1130500272620437512) (lf 4362477615) (lf 4362477615)) (node (lf 14967062686) (lf 7969687068957837836296) (lf 14967062686) (lf 14967062686)) (node (lf 3522881) (lf 828755800259641370) (lf 3522881) (lf 3522881))) (node (node (lf 10805764245) (lf 4832313396) (lf 10805764245) (lf 10805764245)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (node (lf 59930565173323) (lf 8781541966586139164680) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539321) (lf 8781559997477323096102) (lf 3539321) (lf 3539321))) (node (node (lf 8117414157133615939724) (lf 1026920777310191670) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 1130512369261789222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147479) (lf 7010555458514021908492) (lf 8121147479) (lf 8121147479)) (node (lf 12214951990) (lf 8560181067388035842110) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658752028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1117019159478976584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106488855) (lf 5682227753418909384712) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 7010456384819777716246) (lf 3227927) (lf 3227927))) (node (node (lf 1433759) (lf 8633895976193365557292) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1130531058946473992) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 828753600028393480) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7453232291282698944544) (lf 3244363) (lf 3244363))) (node (node (lf 12416458889) (lf 589876) (lf 12416458889) (lf 12416458889)) (node (lf 106115691421881) (lf 1103509462121775126) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613)) (node (lf 85770966892555) (lf 891813893100847152) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 12819112095) (lf 1035933474257109050) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745221) (lf 1103509463463952426) (lf 57730333745221) (lf 57730333745221)) (node (lf 1693419988130267224) (lf 8191246158425383026700) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 105562176667712))) (node (node (node (lf 13221666949) (lf 864776895194464284) (lf 13221666949) (lf 13221666949)) (node (lf 3288702989) (lf 1053968763756265558) (lf 3288702989) (lf 3288702989)) (node (lf 51133398278171) (lf 5903624711100845686792) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711))) (node (node (lf 10403094675) (lf 94563771940908) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 1130512367516958732) (lf 105015777091751) (lf 105015777091751)) (node (lf 61029808136231) (lf 828759097586614280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 8560054953404329705510) (lf 3539291) (lf 3539291))) (node (node (lf 85232590831888008332066826) (lf 15301640244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 15973810352) (lf 828747003226963980) (lf 15973810352) (lf 15973810352)) (node (lf 1035913685531148316) (lf 8191327243009885143088) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 12953329823) (lf 128649974693946) (lf 12953329823) (lf 12953329823)) (node (lf 15772246211) (lf 134703731900490) (lf 15772246211) (lf 15772246211)) (node (lf 2007229) (lf 6493947549655459119124) (lf 2007229) (lf 2007229)) (lf 14228217940))) (node (node (node (lf 221195) (lf 8486457122796149047324) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 137999850315814) (lf 4228243499) (lf 4228243499)) (node (lf 6241869909) (lf 7010438362724686807048) (lf 6241869909) (lf 6241869909)) (node (lf 3424567) (lf 8560181045397803286550) (lf 3424567) (lf 3424567))) (node (node (lf 10537312389) (lf 8412697176895033917484) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 134702523645972) (lf 34638576115739) (lf 34638576115739)) (node (lf 7047274597) (lf 7231979435594699227144) (lf 7047274597) (lf 7047274597)) (node (lf 3211631) (lf 7305766428382346068006) (lf 3211631) (lf 3211631))) (node (node (lf 18143888187405) (lf 1116992771199549494) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1130512368859136032) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056419) (lf 6272640659568023879692) (lf 2056419) (lf 2056419)) (node (lf 105557411659787) (lf 999907981276201030) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 827427) (lf 954868679890862144) (lf 827427) (lf 827427)) (node (lf 7449731143) (lf 1103509464806129726) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 6494001592850987663380) (lf 3260675) (lf 3260675)) (lf 1117012563415990362)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 319497) (lf 704584) (lf 319497) (lf 319497)) (node (lf 102762974726248130400632852) (lf 1103509465611436106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162383) (lf 8560145015501272629268) (lf 3162383) (lf 3162383))) (node (node (lf 385041) (lf 1026915279751774252) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 1103489669972656136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1859683) (lf 6493974564656153624584) (lf 1859683) (lf 1859683)) (node (lf 3260741) (lf 1044936278955327514) (lf 3260741) (lf 3260741))) (node (node (lf 10805764233) (lf 125351036928052) (lf 10805764233) (lf 10805764233)) (node (lf 106115691372703) (lf 134702523662358) (lf 106115691372703) (lf 106115691372703)) (node (lf 13355938164705535475754) (lf 8781559980984648679432) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391869) (lf 7453277332776530870314) (lf 3391869) (lf 3391869))) (node (node (lf 2214846491) (lf 125356540198966) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1103500667102363686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974903) (lf 7969786150348663422988) (lf 974903) (lf 974903)) (node (lf 1116992772475125814) (lf 8560289153779092930622) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 73733) (lf 819740898920677404) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8191048005539336503318) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 11543199788) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 1130485979237498892) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 7315693637) (lf 7453232278088559411208) (lf 7315693637) (lf 7315693637)) (node (lf 3277139) (lf 7453277327278972731424) (lf 3277139) (lf 3277139))) (node (node (lf 828750302433935496) (lf 14227767348) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691323553) (lf 1103469879971020826) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960495) (lf 7969660049559096819724) (lf 7449960495) (lf 7449960495)) (node (lf 819740903148535836) (lf 1044936280431722544) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 14966579355) (lf 119852807815226) (lf 14966579355) (lf 14966579355)) (node (lf 12101532535098123534404) (lf 1130507971886301232) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1121531563521933528) (lf 8781559983183671934988) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1026926277485690944))) (node (node (node (lf 319495) (lf 105563585773596) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 136354072559706) (lf 103915728511117) (lf 103915728511117)) (node (lf 50033349713947) (lf 7231790284410349322248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7969786155846221561878) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 954857684774584364) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1103509461450686476) (lf 135802505322663) (lf 135802505322663)) (node (lf 131407277777095) (lf 7453277314084833198088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1035953265466703924) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 1103509462390210586) (lf 6644359235) (lf 6644359235)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059)) (node (lf 94561892663307) (lf 891817192172601406) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 319523) (lf 1053962166686400570) (lf 319523) (lf 319523)) (node (lf 1810635) (lf 134705074077790) (lf 1810635) (lf 1810635)) (node (lf 7986864191) (lf 7305604288900155785236) (lf 7986864191) (lf 7986864191)) (lf 704523))) (node (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1103458883646619656) (lf 7449600047) (lf 7449600047)) (node (lf 14832853205) (lf 7969669054559328321544) (lf 14832853205) (lf 14832853205)) (node (lf 3440955) (lf 828750302701420570) (lf 3440955) (lf 3440955))) (node (node (lf 954848892909928580) (lf 125355869110316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 1103489670777962516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66527500738633) (lf 8191210127429340741640) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 8560145025396877279270) (lf 3482023) (lf 3482023))) (node (node (lf 103914654638235) (lf 8043645207327418089526) (lf 103914654638235) (lf 103914654638235)) (node (lf 14295802051) (lf 1103509462792863776) (lf 14295802051) (lf 14295802051)) (node (lf 1859763) (lf 7231871351402665394188) (lf 1859763) (lf 1859763)) (node (lf 1105972) (lf 1044946176573243466) (lf 1105972) (lf 1105972))) (node (node (lf 827445) (lf 12885606464) (lf 827445) (lf 827445)) (node (lf 6107603027) (lf 1130512371275055172) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 7453232284685629177876) (lf 3326211) (lf 3326211)) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p31767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2431b506984e62c845b78b4d00ba033c062810520d241ee31b87090c4517e62fc862497cb2a6c1178be48cd302b4313829f0bfb17f4334507980ee01e45a3507780fa062446e50738e3218ca823d047051e019c10982d720ba41ba838c05d208140a605690290c1541b621c810ca0d32c845f0805d07f202b2823c5d3051e01f48168261064a17442e585c9003e00c401a903d20e206740e281b701360f6c0ca816b208e07048345047806240f40ee85d3051e40b4130807920da01748398b4917922f1406783f908ba146c1e8904702ad41d637c8644a0e708a412685f117b204c455445f184f201e42e585c907e6146c47d82390cb617c431080ad018a2d0422e8b7ca0e3174c147807d205a0984193832b05ae0d440ec809aa0df2ef41148a9aa0db174c147902d04c241ac19582d705ba2c82835c031207a00d42e585c9038a07041ed8b1d161e2cbc59a824d0a36117447d506996322da45d38b47176a2ec4062827300ee033c1fc845d001140b62e4906a864b174c2e48325205a01f4830828f20d20984835c1e9049141a6830906317cd419e266839ea0cb07fc526506386760b5c1915061a05a2e9410f8abb20bf018c82ec04d00e1416e37580b88bf317e431c8104a0b30cb482bc2c1064541560d38104a07705f481a502da05a02bc192904f050a40ec193502d864a40b4829c5d304cd414638d8640a05b2b8c192904f20922e0c05e902d050a01d412585cb0b9209240188035008a40f45b1816f011218542f6863f20a20c9c0e281c107b630bc59e8c23019e11740ab5051864a40ec827c5d304d1413638c86a2a0971c6c310400982ae190432285f10bf2188435c80ad00120f32824c1b7050a0cfc1934325864a2f9a823c6450df21ae23a1c5d30ba2172403e807f032e1d641198742a08b073405690290c9940d62e5816580fe0592615cc2b02de01f457146eb8af615bc032806705ce1baa192d035064a2f3419d82a6a08706dc19e8326864b40e45dd824d06494106056861f0bda19340e7503f84462e9281ec1bd203d40d681c8bbb064a0a141268bcca04b18e437c865691db18cc38c860a8ecf1c6c316432591da2f9c19d8bcd064a08745d2876705ae0caa476c3250ece0c9a192d03506491d9e1478285174a08745e643258b961d9c19285c9038a07040de81b7185e2cf45b180cf204a308c7f88c19087223b281dc33b17cd40e62e49031810240c281bc08307b540d60e28c2f091e23ba378c7210de140ce14280b8a057172c815503185160912192d02d17060c945b181a7167a2f9c817c2d9067a0c8a192d02d17060674051809d064a23fc2e5807f02ca05a40bd816b02fa031c5858ae30086022430c85f50c5e07fc075502d833a172c0cf81a116c62cf4301c07f20550c9619286eb0c0540ae06e8168a0531c6430f5027893230ba812cb63170630ac3b980770ba617442e5845d104e055c0cb86450bf21ae41e6835707ce3032615c16b02da05bc5858ae311bb014c04d47738b9617241fa83f10e3b30647f88c228dd702cc05a832a8c07180c1478285174a2f3411190251575180e1928323065606f40db860315762f9c19d82291799180e5f38b8316c6174c2e88131161606540b68828864b180c2b78567064a0bc42e043258c060c942de8be68c071c7446e85c912160c343b98abb0a0e2424252859b18561bac30187310bcd30ae2798c2b09b51dce3b99025a04a01c246ec4f3064a10fc18688dca04b15dc2b38051099130ae1118555179923762c985e71f8616c238ec5770ace131a192c5770ace131c19285c90a1a242c27983251856237428389090b36129438e87310c061bac26c83b307562aec606902380a23f6238ec30d0bcd19e638e85ce864b0c9433c501f8b9623c603f81688cf319e461585770ade0c3459e901f186213a42e588f1086a30bc810c1c5093923c627d88f0a03f29f42798fc58b263f1233cc2d717cd0c9616c8be686470c9405b83228c130a4c2a646078c0e19e2300c2ff0cf619f430486010e1619d42d98221059d07ae0f581ed0b054076226858d05e6170a302c6050e29406e2c985e89fff3ffc33d50198e1a405e390866ca02b1c3c30186950661404e2d08395087540462c682f10b85403e2d4858d05de170a7fec58d1ff940360e2849a8d231824348500b8b3e17a2804c33305a2401e34886738e5a19ca802c4830bb53f9e07c81948cdf0afc2e78fe70cdd16d62c285b4a0071254800c4810bb51b0e38886c29fff1cb43854ffd8a1616fa365c72d0d953fee388866e9ff30c1c2ed4ff78b1e13127fac59f062a0b3a7f9c58908820ff420e4db19b62095c7a64ff181060dac1ed4fef8386125a7f6c6a91fd71be431c4fe98b9e1b947f3c7110e453f9603483a09fc7020c2e483da8b8b169c2e24fe188a23f5c7ed4fdf8166076a2e3c58d0b8d3f7605b81da9fb72aa422e8ab2874701a41b283a29fb3018c0384fd7837212627eac5cf06621c7c39086929fa712247e8c3090bb53f3e2bc856b060e1b4e24485da88c311842e786d31f9b1cb438e4fcb851a09127e4c1e904813f1e38686e38e421b8a7e2c5b30bce3f0e3858fc18e5a1caa7dfc5850b3216d2206c40b081a00da7dec2af061e0bf27ddc1e90512086a7dcc40108c13ede4ff844513e53ed64ca8fb3888a26322d8c5850b61) (ReplayFast.packedGroup 6 0x17440728195169a18041768691157a0b0416b82d9050a2d1458782a700be077c86a824b04b618e45a390790df209d441cc65f04711a462e4883910c6215415583110d2127f62e985d101ca06545a08601169a0bb42e489fd10c60cbc5a7821d05ae2d124fecb410ba203943008b4d05da159c2e48579157a44ac21589fd065e2d3c16c905f028127f64fe8930a2572d3409e8229151544a6125829e93fb03a44fe5127a0922d22892d1070d29448e0f48289049144865a282231691447e2e58494a23b198400b86df0bf5446e2f18b3ca2330a0c109510f8b6629862e7870d0e421c7a300c601221e0c64530511789322d7288ac01d009a066c0b351138ba604ac098834aa22312545ae46058c0a1b1a300c601221f17244f34a6786760c8a300c60114c317244d14a598b2616ca52bc43514a129562f68b8692a71cbc36ac7210da918062cf82af0c02254c17f867f0d0a1c4434c86770e660b3c0ff820914aa29642f44a55a016159c2bb8a5514ce172c2e48a65091e295a52ac5cb0b9229842478a5494cf142426349539296402c533872e9297172c2e48953091e252a300c59f0c01299e390867d21c918062c282af0c0129662e485cb14ce123c52c510d8b3216cc16782250661442e11c8105221341f432e51078e221c3a882c6270159440e5a7902b164944068158b4c8d831c8436050ff8b160aac15f50fd87b62fba87ac2491755261e19685c9130e43d287dc5c9130e26e287ccb45169e15ec2b785c9161e0bac163898712e943de19d8b4c930f0c642e48311130d1a4617f867b86621a4433d50f5862a25d2879cbef07e62fea877c07f0b9243ba878c1bd065543be1238245006202dc80f50ed84620d1c81d90d104a62b2a875c1b3207540ae0dd902aa1cf01fc2e590e6a1d301fc2e5803b007a2b4457e90e781ae06040b350e5855e0c6417f50e38e5a1cac80d462d8c5a1c6c30648c9968e146c5ab4831852a23242f88831043a2e32464c831052a174c2bd856f05262324195832706a2438c1738b8d0446047c54d4fdb9fb62a2a871c293119220c437585c90a9a13845f280b921c3006c7ec50dd8b963f5a464c293106240e414a85d30b9206740de81c1038a06dc2a6907906a2424c2728323058223245ea8be107ea0a5c14e8b21169a10e406790c69193172c46588c9091e2f82836c26d04de2e12834c05d176a2ebc83481af20d9432e1fa83f121952e060e082d906552b8606b903c90630a5410e85ed0526410c18685d30ba2172486e90db037a07042a68831032a04c414a85ed052617242a6822b04522adc2708a92906314e4570881b1062162c1158fc495c302bc870813111ba2b84871816f16ce2a3c270822f1701438e5a28a8b09c208bc5b04ae1958e2a04270822f15c1237605788dca1c317442b38579157a026c8528055028210bc2274abda1c2438c55e816d1585438e0bb816f15d143865758b4102e62b1286fc0c51589437617982f10645436e19582ed064d43665bc81a1165d42ce8598b0f033e2c4a86bc19d16d2067c0d08b4720562c6286ac105019e0324574465780be189432b80ad0a820832869c239015a412c32d50d184ae093456450cf8b9617245d88ff1175d432685c803b011543160828b18a08b030c05f8a808c1f1c24307502f82da07322fac5cb0b922aa47f88aa48bdb0c9413985f1219a17d484685ed038240ac16c902f168a0c8c5b3832d033e049408d8a9315de016c0b690448bdb17c484685f50b962c5c2f681a1035e43245b3508d8b9201cc03b8079168a2e140de908c8beb03148628b668bdb17c458b90bb00ba0c948668273015a187c31185ed0bea193431b90cf16ce0cf419182c10209433e85d805d020a0b04191832d03a143362e585c907e60fdc865cb9d1fe22e5a864cfd71741431e02e80ad20f60432862c0c3026e2a4a85dc0c7019e42ea861c5cb0872430624e8ba0a17f1cb433d50bd89a2135c60b50bba07a2d1285cc5cb0b923fc41f08ad6a16f03140618a8ea16b04dc54a50b38342069c5a050b18af615bc0db904305ce0caa857cb9d09ae303a856c71b0c2d3f362b185cf1f9a1c02855c71b0cb542a60cf816f015a022c853c61f0e321852852c07d009a026a851c5d30ba2047c850c1190329427e2e985d1009a013c0cc509d87e60fdc607509b8bea426631180aca12f1c24353509580be01845cb50938ba615ec2b782e706a20c8a848c35b08720e7a847c5cb0939423680f828b211700c4124508985160922843d03b16d542162e585c907e60fdc841cbc51fe22f0a823c51b06b611741e9502b80fe40aa3b8cff1182517c6823904f20720c942f887711751420631b8104a0d3031c067903d168d1dc619290470be20a3c2e9807921021dc41a88323064e0b0416e819d038a06f48344771a1020c9482385f1209e0a3c0db8acf00ce093c05c85c901061dc428d8bd8a1030c9482385f1177941ae04180b88be3413c81c828f00ce174c2e885cb0b920b5c821832b042602bc0ce81c5037a00d40ee819707b641ac2f88b6b16922b2c5d38bc9178a05bc22e8253104d17c602e90792102420c12685f0a10709cc5bc8ad916ae3074062816f07f241c2840c5d30ba2065c2e58ac9168e2da45d88bb504ae05bc22e8826a0d70704057903920d62c6283fd07b015917e62fc80aca0fb)) (q (ReplayFast.packedGroup 6 0x2e1a8b0c6210c9e02b418981cca193087c351911b037a2e3c8758149057a067405b805b0b9201e413b80ad0c461c2435390c9173a146c5d2854d099a42445cb84df174608bc2a98b86a2bf00ec01e8ac721ce2bba865c05b00820eec03750c9843e1a8c88d80af00b6172c2e48ff107b62e5c1a9836708720e5c1d78b928d47172c2e490ca814f02dc05785cb0b92442c35180a707e20fe41fa8773219e1534272915b181e305c1ed90b907ba154c019803b17fe2f0c0b383bb049e05ac50a46a3a216446c0de915f0d461a9c35487190e121be430a86230c7245845d590c904f22fec116915b17f145868af86a70e12188c88581b3033a016c8b18b69018208b48b08bb900f6456c056916584fe2eea8b1d15f0d4e1c243118149057a06cc0ce805b00d601e413b80ad018242dc5b5916122ab146c8aa515fa2be4582833c0b7016602bc2e585c917de3fc41ed8bed006a0d4c21c90670435458688582c1036606f40ce80b7016602bc02d85cb0b92084c018803502ce0f6c0b58b7917de2ec4060807904ee02b430f87190c9a0c540e6515fa2160b0488d8149057a02dc059805b22be146c1168219177213342719091175d457e160911b016e02cc02d8219099a42448af8c1909c608b4618515f89ca456c1168c16a2bb0ebc1cc514d899a085288dd02b037e2cd40de8b25043e2c5c8a68b1d045e446a8a6d02b037e2cd40de8b250bc6453288dcb392236456e05b85c909c215328acc0c1216e2daa8abc3f90ee545562a98b82a2a7172c188896ca2a3194c31c819d015e016c2e58105018e059c0b581cea29f178c5dd514b833a02bc02d85cb020a0734063914aa29b154c59e514b82d6059a864c1bd03662dcc06081bf17ea067402d85cb0b92432457e80c9020e10e45f68ff117de01ec1f880aca19306f40d98b73018206fc5fa819d015e016c2e590e701ae2b440b3807502d602b41f883f521922fba8a4cbbf058e2c728a3c28521e1451606781a700f20be4163815512c6450e83e8642a283261c4dc504b802e02b482585eea27f189c11b913d8dbe198289dc2d914cd44e65b182f9177544de1ed8bc48d571a3c355513184d644d45c28279226144d603e85c904b60912899d0cd226315445d250a7a14e02b2897c621015943ae06080bb16ce43ac563512d819603245a2902b162d44ae5d382f9177d442e0409122a1db449419a50c58522155a579c16b039929661528264942b016c05d808900de27be307861892c7033c082494b85f208da498c1bd12430a14193490b8132099a451c079046d1f0e1138b868e570a0c05c470f8b0a2962336d01f01ae066a18bc29906690af63368585045a08a4348860100d6172452c870f0e221a5418b82bd225a0bb449089310cfb0c441984317845a19b42c28a590e1e1c4434a82290d2240ac03f860100d617240e481b30e56407c81d80310f8643bc18b81fb066a24c48768347174d0c5e348807f036640ec80f80310f8601ac300902b0e56172445188c5062e0bb4469466d84521a44815807f0c0201ac2e4866d039206cc80f903b00621cac33e81fb0f862314485831705de234a3e1c5d30b9209a413387b18502092233ec6010b92258c490894b05de24c419a83110d261a5c39086990cfa1ccc17f855b0bd11cae2bd856f05ca4124837466d8d22180403585c90cda44b417889628cdb1804348806b225a0bc417685c9142a27bc18bc311225d0af60ff81fb03ea08b411486010d2201ac89682ed0b16016c815807f0ba615ec2b785c90b262964336870b0e1e0aac15e872d0e2226e446289eb0e561a5419a833101820c340d1831705d6448c895826721ce2bca336c22d0b161804348806b225a296438787110d2a1c2c396872b0e261bfc357870d0e4219f4336859303fe07ec0fa822905da016c815807f0582159c2e5857b0aee15bc2e482bf01ca050421f910b01821f0c198830d03460c5c18882eb13be1ec44f584c906e6271c8959131015a188c384863722462c6406490c4a24717248915131892217941fb83bea25715dc2b384c70b921ec42e589df0472196c38d86210a0e02b44f684910a8217923e1c5c90f8626e418182ff04ee08e40d1865b0e36193c0e8510b8d2240ac30082c10b922c4c19a80c90f8626e418182ff225609dc885512f85560bfc114867aa25b40ac2bd856f027e2b84172512b835e06b480d82ff22231cbc87cc7210cf940b602d80c1034207340828ae9a0fa1942500c6f90cbd20e60de828f064d1a463488ae9107204b45a648398d222ba441c90f9151520e6300869115d240b45a08b490b92088c5a68b4505da04d408d82d7161e2d3c41c832f140143e60988b4ca05b1a44574902d21ab018c027807094af172452b502da05a2a2a5adc06906ca0e824fec6610dbe187241ccb5b0b9610d488846918c020b040728b4d05da1a44090813702762c3c5458b5b00ba00f441c8b4f21f206b486a86330e32182c4fe8b49205b15541168b6093fb08bc0618b6100de0ecc1dc8b5516a6138c1d1483985ae41248904691969a18045a08691034642cc16c8b4e8d2327f45a485d30ba203940ca8b4d0c020bb43488abd00fa0b048958b4f225a0b6c1418b0f205a0a9c02e90d5168e41e4125863904ee078437c8838a25b18045a682ed168a43e410f8125151544ae4fe8b490ba6) (ReplayFast.packedGroup 6 0xfd41f78bc9178a06e41f08b6b032e2b2c0b7884c8ee717b48858229174e09dc0538b4920f2067405b805b0b96172405686210e36190432d86b50ee62f0c7f88bc5002a0f2c5e691378a360f3a1e5c5c922c5005613b82f9002600540ad83cb04791dce05385ed221641e41148ba704ee067402d80ad0c461c2435380af0b9617248cd8bcb076a1dcc1cc835306b644da3b9c0b70b9213342678772a33708a42f6915b179a178c88f8bc8a333178c5e4515d815e016c2e585c9183a3fc41ed8c1306a60d9c8ae519785920b0c7e651958bc62ed28c9cff1183909461288fcca0cf06748bc80ad0c461c2435385cb0b922fbc8338ff105822fb421c90c6a32317b48858bab014e41e4057805b0b96172401f81e1002e08e41a9918f8a3643f284ed09d18320fbc611518d97ea070c592518b8c3e02b28c4c3e117dd461e1178bb8a30b08bc6105183845e2fe28c0c32f05f222e28bdd16f04e22eaa2f6c5ed22f6460488d8b86a303154c2f6517f8186154c5b5517d9796137c5e1517b8bda088c11385530a9e2f2a8bcc5cb0b920fc41fa8bef22ef3fc45f65175a2ea09f413f8b8ea2eb2e9413d8bfa8bdb17b48b8c21f174945561f08ae28bdb45542f6821f17411dc63b88c1ca2bb457460245ed8bda070410f9170a2e711745e251718bc62e3a8b6c5e3175545ae26b915c87a3146c1e8515f8b9617248af8b72a2d3146c4ef515f96f20be428d845d13bd45660618553163945560e185ed8bda2c5c1118b1d044e155459c5153816e02bc2e481dd03c6092458c5151849609128a5c51b175544ce1529038a26306e40e28b72a25b1c8438185628bdb087c2f650bb849608da575cb5d03722d022f6c5ed0202029c05b80af0b9615ec2b785c9168a2d9c85881b905d62e3c5d08aeb211a11745ce8ff107b62e5c01a843904922e1417c9093862a25aa846c31522a52bae2f68b6703722e8435180b7020242c45c7857b0ade0bac0538b4500ee0674057805b0b9617245758b850492091401a824b07b62e7422e897f054a2e1c06182710cd125fe2e5897f063226c2575c5ed16ce06e45d080b7020242c45c780a7168a172c17c8aeb13622bbe24789ae95d702dc08085ed16ce42c45c7827703722e843518aeb170e0d1c5c64aeb814e2d1403b819d00b6030c12686688bdb2bbc10f85ed15d60b045338b8c95d717b45758aef043e07145d086a3217642340538b450182067405b805b12c640b431c816f0df22b1c3129135015a2e1413c8553174917b6577821f039204045c390930bda446e2a790f5845e2e8a875c2a50699439e17c831a95d70cb457582c106462bba864c0b7015e17240ee81e321e92bbe05381c90202447c0e34aeb865a030408080a7033a02dc02d821f168a01dc4b186330c721c6437c86150c4a2bbc056803f045a08a45d18b87054e44c41258aeb158d2bbe05b85cb0af615dc2b785c9219a1a8c5d28ba10a9a07141758b8f22a60cbc4c383c9170e2e748998ff109d92bae0b780888ee715345e640a7833a02dc05785cb0b9206f40df81b3043e446c053877321d62e3c5d08b6722be43245c290ef0492092c018803502ce0f6c0b58b9d00f62bac1978b8722a244d437c8ac70c360222575d15f21d607348168653225a1be4577861b21ce02245634773836606f405b85d30b92442c8b490e915d60fc41fc83f50ee6433c2a6915b09ca305c5bb8bed181e154c85c83e107ba0d341328bc317fe0cbc12783bb118d43a603c807500f62b24840c3e117612bae88580a7223606cc0de819d00b643a45d58b690182452c056862315d61c240009080a297442c13f82711776154c5d34aeba23606cc8858b69018206f45d580a7033a02dc057805b0b96187c31187190e1218543268637020a452c063832d065e059c5d3816b054e2bac1258088a1d34554053911b037a067402d9159000243a4082827720fd45668aa9169014e446c0de819d016e02cc057805b0b9617248ac8167006200cc06383db020a18e437c86250d5202b413b8279042a2fbc5fd84cd09ca42445f65155836601ac06090b7017645545b55159836601ac8b69159037a45b48b7816b0366067402d80ad0c3e2bac38c916b0c9a093c0e78b6aa2df09dc1368bbea2db05ac0de819d00b645b48aa8aeb015a09dc13c855317f52bae053911b0366067402d861f0c461c64384864d0c6e041406481cf158a439c575515582920af40d980c1158a0f848aa8b78a2db05ac129916b817645a4053911b037a0674059805b0112186430b87090e3618dc310810b015a10e413b827917da2fec27283a6a2d3442c053911b036606fc0de819d016e02bc02d85cb17ea2df45da80c100f209dc8b480ad0c3e188c38c87090c2a193431b914b020a0cb419780c7000203245e48167160e0a9c0b590e70496022456e5169a21606fc5da8079015e172c2e49167183a3fc41ed8c1300660d9c1fb8167180a30bc0b58041075e0f8456e8553142a093c5e45167816e17241f783f3182630bc8b1c4e50a99029e05381bf0582087c5d0910b176a052415e80b7016602bc2e585c9045a084c616803522b60f6c61791618a363072053c21f036606f40ce80b7015e016c2e585c9014e43ac5c78b670d46457c8648b8521de09241258031006a059c1ed816b173a01ec8b0871b0c2e022456391350452))) (q (q (ReplayFast.packedGroup 6 0x2b4310871b0c82196c35a919f20b23fc48338ad72177178c60e5071966a11745975067985e117438e50599832178c6094b7796ee09dc13c8bed07962fea5bbd10b17562ebc1e59164960f0d4c1d04b038e1217ca580d1652381053688f814c95af005489b48dd82d62ddc0b6816f16022b5c85d88dc829b052c3b980a70bda442c83c819d00b62bf48ae9067038e456c1928279015a187c31187190e12193431b814d16062cd482c8b7c960705342f6910b02962bf40539067038e456c19282790ee6457483c819d0b96172422e8b031fe22de48388b2e9607052c05385ed221641e40ce8b7720e22cb20a6c0a70bda442c83c8773029645740ce805b15fa419c0e3915b064a09e405686210e36196c2e585c902d6053c0a68b07182505360a7816b014e17b488590790ee6052c8ae819d00b62bf483381c722b60c9413c80ad0c461c2431b86210e36196c2e585c908ba05347f88b7902da05bc5818ad911ba092c8dc414d829a0674596848f234d456e3b985ed014e071c831814b016e0f2c5ea50678bda1dcc0a5915d22162bf40539079033a016c2e585c903822ca417c8277015a456c310871b0c82196c8cf8155002208f48338c13185e3fc48b050678296419a8aec5cb0b92154c8ab8c1322ce464a8adc16b0bda442c0a58afd03822ca413b82f9014e41e40ce805b0b96172405686210e36196c8cf915b182630bc583cb7d1fe205b40b78c1d160e2b7428d88dd049608ea8adcb2920cf11742f1871d8b96172438e4b298b9617245f68bf51fe211745f74afda19e11745da414b814e17b48859079033a016c8cf91a102962d8c5a391b504f202b20a5d15d233e17b488585cb0b92456c0a58afd13be2ca40e28bab17f6419c823c51b17dd2ca62e5915b0296172457e89df208e467c1c78773014e15dc2b781c7064a14ec8db89dc95fb447c8ad90472342467c05385ed221641e40ce805b038e0c9457e80ad04f246fc0678b1895fb2bf48ad8b2895fb456c82391a1233e053457e81c5237e46428add04722ba467c2f6910b0b9617240e481b723362eac5fd9067164a10e45f7851b08ba292a0a5c14b208e45748d0919f014e17b48859079033a016c8de915b015a470c2e585c9038e46ec192515ba08e45743b980a70bda442c83c819d0c421c6c3208157019e456c59251bd8296411c8ae91a1233e029c2f6910b20f2067402d8153237a02b48df91c3838a47065d5827917f546fe2f6910b014e0674057805b0b9617240e3832504f22c645da843908ba469c5d8863907b61be41a983670d520e5c1d78baca37b172c24a8b298c461c2431b861f0e32193482387730bda029c0ce805b038e418c5b78b2920b3073482c89629653411c8d085ed016e02cc05785cb0b922cd422e8b2f07b645341b38b28a08f45748d0919f014e17b48859079033a016c08081c1231a2eac5fd8279015a188438d86b520ce411c5f75067814e17b488590792342067402d915d233e2fec5d58279015a02dc05980af0b9617241ed914d06ce2faa0a5d15d233e029c2f6910b20f2016c2e585c9029e052c8de81c9036a06dc8cd8b2517562fec21c82791496146c83351bd95fa07148cf8afd064a07042f6910b0b9617248c891bb84f22c645da84390a7e292a8c8cafd03821dcc2f690632342029c8859079033a016c05686230e1218dc59091a708722f8257ec16b22ba46848cf80a70bda442c83c819d00b62eac5fd8b7304f205b40b780ad15fa2b4431088dd0e36092c2f7865b232146e605385ed221641e40f08236a32b46545dd51b5a342467c2f680a7016e02cc05785cb0b9246cc1ed914d06ce2d4a85dc1e12175469e02d8106a2bb17b4885919f22ba469c5dd515da33e45748d980a70bda442c83c91a1033a016c8b280ad0c421c6c32d82f9237208dc12591b4a373467c2f6838f0ee602dc05981dd0aee15bc8db8214a36b467c8ae91b305f2029c2f6910b20f246840ce805b22ca02b431286f90d160e3c3b980b7016615dc2b791b5236f155427351b584320a9c160832d063546ce2f6910b014e46c615e91af91922d8a8d6c51b07a546ae17b8fcca34f17b488585e3223e2ed28d2c30f0399459613b9164a2bb46848cf80a70bda442c83c819d016e02cc057805b0b9617241e383db07ba0f848ae8bbb175a09fc8a680aca2bb00d48d0919f014e17b48859079033a02dc059805b04ee02b48ae914d0bc630328a6c6230e121a9c1a9803500b60ebc8a68398a2bb029c2f6910b20f246840ce805b04ee02b431187090d4e02dc05991a5037245348ae51a5814e17b488590792342067402d8277015a187c38c860b234a469c5ba51a584ee468405385ed221641e402d91a503862d7460291ab15b9469613b91a1014e17b4885907900b646945948abf161e46ae02090a8a34b029c2f6910b20f246840ce805b04ee02b431187090c6e187c38c860b016e02cc8d291a996a6469e02083af00dd46964b191a38582084a8d0d19f07ee0fd488f8c2ea33f154c3b9519d87b62ec28cdd13117ea06dc5be5163a0c62f828add06316411dce2f680a7033a02dc02d85c904522d243b98bbf038207142f88b1d179215348ad83cb019e13345e58bc3076a0fd421c81071fda0e723b9c5ed221608a45d380a7169202dc2e985d105f21dcc8428bcd22b60f2c5e58bc3076a) (ReplayFast.packedGroup 6 0x412458c8b69019e10e481690c7029e14fc4eb4b81975a2e0484d828b05022e3c8a6c223177d426e5c08bff0b961724834c083049200d41ed4bfb864a2fea5c0cbad0b92172c5ff8ff1029a455c0d5807700b62eec5c28bab04fa41a48c0909b170141a65d68bab050a45fa5c0c637014e0cac160906916322e045d44bad97fe020c0a69157035601dc02d85cb0b92453413583db06ce453c8858283175a2e9c02080c316ee02b4042861f0e321854868808ca29f45348a7828122b946161f08bc0a2bb05342f18ba504462f328a7c14d229d45365ff8083029a455c0d5807700b6172c2e4918122ba019c8858afd22ca02b41ee8bad229a0f6a8c0c083014e172405d911d16ed45760a6830d22ea2ffc8ab81ab00ee016c056861f0e3218542f1915ca2e700ec046515d810601dc2e48bbb048a092c1f0803f011a2b8a5ffc45d17fe45745f7828f050a45828aec45d029a3082616c0c1018645745bc4bff829a11746119173176209e48ab81ab00ee016c5ff80ad0182030c5bc8bc52092178c5f74bff829a11740d580a700b6188c384863718422fbc1958327058230b45ff8b9ca2e711740409123043e2e72616c22317b20cec5e24c218bc6308a60bc223174105360a685530a9e2f241178c2c98130cec5f04bff85ba258c838414d984211740a685cb0b9245cc7f883dd0a9e27046048bff0776305a604c3b5075e30225c9c05b07ea426c5c94bc1818602ec5654b9380b61a9c1cc83af1726088c5e0517f974e45e61118b84a2e70a441439161978a457e1118b9ca173172c2e490b8a2bb41245e251598b92020488ec249004e054a46ecad904ca08d6127918082a7020405c4151800201ba0a6c14f02a608d40a68151016a0a4c46e8bf482a32cd4053815117ea0cac19382c1065a40b45be904317c105462e482f911ba2ed40138023049105360a7815100ee016c0a68c2104d60a1c149828d20c62eac8bc8bbf017600ec12790a70111308605385cb0b92308485cc083208f0f6c01480b89843153c2a9845d230a2f12583c24d1061053622e85cb0b920be40a68027004600a405a8249233908d6032823511ba2fd41498b8117c1237605382f90bda2ed211ac065014e172c2e4845d029a08d4594829306560b74583854f1fe230841138b9c846b01940a6845d02a6053c0a88077014e016c2e585c9071e0fd446e8b0720c62fbc05d803b01060f6c1a9808b0c32185c384871b0be6188400b823501592c1e2bb856f0b920a4c2a7832b0a9a0b7427648dd80ca029c0a58bb11756020c3b9c2930171053605382f9029a2bf42f6c081051a02e20a6c2f908ba053c0a88077014e016c1c783f502962ec45bb8083017600ec05c808b04d6429a0a5c5770ade17240409123051a15342a784ec814f029c0a580c3017605345a48ac307c2154c8d9414d91ba172c4ec814d036e02dc2f6814b01861dcc4e88b0705f22fec05d90b917de146c568910b225623742e585c9144e0f9c2aa8beb07762fe2583c0b70bda052c061877313a205340dc81b7157f442c89b49d18796154c5e148dd829602ec3b990b9029a06e40db80c31652237483390bb0ee605340dc85ed0296030c05d88dd20ce442c57e81b716520be422e851b029606e405d8add01862f242e489c707ce155460283bb18591dce0a681b9036e06d40a580bb0bda442c2e585c9160e1dcc89b904705f2277c4e8911f0a36447455f511f985e10e459e50478b9617245fa8b2517f62b4421c83e1208e292a3b9cb07029a06e40db814b0176418c88e8773157d44768aa85e321030f8456e4abfa176308a3b9c5ed2216052c05d814d03722ddc0db906305f206d455f80cf160e027c053907906b61174617851b0ee5418e5fa8ad108ba462255fd07107c22afa5bbcbb5159211748404b07829a06e40da81b70296030c2f6910b0b964564583855322562f245bac43913a12c1e0a580c3029a06e405d88dd8aa62b2c5e483e122e505360a580c3018217b45b5814d20c62dba0a6c14b018202ec56283e116f205341ab83e716e905360a580c101762b141f08b790bda442c5b4814d1706146c04f80a720f22dcc8af82f916fa070c58980cf0ee7016c01f81e1223a08f20a6c14b018245fa0a5c5ed014e02dc2e585c9029605345aa8ff1079646ca0a6c14b0ee6029c2f6910b20f2067405b805b029a23740da81b703722ddc8ae80ad0c421c6c320865b0d6a46441e585c90b9646447f89137223e2c1c067815b05f2458288fcb3d223e2fea8c8cb2d175e2fb488fc0cf05f2056a002c00500dd2c1e5928b2f002a46b246ed11f0bda442c46e919f016e052c5bb832504f21dcc8318ba891bb467c2f68773029645740a680a7221641e40ce805b015a23748318325234246442e485cb1fe2029c2f6910b20f2067402d80ad0c421c6c35a814d160e46b45ec4b0781662c1a8d0c14b17a946462f6910b17512376310871b0d6a196c3209079033a172c2e488dd02b2055c009919105f22fb45fd8ff1235a2fba8c8c6210e361ad41e690ce91bb06742e585c9226e30ac46e8bed22cf3fc48b0c3d117dd23762e585c905f223744ef8ff122b7178c8b04c2b97062fec61582f90496056c0088236a26f46545d546298c5202b20a6c14b0ee6029c2f6910b20f2067405b805b0b9617240a681b703722ca45bb8afd22ba)) (q (ReplayFast.packedGroup 6 0x9d45c345e1963a2f1c08e8af481a3001405385cb0b920a54068806722160a0c2f08a4b13a22b645fd80b90a7a1fd256cd1571855292e141838f2172154c84e45e181a20a0c05385e10352460482490dd14f9178606882832216019c14a80050292029c2e985d10b96172452585e120920c9c195832d05820b744e88325161642e405c807d0fea065c28d874b16f205bc56c4b0b814e2da458c80cf017240b403e816f1591178652580d10506442c0338295000a029c4e885e120ee1e9c58545e197f642e42f080b88f4f172c3d34b0ba2da2eea525c0d10506001405385cb16160cac1608553064a452c525849d1759452e58580d1014e0a0c19582dd2216001403b805b163242e413c8b2f015a30148d38620949701dc2e585c9019e10e4525853f218d2c2e06882832216001403b80a700b6154c58080ad0c421c6c35a914b00ee016c068910b0506154c58080ad00ce001405385cb16161e9e17c87a70171452e5d58bfb217230145f74b0b8c421c6c35a80d10506442c0028077014e42e45858bb08bc317845f75077a21630ae00280a70b961274609c5cb0b92304c5da8c2f1fe20be48b48c1c980b0d6c8d64bd58872041a5b7cbed22ce2fea585c35b079929f60d481ab17e91fce8478c1c81a3034414280a7064e0cec37580050b9617243f990b90aa602e45ce832501021fd428d8b848fe703440028553064a0a14053832706761bac2e585c90fe62f547f88bd9017202043fa851b17511fce0688285014e0c9c19d86eb000a172c2bb856f071e302419284f109ae1fcc05c471d8b0a3f121e8c0a7050a0c9c19d904916dd034600280a70b96172406883d10aa643cc26a917687a3034405385cb07a212745fa43d181a2001403b80a700b6172c2e481ab0aa645d45fd80ad0c421c6c35a84d517da01a47f88bef0bc202e414083d08bc3172c2e4808122961fd226acbfb171e172c2bb856f0b920e3c26b84f10fe21fcc53289dd01720a045d582a3046623e2068c0a70b96034424e85cb0b92154c8ab8c2f07ee0fcc8c9905881a3275c0684175854a0912068c553234206a403b805b0aa645d405680050b961724068838f1fe205d426a82f922b6277a26ac069014e034a0bac1a900ee016c05686210e361ad432d8641000a301400a871c81a345d400280a70b9615dc2b784f120b2034426b87f113ba0be4069c5e302a62ed2068c6210e36196c32081a9000a01dc2e585c9185e29f460282f903c6277c0ac815b046e27742f08c2b0196034c068824b0a6a13547e68b0b02ea41dc5714015802a0f328d9c6a5234f1c6c35a415182a2056a0a9c28102a50f461e88baaa3432e842f18ba4a33f2e146068ac6a33b2b446068baaa3232fec14980a7064e172c2e98fd721b60d4283dc0ad20f6041a8c4c5cb230b3f5c5b951818292067c8598b7305ba0caa7f1c5cb1fc545f616391718a3625d2395c0670e5545ae2e58fd716d5458e2e58fd716d230345625155977630345714c098aee15bc2e48c0895af190432d86b515ad0f2e14883caa1030cbc4dc50638446089c8be414d835201dc0a64ad7835201dc56b4c09850e15342a884ec800b275c0024c05977602048919170970309c413d8b8695fb0a348ac49d78b96029c24e414d819e0b1c8634005829a275c57e8b81000a2fd45d6cc0920c500165d68077035200125d6c0bb2101001661782790b92172c7f88c1307ee016c056861f0e3218540028bc907c22e4c56e40058b92172c7f88c05185e304c1fb827900b602b430f87190c16188c38486a7175a30bc60983f700b62e8426b800507312e064eb8afd176a020c8918ba122aa2e02602c5c90b963fc460983af07ba30128aac0a7050242e257ec14d13ae30bc60e8afd0182030c05d8b7d17922b748248bf5181a2ed428d82f922a9457626789eca2ab172403689c6a29f2e8461785770ade172460984f1226b135c4f64c0d850244d257ec14d13ae307457e8bf5181a418e5d091630be130364eb8c099702029c1428c09064d2bf60a689d7185e0fcc03b805b035209fc05686210e36190432d86b515fa442c56b8bb497ff08f4008815495fb05344eb8c2f07e601dc0d4805b04fe02b4310871b0cb62e8457e8bb50a360be40f1823c95fb275c5d0814d185e0fcc03b81a900b609fc0568afd1703088c5e44afd8102187c38c861513ae01dc2e48281226a091456e824b22e5275e0a680a717fe275c5c08afd181a02ec831828f217130364eb814d17fe2e0457e8bfb04f2455c0d5807700b602b430f87190c2a30342f88bbf1726418a606cbff17022eb6053828321712bf60d5807715fa0a0c8c28afd0506178c8ab827700b602b430f87190c2a2f348aa8b93849e45ca5c0cbff029a2e046068b930176418c1429184972705345ff8b81181a2fec04185cb0b920f6c1b3835304d63fc48ab81ab00ee016c05686230e121a9c8a78285175a2e4c26b9046a29f05345fd805b16522e3c8b58bea981b020c2e585c907b60d9c1a9826b1fe2455c0d5807700b6303405680bb0bc64552606c5e31819426e26785551745303631187090d4e455c02d8c19181a0ebc2478396a08f29545c64bad972e088c5e14b8197fe2bf62e485cb0106029c82349d78b922ffc0a69157035601dc0538bad17f62e048858afd17560a3c19583270be2460416082dd065a) (q (ReplayFast.packedGroup 6 0x2ed255fcabf1679232602d8bb1165e307403c843920f51f965e28ba70a362f322f0cc170b96029c24e80d322ea01b42f0807f20562d842e580a702d2031c1c7909d00b61f9405686230e1218dc57a80d300da45d42f0902b0b9601fc0538169018e2d841c7909d044623223f2c56f071e15dc278807b18462cbc60e90af08721f92464cbc522922c7456c807b218d17860028b63000a275c2f040d3800a029c06988c900ce0a441e58b55178701fc05c48c980da034c3f8807f014e172c0b48025006623245c38b970752137c87a48c980da034c3f8807f014e172c0b480250066088c0368bc320c60ea23f8c0052241034e05385cb0fe201fc0b4802501a60a4405c40d38fe2305c0368b6101a60a344649160982f00140538c058b962f0624e801496c3029c06080c3210e2f02464c35b07de01ec5c085cb00fe029c0b480c72056016c05686210c461c6c38485ef0c6e45fc4648af5962e430c08348c98b9601fc053816901ae031c02d81e3002e00f41118af481a7172c03f80a701a51fc6036800516920014117854f16c11e9e8b7917b174d01b600282bd014e172c2e485530f4e2d3c5fd807f02d200cc8c787a700da0a045d547a78aa6029c3d3910b0506052c46447a7800a029c2e585c90f4e1fc40418ff117cb0f6c5aa803302d11fc63d3855322ea029c2e587f1029612741408005002a289c58587718bc61dc2585c5cb00fe029c0b480c72056001415e805b00f60fcc28d8b8516320b1c08286390df2189405680c101762da481d8ac8944f001400a85cb00fe029c0b480c72056016c5dd8c2f161601e48ab86390df2189451380ac8fe300140538b55179601a40a947a7814e172c24e8553000a029c2e585c90fe2020c1ed8033203e1e9a3f8c553071e45d400282bd014e42743f8814b0502465403c915b0b9601fc0538169018e40ac0028015167a447c5d282c7218e289e06080bb144d052e2e5814a979700148d84bad963240b45b448c9800a0af40538b63217223225aec2c70bf12c2e02d8b3d14ca2e9257ec1ad167a2cbc55fc51b163129961638104944f2e0c81d8ae2937f2eec26b8b848fe300143d3cb630bc3178c5ae43d184f62e120a5c07f01a705a401280b881a34134305406d800a029c2e585c9169e2eac03f908b02d100560d681b1166a40ac5ae4005814e172c2e48005002a030406180d101a62f045b5807d07c230b40a583250bc22e9c28d806c82970a4c821905a81a7034400a80c107a1034606880d302962fec002801501762b441f08bef0a36172c2e4806d80da289a351cb8f17f6172c2bb856f0b9213c45f684d714c9034606880d282a3048417540d3802a030c0a580c101a645ac58540d3802a02ec0a580c122c6467455f80150176467c060916302964554053800502a2416403480d282a3172c2bb856f071e135c27887f101a5052e00a80c3014e154c0a58bbf01a30be400a80050b9601b44df401581a200540a886a3064a17c435a822321991a8e0a8801501a2029c03585d30b9614e414983270656153c85c86a305ae0d447eb8be50f4d1a8e18691910f4e088c3518ba08f4f2f141f88bc882a3005406880050ba6172c2e481510f4e455c35a8afd05f2277c29e8c2f1fae0d345c18b93865e26c257ec0150f4e455c4eb8bf48f4f054400a80a715fa019c1e5829121721e9c5f683ef17dd2bf6053908f1726305c57e4b93802a2bf411186a296df093c45e4afd81a200540538afd20da0fc4615497fa11a25fa57ec01501a20fd44eb8bc882a30054068815122ae1ad43e183f707e6275c3b849d1865e25fa3b8c5cb0b921dc23e1cbbb0102448c81f46b5a10a2f320a8c015014e2bf435a90cf07e2054235ac3f502a3275c5da414b95fa2e9a00ac0d1002a052c0a885f1208d05460a58015014e01ac149832b0a9e054416b8be482a300544e8911a82970054068800500ee016c2e585c90f860544885917b015a188438d86410cb61ad45d68bcb17262dbc8bd87c300ee052a5c9cbcb175a1f0c03b805b002a03440a8910b22f602b4310871b0d6a187c38c8615000a420c5fd8c0517de0f845c98ad0a1072f2c3e1807700b600540688151221645ec05686210e36196c320800502952f2e0a88bad014e442c5dec5cb093a44da5d6c01502a217241488bad177a15342709182977b0a4403387a7800a029c3d34bad8522442c2e4854d09c2461a0a8c015175a05444e88ba513ae178c5d049d1844600520a8c7c3002a03444e8916f02a12eb61118b8e93a300545d691788f8706a40cf918914f90546002807700b602b4310871b0c82196c1118b8f02970be40ad8011049a08da00ac0d1002a052c0a845e1851645620a8c5f1043e2e1a0a5c01501a2153c1498bcb029627443e1414b814e0a4c2e4854d0656153c2bb856f071e13b416b8bbc802b034400a89d7161500560688bbf03520054885829113a22e9c0a8854f076a2f2a00ac0d1177e06a40028077014e016c5c080ad0c421c6c320865b0d6a052c8368afd002a2e9a0a5c0d1177e06a40028077071e052c5d3912b02a2056c1d980cb019e178283bc2f9058e25b2836c5cb0b92420a823c223208d30ae8478bc8975b029c57e4b0b977e46645e6415180ee016c068916f015a188438d86410c3e1c643058231000a44ac0a84ad9979210e458e4a4ba0da) (ReplayFast.packedGroup 6 0x13542aa87af172e2e145d182f90a36457253ec56f0aee13c42e985d10b962e9459e8c190aaa0b1c61884d312e6267489c814f181a065c42345df8af615bc53282eb01a630240e385550bbe27740eb897e94cb15bc0698c090ba615ec0da81c313ae0494171834b00da25fa0bacb9d184642bc53282eb165e0b1c4b982f906222ec40ba898494cb070c85d47af858e1ebc17c8b1889ab172426a8a4b85f245c23b8c005152a0be43b849a9804e264e00f807081a7034c2e48081050244722efc56f0aee13c42e585df174a2e5c5d08ba308ba133c4ce45df8b96177c4ce8993217a447c60c45df8b92117422f8459185e29ec85e89a912e6146428982f785ee177c7e649d7800a2aec464c5e315650f6e5818618864b429c04640d381a60c946028b4e864b423c53e40d3800a172c06985530f860c941ed88c9153a2fbc5fd851b179e04dc24e8883800a2a741c780690b9617245948071009e013484f8abd110523262e589d71191043636f863b0219275e17c857b0ade0bac2e585c913ae292c4ef8abf0a360b1c5d24a4b93ae172c24e89dc944f2774609897f0bc60d1c5f349dd88ba41c41638ba093af0be42e585c912da25d422e851b204d0f6e19285530f8615bc00285770b9213c41ed8a9d17de2e3c5f68bfb00c6135c28d86a313da053c448909f00e10f6e2b785530aee13c419287c30af6034c17582f907b62e745978c23215e0b1c4b943db864a154c1ed87c2937f20ec18a884a8f5f17241638b2d167a2afc89a4771800a17245498a8922fa2aea26acbbb14f2172c2bb856f0b922ebc27889bf12e626744d483d185ee117c22c85df0a32144c7e642bd8af615bc17580050b962a4c5448a9d1fb641da069c3250aa61f0c1e8811f064a154c3e184d5211e0e3c1e880d30b9617243b88bef16e62ca45fd851b21460af4441816f15a11dc6847838f0f8641e44eb877105f2423c2e585c907e6146c3d789df08ba2b5c5be871b0c4202b405e82bd15b9275e17c908f071e172c5c1906721460af4427893182de2b8a26ac3d1023e15bc2bb84f107a2174c2e885c912622fbc5c78bed17f6135426b851b13da053c85088909263172c1ed88c99846178c46443db8b96127417c83db0a36178c8a743db8ade15dc2788c19185e11742aa83da8f8746bc34845e1824a2f621edc5cb05f2178c4ee8ba509a630c21e8c0050b96172454e8aa915760be428d89df211e3f6a1d2c12517c10c962a98bbc857b0134032807081a7034c13b8275171d034e1e88baa814f2f64036c45d17c10016069806d000a029c51340d380da24c4002c0a70b961724002808307b5001603680a70b9617241d2807f02d200c484483a5014e40ac069806d000a0af43e183250fca178481d904f21a220c2318c6f90c6117862f08005057a435c28d90d88f8701b4053902b0b960a4c193832b21620cb4160849d0b9601fc0538169018e40d40b5902b0bc21f0c81681af16f91f0e58981a5166917862f08a4b014e01b43e185e18bc2020c05385cb0b920f6e1ed83a48bc301b42f080a7051e019c5e189d69497029c0368a27851e052a4ebc06d0bc224c605387c3851e0cac16b800516991786036857b0ade17843e1902b16c21fc6498914706760b9a3e1c0c3018201b400291271681178603680a70b9615ec2b785c90bc209ac193832b065a0b043e1807f205640d40b490b105ce05ac01880c7067609245258bac8f8701b4053826b064e00145a2826f21ee2d222f0c5e100da001415e87c30a7a0c923e1c5cb074a01fc0538169004a1dcc03645e1800a0af4069806d074a178414582930fca0c948bf851b22bd17862e5807f014e05a40638031206a05ac815806d00b61724193832b2162092419682c1175a01e4056861f0c461c64384864d0c6e07340828b12874b1fc4069c06d000a029c2bd856f050a0c9c195833b22020b9a036c005014e172c2e480d3169e01fc0b4803321fa00140699103169e172c03f80a702d2031c012803100da2d8415e807b074a2e3c8858bab0f4e146c5fd82910d6a17840d781a1230a2fd22f0c05b0bc202b235ac3ef07962fb22f0c05b0c461c2431b91a302090e96036914d01a701b400280a70b96034c1d2910b0f4e17845e085c90b963fc40418005014e2f942e485cb0106029c35a83db000a029c02d85cb16922c3c83c8b6301860fdc05686230e121a9c7f1835306ce2d4c1d783970872445a35ac00500b640ac5a4907916c6030c1fb80ad0c3e1c643058fe306ce46a22f0c067052241aa1d2c06d074a034a1edc16900660f6a1d2c005014e3f8c019901f2241034e06986b522162f2c2e5807f014e05a401985e1074a1f0c60748c9893a30723e1c06707410e9606986b522162f2c2e5807f014e05a4019806d000a0af43f285e1000a0af48858067074a146c1d08bae874b019c60c822f1862138c1d246b5800a029c2e58bc100da178435a915f20d91ad6069917500da1fc4464823113ae1ad41f987c293af01ec2e5807f014e05a40638b612056016c05686230e1218dc114805b163a29945c348c99616275c51345e181a601b400282bd0bc2442c5e5902b16c22bf42e580a722ca12644644ad9865e0732464cbcb0b9601fc0538169018e40ac1c7909d000a0af402d88c900f602b431187090c6e2afc56c851b223e041a56cc05b17aa))))) (q (q (q (ReplayFast.packedGroup 6 0x465c17b462780be19a22f0c21d17490bde4bf845908be0bdc87d45df8af615bc17585d3069a2e042e485df0bc22d9c5b48b8316260b1c52545e192fe116422f81a900ee0cbc06290fb07922afc02e80ad0c4a1be434585e10a3614642898a79170a0b1c0a689650b3a46aa2f0c1a9174a2eec16390e68bbf17243f2912b22810e962e980d3069a00141d28849152d0f4608683d118421fca1e8c0d30bbe423c1d242f78a32144c17b8964874b034c08683a520be275a1d2c5d3069a17440cb89d7074a2e0c2f18b7c874b172c2e4832f0bc20e9453d8add02de217442583d110c517862e58c2f15c611740b7885c8bbf174c1a68005152e30ac1d2c57b0ade211a171c07d01710af600285c915762a54547851b05f2420211ac8831551043606985c9021a02041468249004e007c0ba8071000a08745494175804e007c0028071152d04360d480d30af615bc2e48175016e15342668235173a2ec415e81b503720bac597810d18390af60028aa90166174c1a6823796f241743ae42358b9205d405b854d0af615bc11a81b503720bac11b82e305f20af409c8ffd03ae25fc22e89dd184e25dc7d9896a85c702cc002905d152908de06988810bc20b8a11ac1750166034c2e9857b0ade0d341d281c305d608d411b82f920ba00145498a97151e2a2419782c712c908de2a7883a846b174c069834d0af615bc0ba85c9016e15341d281c305d625fc2668b81035201dc2e88265032e153c41d82f90bbe08dc5b38235158d08de02f81e3046e083411282c7167108de0f1805f0cb2195436f87090c4e197411e82370792093c86f80ac8bbf15ec2b782eb170e2dac8a485df159520ee5d38b85044a2ee23b8c5d304ca001454a8841152d0e962e980d3069a1dc41d28ba108ba20ea0bac0d3000a05d4554884f110704dc5ec484f97620be45e285d30b960d345bc832f093a172c4d88aef18391d765d88bc50ba623720bac0d3109e220c3ae81750b963f5c22e896d826e2f82498c5d3026e0d223aec5cb1fae034c00282bd1fb6048408045e185f2034c5c081a900ee174c2e585c904ca22442f0824f017e22f43ae88c508ba0f245d080ad03c644fa448c0050b963f6c5b78a8085c7172c7eb8005152e0b8c5e448838b963f5c440cbb508ba040400290b4909f034c2e985cb069a213c5c28b8716ce0be419789b108ba4302427c5cb093a0e92420c005151e08d454047af8c4a02b21d2c05f0ba6034c1a68b81035201dc2e487710f5e210417c8849107611745be832f018a26e41e480ad0c4a1be434590e7074a277241dc5d3069a15ec2b7883a909315ec2b78bc9108f117441dc101107625fa420c0850ba60d342bd856f174e2da45bb89d1020220ee09282ea8f5f174c2e88265032e1ebc17c883b108211745be823515b921062e589b1117a0cbc1278ac49077172c5b58acb179205bc22e884e8f5f172c5d38ac916d22ed40b7832f08ba21723b8c0050b962a5454b8a8f1fb60be45c945e195ba0b8e22e8175826e04062e9857b0ade0b8c1a4897e81a7172406980af016e06740808b4f16ae2d1403d805f04f6154c3e18b63181a09141f98ac30496011419280bd0bc62baa080c0d3016e02bc00285c902ea2a740808771175504060ba855321e62fec8ba80d3171e43245f78005153a04040ce80b30a361ebc2f0913120ba017c03b8ad1017a02b4310871b0cb6094c11c47af836a070c44145e1838e0f6e0028a9d026e2f3a0bac0d3016e02bc002857b0ade17242a9817515522e741ed82eb165e0b1c2f08bb10ee326a412445e1984615dc2b785c905f225d429d89730aaa13a21edc175000a178455441758aa645d406980b7015e17240ba81b907b6303412489a900ee00145498abb151e2a0402f83f3008a135605e90a887b7034c0ba81b90af615bc1ed82eb0aa602cc3b8905d09a91a8e02f914489ab15ec2b782eb0ee2174c2e885c9032e135417c86a30a36261c42a89b922262af2351cba517062b8c59e82c70bbf05bc41d44d58b9617245dd8a79170a2b2458c8b69058e05bc420883b07a221220bac57b0ade0f6c175855302020e3c06980b7015e17240e38175049226a44eb4175a32a0be4513817487b7154c080838f01a602dc05785c9036a070c4eb90a309aa007c026824907b51356059807087b7172c8ca82f907b6304c2f1884f12622e0a1edc5c908ba419c5be8add0a3605bc42a41758b9617244ba896d0a36419a086c2c7019e09ec02f85cb05f2078c4b6820d091e043432c410180ee034c0ce9095181242748ba817517de2e3c5fd8bed21920d6c26b8101164a033c1ed851b233a011400b85ef0e36188435280ad212202f48cd43db8ade2e3c6048bfb17da135c0028a9d0aee13c42e985d10b921a8c4f6845d029e2fd44488bcf03720776098819482032e3c6048bfb17da135c2b7857709e2174c2e885cb020206d48c68b7308ba1a8c28d8bab233a30340b78197110105d62b780d3181215dc27880b7015e15ec2e4817501a630242b7857709e2425403b80b7015e174c2e8857b0b92299417585df037229f426a8231181a09141248197049607743d78847172e2c5c5b3919f06b6033c0b78045017a005c1ed8088908f0b1c2aa822116711ebe3d7884721362e5a423c7af0aaa42f23d7c5cb12e626740a7884689ab15bc2bb84f10b92) (ReplayFast.packedGroup 6 0x5a411ac45d0e96046455e4169976a05a456e41dd802a15bc2bd807105ce0704375903283a31a3c35e417580e20f6a0b4c16f054a1d0c39d407185820054824828500f60cec89d8327216602bc0e2807102d20054142833b064e02cc0ba905d002a0a1419d9053054d05d60028a93000a08842aa8ab682d3303481c84590496007c7ec800515162a3c7ed8a81019e01140b780bd0112055c30a81018e3218fa053c51b0aa64182038c015050a0cec19381c5227605d414a807b061a172c2e48b17161e29d48a98b3520e20fc4153824b014e2c640388275140a08e44ef865d0cc20bec19887090dbe1a4c32a86bb0e4208341e987030b360d841b18562814f001400a913b15120a1419d8327015e26a422c40718aa62afa00ac23517b2005411a8bce802b029c815823500e206cc0a4857b0ade0b9430080152216172c03f8169004a00c410982910749005605381490af615bc815823505ca180408085d3069225fc1e4807103a2172c03f81b302d2031c81d807b0ace05d40ee8b811fae04e400a85c31642041431c86f90c4a02b411b80bf159d08de5e48bc7086a3ed44cc42358202029c0028071026e2aa454e81d180f606cc81a817b02d640ec81580050b962a5c544904515022a14138805d035a010c0e880890c2e1c6c31080ad07e23f5c55941d1800a092c12790ef152901c611b8071014e00141d08a9c80e308dc03380a703a20014554823500e1074611b80a70202442c3d383a100f640ac0028a97216e2a24547805d035a0cbc1e581bf15660fc4056861f0e3219340e843cb800a40ac544805d00f6172c81a816b039a194c37c8625015a0fc424e8ab2846f029c00283cb014e00141e8823715510f460538101205615ec2b782eb0ba60d3411b897f029218041e4807b170240ac0ba807f000a172c5498a97216e2a2454782c7035a0cbc056861f0c461c64384864d0c6e052c54280d715e6059a0a5c0c9020904060808283014e0f440d9814a87a3040405384c517de2f3c0028a9d00ce442c5d5814922060a0c09e8bf30aa60f445fd8bf50a36295a262c101098a029c1d0c23507411316080828300ce029c0028553157623241e8c07f037e02e2080c0a700fe172c08081b302d200c41e884598b921ec21e8c0a7020240ac2bd856f05d6172c03f81b302d200740a4860107a23f641ed41dd83ba2c821edc00515350f4609b800515522a5428d8553157504060538101000a0f2e11b8a9c874b2ea428d8be68203029c815857b0ade0bac08082379fb208d6027807f0ba617442e5911483bb0b1c5c6417580ba017c58b4101829218040028a9315522a3c02f827b00f6068c2a98abb07e6146c54a90ef181a092c54080bd008a0c92053c1012216029c5ab87c307962d541f781dd02ea442c83c8b4f1682068c1e58b5500c22d1c13b8b49018a02b430f87190c9a0cbc0e841dd814e040488581518aa61f0a053c0a7179e029c0a88234814f08d411b81dd026e047c2bd856f05ca25fc86e80a683bb08d411b81dd126108de11b82f903ba08d4080910b000a174c2e58a97074a0f441ed89b10532098445e43db800a3f821e8c1010ba60d241ed801f22160f4403e80670ba60a44130809b03aa02e21edc00507962a9414880670b96084c16d90dd15123f6c5ba8ab287a3001454b85d30b9609947eb8890874b001455d90dd05ed0af60da80b8846f040411a800522162a5409b8ba8846b0404885907900ce00142e985c9046a08dc54e8bef177e2eac15e8bfb0a3601c4027804d213e09848688abd105d0af65df8b73018a067c0028a9d22161e9c2e4829107961ad45f6806106b602b431187090d4e15342a784cd17f20e641d6902317d508de2e98235069a04048858067000a0af411b8aa88743019c03842bd820208d42e9834d057a019c03885d1009a01441f642bda216001454a8a97151e1dc417c82bd065e0f2c552854f156e0f9c4d583ad154108d60808067000a15dc2b782830aa6077411a8a9c83bb154c080828300ce00142bb856f03ba2aa411ac3a10aaa08d20eec1010aa6077403383a1050615541d243a180e200841d043a580ce15dc2b7823589ce264c10a41dda2162c0400285670aee172455d8a9507e6146c17c8ad70e361bdc0ee8aa50aaa151455b84cd07462a8426284bd13d507761f980050aaa15142678ab682eb2d340028137151504360408fca8203034c0808b45043a2d22080c10107b604320a8c005026e2a72086c10101a62fbc03b8b73033e04348798bcf177e2dcc0628b8f00be09bc05686210e36196c5fd8005153a018c0ba80711756006c0a8417584de001454e85d30ba2078c28d82390496093c56881dd2149054603185d30b9201c400f804d04d2091a086cb8f177e153c1128bf88203172c0ba8fd702ea04040028234820304340ba80d3000a04044b68ab2820315ec2b7845d020205444bf42f7800a2322086c0d30ba60d240868175026e275a0bac10d01a62e040d480770ba615ec2b785c9069a0f4405780b702ea2e745e28c2316f2017c19780c5184230740e182eb165e43ec163896505f214f45d891510cd105d61e880b7015e174c069834d021a17241d281c30bbe0914124817516ce08745b54175849615ec2b782eb12fe116422f8b81035201dc0ba832f018a43ec1e485e10a32144c3138a77162e)) (q (ReplayFast.packedGroup 6 0x192e370864a8d131bfc37a46878dfe1bb2334c6ff0d5d17fe39685fe8ccf1a3c37e46658d1e1a82330c6df0df5101e37c84068cb71be436e46598df21b42329c6f90ca517be38d85ee8cab1c6c34e45cf8e52173a322c7270b9d190638f85ce8c7f1c942e746398e46173a2b1c7070ac518de38285628bff1c042b1447d8db211f2203c6bf080d005e2ff80168bf717ec00b45f78bee005a2f9c5f3002d17be2f780168bd717ac00b431b85f206a413b831a8c67033c02e90548327067c0c9462780ce44622e2c58d0b89131e2c784c68427019c109452d8b9214b210dc0670435085e0338216842b019c10a421980ce0862124c08104910906040824084870204121424581020912312c0811f91091e04082468b7f16342df442b8b2210aa236c5cb08d914c62e4853088df172c23744718b9611c2235c5cb08d504560328114813701f404d44cb8b1e132a264c58f099110c62c88430885b164421644298b2210a2217c591085d14be2e4852e8a57172429545c18b1a17022e1c58d0b85058e03f816282c301fc0b0416780fe059a239c5cb08e50e9e03483a680db0f1c0364459810211622fac0050be9188e2d38ffc8c430dac7f2461f80ce3eea30bc005157517860028ab28bbf0014557457b800a2aa22b3c005154914f60028aa08a33001454b44c5800a2a5224ec005152512460028a88891b001454243d3800a2a021e4c00515150e860028a9c814f001455b40018002029c77c8f43074204947b0423798c605cc62440a78002029c74d8ee11e3e01dc0d482f904f6078c11e86610dbe191c79c81211d7e064c08d8e10832701dc065816d02a9029e0c980a702a30f2476a40a783260004053823702a2088c64a4151891a0f4c08d8150846f09c465f8e911d6e030c0d482f9065e08dc6ff811b1dd9123613881e301960a7c0b6822319510f4e1118c62846f05b40a681cc814f064c00082370242029a1d2c30504c108de00081211dd9064e0008193024a3ce20c9c001046e0e941e94191832617640c843d3824a3c921d2c11f07490f461e8816f02da34f21e8cd7302e637c21d2c3a50797049474e43a583c609c41d2829f0196049408c8e18874b049408c83619d8605b470c429f80f206a417c836102a908de0928eec829b01e4329864f0df21c6c32f864117fd00060a680011df23d0c7518f2904de01dc0f180711d92031482f8da7049e05bc11c86610dbe187404480431c3a04c47b04071826e3d82000c0011d363b8478f8e5d00ee0be413d81e307490006038823700023a6472b8d8f017e0b2475d832f02de06a40ee8ae903990006138807903c60a7c71e8d4d03520be405f824f047a198436f861d0c8e398c09b8e4302de02240008154853f078c03c827107a20f2c6af8e87017e093c19782390cb61c6c333829e87a309441e5c1e300f209c417c83a5847a0d8e32e823b8e1218dc0ee423784e23b547488e4f1b0601e40d482f9019e093c11d86610dbe191c0aa816f02e63adc0958dfe80e301c411b8e991cae06a413881dd0c661c64326866505923aec062832f039a05ac89490a4859304dc7924237846e38f412882c9018a3a1a164c2c7035a078c13882511d0e0cbc1b1870905923a721b1c0790ca219740e6823902d6092c85242c980be18dc0a581311bc1094609b8e9c846f078c03c827103520be411e865d0cb61c2438d86370c9e1a1c11b80c504a20b1c14e90e684a3398c09b8e42846f06a40ee8e63026e390c19781cd02da04c46e741dd8352017c163896280e33b547488e4f00f20be40d48071018a3adc09c8f1103ba0be4138823683bb033c02e865d0cc21c2436f86370c8e041c0ad843508a20f2a038ce4f00ba06a476a82f904e207740b590a5046e092c32e865b0e121c6c31b866712c601c409b8eb703cf0cbc14f41dd9c9e033c02e81a905f201e40aa86430c821c2438d86370c9e258c038813715b23ada0a6c3a5029a3b8476a8cbf1d22393c138807905f2016c06181a9019e077416482c306c6056c0aa845108f2079c24a8f1283cf033c03c8b9908b602b411e823b03ce09421e5cfd71e2508de03c8236815b197432d87090e3618dc31080ad020d0d8e17c807904e2191437c865f046f078411e41dd8352016c17c807904e2258c31c86370df21c2432f868904760a64873414d83ba0d8c13d805f00ee06a41e582f903c608f432e865b0cc21c2438d86df0c6e1a1c32390e7046e05344b18e5c829b11440a64237835201dc0ad8237019e39721e5c3c91e3d0ea603483a8829b088c14e832f18fa32a40a68fd71a350f261118cd0815b1234056414d84f61244247814c874b3be47a183a1844633ea1b1cc9504463a6a1b0c23504790bee0dc849a846f09ec0d4807704460a646688c7d05f2033c0ad823b046b280432241dd858e39741118c7c82eb1b7c34641519e72029e1118cec80e33bb41638e6280db00542bd856f00da40ac3f8406d802a01c41919133014e1a4400a828500e2299c2e585c914ba005419581c500d9029e038801514ce029c5d44071802a0a142bd856f00e20b9c0e08327226601c40a880150ade15ec17386eb002a07040b4c28505c5054600a856f0af601c417381c1211e05442e985d1002a41240cb8175050a15bc2bd807105ce070419385cb03ba05a411a8b7c82d3174c2e881970b96) (ReplayFast.packedGroup 6 0x176a038c6df043e01c2047d007066101c636f800100e2023c64a83cb05c60a1413a81e300f2017c05682a7049608e432e90ab20fa44bc128865f1d5607140a68e871bc20c84160814a8cbf0fe42a98eac85c706840b4c2511d0d02b619d8e9c811f023c0568c7d227633b2056cced050a09d40f1833b02d231243f88ca902de02b20b4c33b050a09d40f187f1195205a4056c6eb015905a63f88aa70af61f9412f86fc815b1f0c153408f815a05a413a81e3011e0b8c37a433f89523fda171c16f1d85023e0428285067604c415383d10496023a0b4c137067e0a1413a81e302560a9c1258239227a18743828e18815b0b8c0568169227636820b4c1c100c605a2056c27503c6017c3f9905f1a9a3684142807906760a9c12582390cba41f431982c102620f4405687b11b7902b632f9075019e02b40ab47f3833e069c72147f1836e0cfc142827503c60c8416087f10c650b8e0db8285026e0b8c6d047f18c6a0a9c85587c3849608e2171c06305c501c636f80711d4632541e587c31abe0944743805f058e05346f0804302ee052c36686348f870f2c1288e87058e1fc40b587c301d709d40f1805f0296011c06486350ece42ac07581fb04711fc613a81e3214a092c11c865d20fa1fc41e5c3cb1c791fc602f82c702961f0e6f0814d82623a72038c6df029a01c436e82750de91b76042827503c605bc1e88ca91d920be411e865d20fa077408c8e4280e3078c11b807119f61b7435187f283130a1c153407180e2078c36e86a3031108de042827503c605cc15e8cfb046e0be411e865d20fa077408b8c7c857b01c413a81e305f208f432e907d03ba062608f812b1b9d053636f8275057a06243f887c319f632a417c814d039d1f0e36f81e320be1f0a0c4c2bd0dbe078c0c48cfb053e1a8c06587f398fa045c6314189857a1b7c0f181890f87369c14f86a30196353408c8d3c83130af436f81370fe606241b1cf6103c60a7c0658e18857b000436f827503c601e402f87c3057a1fc41b18cfb18920be403e823d0cba42ac83e912f03ba31f403280b90386346c1fc85531a3d0d8e13a81e320be0d8a15ec7c302d61b7c13a81e30fe633ec62482f900fa08f432e907d03ba31f403282bc8fe71b7c13a81e30fe6369c17c823d0cba41f40ee811f1a991fce13a81e3214a092c11c865d20fa047c09b8f6103ba398a3e1c16b0dbe09d40f180010f861fcc67d8ca905f205b411e8c630cba41f40ee8c7d023633b23f9c27503c61fcc1b1c3631b4d1fce0b582a321491fc60d4819f1d910d8e1e882f9023208f41b18d4c8fcb05ac852809b1952014c0b68c628f87000405b81db05420d1c6d090a519d91d7630a808a8dbf000436f8cbf045a1d723d8c1c506411e9e03281c101711dc617c81a902a91d762aa8f148e3f097c2ed46df9d22000482f86df1d6e3bb46c180bd02de067c76a875d1df20cec14282a7049604c409e81251bfe3c4472780cb00861c7c0448f13038a1bea3aec75d026237fa3aec1e10db91d2e1428743838a02e239dc1c50ee505461aa8396800305440008f388e5b070403287728e53073c04590ad0c9d1c9e25485308e4b18bc30c46e58232398a0a8c15100023b8474d8f1f1b3a09d43728ebf02de02f437ac2530de91b9674d8d9d026e337c372812d1c211b960b980cb007602ec090813b1cba3d540d386e50c32022a372c60f0c5e41f4372806e80030874000472385560bf2047c239227a187404740019d22000476a4151a0be0544770821f19bd1c6e0838feb0bed054682f8151043a1c6a390c58d0bb51c7e21a81cf15d2041a315c10720e618aa38dc0011d211c6620d80ec8dd7067c375471181da1c2631885f68e0f12142ed4705808605cc04446ed8316026a000c0011d6e1bb41148cbe8e0718ac380c0ed0dff104c22746fd87d2176a001c089000608e237dc0cf033e186430d907d0ca604140e682c1065a0c8237cc0890d66186a37bc36507191bd602281e1011227f411c46ed9dda067c0988dff02da0314136824d03c208e4375c65f0d67194c0e740018002360c12780bf0dbe32fc01d8eed024204b409d8e4f1bfe3c440d380cf02e6022435986190c5e41f4372c0ed0882041a370c8ed0c6500060008b9d17363bb4363833d036e076a36fc1371dd91b760b982e88db3049472b46d18c1a1b36856808a8d8f122435fc18b0bb50ba6065829e85c30b842ba82e8815b06bc056400980f60022192c0750649195e13e8656853f09dc14f46bd80f2252a35ac3f121211ace03a8a14829706840a546b180d202e2357c07522e51a9e0028fda8d4317c452a406f80b601ba0aac07702a9023603a808c812301d4048423980f208e20abc07702ad056e03b815a873701841cd439980c20e62044c07501110f3e03d83ce872f01841cb439f80c20e7a1cec0610739056603b8158841b017c106410780ba041a084c05d0211042e02e810a820b017408243cd80f60f32045c0750115023e03a808e857f162c15f44238b12108a210c5890841107e2c4841e847b01e411e45b38b0a16ca2dbc5850b6d10762c4841c8983161c26046778e2219da34ec7110dc9190639086408be71c242f9462f8e1218ba34cc719231517ae38c85ea8d2f1c6435946918d321a5a342c6990d0919c634c86708d1f1b84366468d8dc21b1a345c6e10d61))) (q (q (ReplayFast.packedGroup 6 0x322a3bdc58506323f123acc77b153a0bcc4058aa1016200b4109824b010601f4040823315520cec53a87590e4e14bc2a885470f320be43fa84fb0a02203a3fac2531b551e6601680b1042601f403f87f503fa1e623fac2531a8e35441638d588eb31e743ac87f514fa12145474a7d80fa01fc54d8a7c95531dec2ec80b1015e2aa4195834c8feb12043fa4aa980fa0cf455e82f9157d1dee55d8aa90ef52b0610f821d19912afe129824d1b2d2aa61a18aa88f0b1c9c3c24aa98f0a2a262c785da8ef72a8455d8a8900fa020403f83410ef62aa455ec07d00fe094c1268d548ef70cdc55f814f0ef618fc17c8a7c8ef72a3c552877a8f0b07ec0fe87848c7f020431f8abd02de05cc6f24abd8c7e01f40408d3102da35a2544c08300fe176c2b58a8908e22afc55e877b83f61dea55fc1fb0e792af603e807f029e2b045738177167d2aee05880af01060cac00a47f58fea1d6255bc3ff083d2a96041807f08fe2a92550c48915412ace20f8aaf857e1b2633886c89553354c12b8e94954b10242384aa1860e01f403f81d9032d2a6e54d82c71b9638cc0bb8d46953b02bc0158114953701f403f8e7b1ba605dc6a84a978d121a0231fc07d010201fc6a98e7d02ee375228fc63f0a3d2a0654985b294b301f40408a588feb053c3fa4a7d80fa01fc53e8a8085a316641684a7d94fa37ac0b98d6c95032a047404a858ce22a12168c2d1152b16d4549c6070e2d2a3e015801b01fd2a2e155866e951300ac00d859101fd27be01d806f13de1aba361c6c30c712a1638b85b29503376c0bb8d5894fb05b40b78d3694f705cc6ba4a79851207a410a41ef83de07c42c14a7780be077c2f54a75868e0a9a532c3f306b6135c1cf439d89ae0e72530c0cf13a1297605f80c51871295e0de816094ab166c2f34a4ba1c61c2a4a9cfc70b650b564a98462859b0b342ad82d4944f09bc1398e02942b11741e64a058a360f3a500c1a7019e05524fec285064127b614282a68e33012438c49eb81020a2c05c49df8a5a3fc24eec28f042518b61dc841b0c5a01ba4ebc0c9019e34aa316c62d01d9037e06f88f093a3017483d49b9819205cc4d8c1a702aa450c083499d896216ac2c1499984da07841268238932706ec06e8114930f068483f810a92ff0c647df8fc30bd125d62448099033525b62d4850d0b8125ae06b816092cb1024214496386d60ea24a5c58d1fa124c62bb85da91db16fc2b884c691bb11fc204842a8d9b14cc36648c98b0a1902448c409085d220e1888300910317242ed485d8902164c25483d908d621742954863870a10ba42ec53909161792427c3850991212e33f8ffb21fd20ee221883b083d2126254852a908f12041ec846a908312b401b483b8d1a1fce38a85b48d871b0c20f47f18b2616d23f2c28b064d1f0e38685b48f630dcc260470581fa10ba37cc4ad095600da37ac40908d51bae15180b88dcb4494199417981d205e236fc4430b6918fe344863e8dbb04d40ca46d98952131a181c2ab06051b3603d80790c6d1a8e53085b48cbf441c2da46378946148a30ec28b21e10f460cf80cf08ba00221e5c48108e10d8e26d86870c6d06c60d881a706c506c60d88e37035e3a920d8c1ad035206c471f4363835606a47364361837202e21a2c04300ba02f4171814b05d341cc30a42e382ee0222164c4af0a550af602083af07320344037429f853e3d3c1dc8f48853f0ebc1d98f4c84a336fc26b8db4847b06ec06e8160847706b41638104846f05840b280e108d5000e85690ab000505a655385da81d7114424b407186de0db42c140018dbe0004038821f19a101c6000807101d63aec05e905f1b1d03ae00082c881a7409408240018002087c36f4091868a176a000c0710002325482f8d5f017a05a2000c0710dbe0004069809101d608dc62480bd195233b408d823a846f04c4095829e81d702440758221046d03ae0298fd8812303ac0488c49017a09446544091812208f414fcda1017a3b0a11ec091023e1fc47314091850a078c050809f0676049409b82a707a208f412582390cba198c89e907d0cce024405e8d4d0c66154c10485451b7d024630e8d7300860242075d05f18c609441718ced04a232a419d913b18fa415c075425199da048411dc7f118f90776142814d836e02e2069c0d3029a1b7c038809f03ba33b408d83ca846f155468e41dd82623d8435186e481a7053407286df00e2027c0ee86dd01a631240988da081a7000436f8071013e053407281dd01a608dc676809f01ca077436e816b023208ea11bc7e504be04c455386fc83bb0af432f8cec829b1b7c0f18071013e05340ee823720be08f4065829f1b4e02f4764423d9be202f469e42378dbe01c404f814d06c61b7c0f18071013e053409b81dd99f60ba4631414d83c608dc0a682f9047a197483e81dd04a20b8c0928360846f05ac11b865f0476047c676423b83c608ec1e5465f824204dc1e5c1e319f631f417c81dd221208f211dcda1214a092c11c865d1ec208ec73142e398c605b465442519c8605b46e7414d9c3a05b4764407180e21b7c0a68001044e1554798414d80e23a640008cd1029a3c94142833b024a04c482f82a71cae381c6c781370496069c02181730df23aea0a6c07119a21b7c7948f251d3204c482f8e071b1e010c0b986cd0c6a077436c40ad8682) (ReplayFast.packedGroup 6 0x2b2e774855516c11f5635687d5076a0ecc3bf8b688fab02cc0318b0309363482356c329100e01a403380630d5a2b2c3ea8447166a34447858fa307763eac2aa82231e9d2b2e5b584ef16721ab40348067026a2d8c775855515952dae2778b3900d2018c09a8cea96731ab4059806916063ea42428b3908511ab619488070d5a1f54223844f16d51dfe0338b6e8d5b0ca44038373070a1fec27f8b03077e1ab433490170e2616c43bf8b678ab60afa581c329100e11143ee44ef89de2c0c1da8b6716060ebc57f8063091a1dba1afc2231c150d7603a807b18660f8c63142cb89ae09f484c9097073e004c1af835d218e0b2c16285b116f317fc38546058c0a16c2581c06316063192513c06500c6314c0d0806718b201a463080590aaa153c62d8c69144e03141fb84d7102a0e7c007801313a1205635490971fd642640058106901b134c406881496ef349c1d68d0c901b13e427f880c95e72bcc6624b7580ce018c65b8715843a335a345c68b0e292dce03b84d496df087c11485551dc52da61d98b6896d702cc034849b1f512da65818fae96cf2c0c71744ef816601a424d8e2689d713bc2b884ea95ff00a400c85910b1e0e3457f476f8aaa153c033876f1bf6088c706476f8aaa0f741f383e50bb61dbc5b48d3d1c5a01d41fb8b6696d301ec1f78b6796ce02cc02c802506120c140b081db0446379c6998e151bae00ec13e84d48edf02cc033806500b200946fb8dcd1bfe34bc0618a2707de00ec3b7824b06120c14192816103b6069c0d08e7a8edf019c7018dff016a009c120852f1bea093c28d876e96cf2d9c1118e1496cf2d9c1118e1096cf135c13e83f7016a009c1ad8abd0a22146c12182231c092d8e5b183bb075e3de25b1cf6b076a3dc25b0c2231e692ba610f8ae896af063404d4acf80d2019c7758227159e15547bc4b55804a00640c180fe96a7109c2274b4f80ea00ec04586190c2a41f434c820702091c960bb8724969b2d3474281731ae12d360bb816d1ab92d262408b24968f12144314b458b2617925a0c3d90a552cf612f82a69673102424b4b358652113a597d1b307992cb6188901a96530d6c1e64a61834e2982592c0b3004a23c2590c4990bc11fd63fa85b6963b2c6462b8c3302de315258ccb19187205cc6434b1982ee05b461b472581161c940764b1780c6019463a81a703423234650817f1fbd2b7613e826f19ea154466b47958ffe1e5456e4351860a0a941a8437786ee412a177c5a905de1702589c3fd08390af61aa82bc95c701a40338063197a1f1e1148ede8f771f2422087dc86532c0c19447b7843a087c670479380d2018c69284d71a211e3e1838b0086531eec3c780671e320ca43c9822704463ebc2aa8f568f1f1eec19487930f8e01a403380650f6e394c73a83b305e21e3c3118ae2961f19541bd47958f2a08243ff47b7865210dc3dd879300ce01a4786822704463eb42aa8f508f2701a403280631a42320421b8d1286531f1c05a80b30f6e2c3c17982f106521f3c3c94b0f8f8e087c3dbc0b50166019c17982f10f6e0ca43c983151df91f1e0318b0319e21eec581806500d23e047bb8e65076610dc3e34b038166126a580c5cb20011f3e032806319020b1c67f47bb8f7616f4059806709363bc43dd87cf0166126c2de80690a9e3ddc26b8f888f9f1eec2de80b3089a126c01480190a1614343e787d9101a0e341bc8f6e8f7702d40598b0305e60bc4194879500c61eec3bf831516012c0e059849b160617042d387c916171ffc1ca87dc960701a47bb4b018552167c80587310cee0b3c10f82211a012bf61988af58d221cca579c21d19c52bbe184809904d125d6184897495d71b2487f4ae980ce018c65b82291db12b8e10487ce95bb01a403384fd072a3c3a56bc06900ce2b4625384ec959f01a40318ceb1597088c79b4ac7834e06a480441f38afa16040f94ac586aa0eac1cb4ac3804200a40178035081a10b2560c0cb02e6055a55fc273017e426255ec3cf0a8a198435d415b88ba056a39ec05d035e441214dc06109ae01ec28d81e3053608e433186670a890a6e14d873d0a892aee0c1896a89831c3437184c095670de4554c4a309812a862ac855b15652a6e0db89ea951f0f641f648058612026413247a9862a0cca3cbcf7319ea0ebc7bd4785996e3ba41d78eea88e73b4c776851b1de909563ac87a904aa11cc405476d84ae3622239c4730fc11d3e041807f090611ba31fc5a70b8111ce3cb863f016202bc239849706561d3c18c8f648e9f123c3f646df805a084a239c63f154a11cc2e08481010601f4017801b0a1a0e341f64473815e020c03f8573093611ca12ac797153a18fc3b68aa10dbe2a943a787ed0b0a02c403e8081005a01fc23c814f055e3a5c6ab8e3504aa173c34282ff058e084c74646df8eda2a843a787850fae14d423d85850c821c342cc86df0fc11e163b6808301021e144024a7d8d1a107252cc6410e1a16da407cde91bb205bc69a47f58e1a405c87f463f8c7e1d643b6479980fa02041324759860a29623a0c2a9057d18fe31f87a88e7b1984882463f953a2a843ac80b1005a084c125808103f61e6431f873d196608b41148ed70aaa3b4239ec0b100fa020410f8ac118e230f419d8a75199a3274163816f0e8118fe09b81310c7e1cf23ccc01b010201fc745821f1fb2)) (q (ReplayFast.packedGroup 6 0xeec1ba82050c321e8c6dc85550446366a102c03d00d2019402c8223040a39dc2aa8e5a840b41f4064814b040a17ca37dc0b5016601a40328daf1cde3a9c3d180c90df618647c6907d04751d4e072806900ca163c2ea8b0716562ff456a819b019205dc39283790ea5201e03483e707d22e042c8858d17fa0ee42278c108ff70d7403480630ace0a6c0338b950ff61bf46c047fb818200f4345462b8ff618ac1ae829b018201a403388071b0205dc0e74807843e0d723fdc35d0bb2175c03480630ace02d456787e9015a2cf2315c35d0536030401e864f215a01a403185670bae176431582e304962b3c3ed87e9843e2b8a3edc0b5015a0a9a315c06900ce360411182271b3615546dc435d80c601a40328c7b053633ac1ae862b194e068406481070c6a018c0348ca70fd21f6c0218049188e0f9c68247dba15a018c034806518f603240338cbd00b21e8c62383e71a0a0f843fd8d0f199e0d5c3ed47fb8032026c033806900c632f412d821d19b91e8e0bb87a28fd342b4031806900ca31ec65380c900ce32f407280b500b2009c0b589750f76311c1f383e11a0a343c02483570fb6090466747db80f2078c2f747bb80861e8e05e808a8c5701a4031862b02763442315c7bb00c601a4032843f01ca02cc01287fb0c56311c3d18c9302c605f40a047a381ca1fec3f487490fb6053c3d147e980c601a4032862b188e10fc072814100c601a455185670d8d18ae031806900ca31ec0648b251926069c31587e88ff710fc46e87d28fd3010c0b980ec8f2b18bc3214729816600940bf81608d1705dc39445bb808613be05e872487873fdc2be842e86bb0a6c031806919d6039427787fb06ba140c68a435d80d2018c0328c7b06ba344467584f30b7a0f0c40386690b2e1c4c2d844ef80d2018c0328c7b06ba344405984ef089e12141c2842f0812125c3f4848f1a2513be2de85bb05e22b5c3ca435f8b621a2c1e0435d886a0b2e2228329100d0a6e034806309de0b2c1ae835f05362aac0318a27026a317a513ca2700c60eb409a8c66944f0194031813b026a314c62b8439144d0a6e1af835d09de01a4033806500c601641ed8a9918ba33ac65b8c7519d20fd459c81af08720d542a7855515ba1e5c66b84d7073e1aac55f8c4107d20f842ed8ced16160a6c12e8cca957f01d413780bf0c512aae09a8c608fef09bc3fb4a65891602cc0328063005200942e584911fc6407c21c86a70fb51fde13a8cc886bf0b2c034806706be1fdc77581351bf91fde3fb83bb06be0b2c5678069026a38a42aa82231c1d023612b808c8fef01a41ae835f1ed60b2c09a8e208fcf129c7fb476f84de13521afc3af06ba01a4033835f15962d8a1afc2cb06ba0ebc1da8135000a2bfc3b78e2286bb0d7c165813506b912360328063034a06bc63643bf8d220cc21aec063091a0efc583837309de01941ae843918a60ed43b78dd086bb018c24684ef077e2c1c1b9835d076a1dbc3f347ef816a02b438f82a68fcf0d741fa806700ca38046e883dd07ce06bc7158d4306b61f9c5328e310aa6088c70947e7817601ec0338e01016a016401386a5212e469c8569099079e1abc13a85110496090c704435d80c60fd4033806500b2314c62c835d07ba0f9c0d78c6318660d6c3f38c6709a61ad435291a7079a114422e8b2518a91f9e031806718b201642a7855518d2316c5329097157d0efe16584ef09160d7c034813507ba38943f383e5084a11ac226838506e610fc55587ef0fee13fc2db868b077d2aae034845d164a377a3f3c135089e018c0348c6100ce37f42de82271c510d7e1af806300d22b3c675435f86be0f9403184ef0fce317403183dd19da2c1c5558cf30aaa2dd2555c35b00c6019463a8067196e0fd41ed805909a61ad435291a7079a11746468b550bb51f9e27783f507ce019c03283b50e72399c7798da3035e10e405d87e704463cfa3f3c0671de6019473383dd1efe01642a98f8b04fa205453247398aaa2ba21afc063059601a4033842718ba385c6fc83b51c3615541af42cb96d613bc39c82ca8fc716cc3c9d019057d1ce63c987390efd1e4e39c80670f260ed47ac82231e351e4e39c806900ce3d3c1118f0a8e731f741d9806900ce019421a8e5b04463932165c4ef00d2018c1658ceb16c233ba165cb7d16d613bc1658b6100d201940318b6e859701a4033806500c633846888c7f19820fd40d784390596089469142cb8e72018c55580671982019463f80691a220164279854f025a34943c98cab0fc6031431182cb0fcd2e0603480630ace176a5bec4ef00d201940318c6116ae314a5b5c4ef16d601a403380650aaa154c2758b7d076a0ecc78d8e791f6210e426b87e296fb01a40338b7d077a087c7854b7d80d2019c10f8f0e96d701a403280630aaa154c5b58d1116df31ec21a87dc96d7019c03484eb00ca018c5b08c7f19821e4c21c87e296c310cc3ee4b5788721f725a9ca4b0e1d2c2e00c8b56950b2a143a043c58cd20f12583c02900322c0e2c8858f07192ade58384c48fab019c03180291fc61c56036857a8d5b11dc55b44ef8d5a2c2c27786ad0faa2d4c581806700c62d8465b85550e292d863ea813509dd2d4e581832900c62d4c09a8b3999e60eb46744b03865201a4581813516a62d8a581c02900322c0c213850707192c0e1d78067026a) (q (ReplayFast.packedGroup 6 0xcdc05a80b3064d0dd60148fe30e7108ee064806300b20dd41aa83ad047602ac05480a107ee1c0424b85ef07a232bc2a78cb08bdf018c671854f19c915ee2a78cc6892f018c680854f1a050f460598063004a0cbc0e6816b02ee05b40b083e1186d0dd6064806700c6016465d8ca519b633dc13781a1018a0cbc38081cd02ee0dd2121c205068600140b480ad031604ec14d80c900ce018c02c824307a20fbc1ad823b1976329466d8cf704de06840628b5c84770324033806300b2012424b8c9b0476328a24bc0490192019c0318059092e336465a823b84761fec31a449783420eb406480e50166019c0318059018a15ec6628cb90b7a0cbc138873f0e0210e40e68cc302ee113c24b8c3b07d222422bdc0c503420324059805904de17e439f843909361f3a1e8c06700c601646548cbf1a0e337c67d81a1075a031413782c71a3a17e41fb854f1a3d090e1028343000a05a4056818b02760a6c064806700c601641218ca9197e341c66f81a106aa0124062826f0ff61bfa121c18b040a0d0c0028169015a04ec14d80c9016a02cc031805907de0d6c2bd83370e8e18ac1e8804906420b041218635029618cc643424380b2469c2f783cf0a22090c0f0806700c6077c6594243816a009c12e824287a30fbc06480b300ce018c65d8ca519b632440d080c504de05b400483d108a2125c68547478bb20fb239fc1a1018a27422bdc205031615ec1a1800502760a6c031873f07da12242408485164a2c643a3832908721d223a3c44f06851cfe1f485db0e4b16442c6844e8af702d405990db002905a6031802900f605a47f1857a82d31cfc392807b00c60fa41f081688e7f1c9403d807500c629fc1e98c490e730f7c2ed472580ee01d403c80b50166018c01280270e4a30dc61e824106120582392c07700f6018c31583e119291bfe31a86ff225d1c0e06486990e051c06328864d20fa1a6437fc393020d02b6002834303160814056829a84bf3fb41cf40ad827601a403380630aaa1c042a984eb16ee02b42ec8b01164a12241f48b190eaa133c26b8cc4815b018c2aa87010aa6019c03484eb02761bfc3ea80e50bb602b422683290e7e10e439c87db12ea03a43a440ad8faa018c38080ad0fb602cc031802504960c2412f82f502c20b0458c83450eb614146274701956a0eb454f46ff80c632941d68555195d00160028205076a0d0c0c5813b00ce087c75c855504523ac2002c205076a0ebc14d803d0192016406081a1000a0f941f483df0e02088c37f8d991e9605dc1f78b4e800b087c00246ff8342030406485550aa636cc7d2817707ee2d3a002c205076a0ebc14d834303160684060803d00ce001437f868b1b0d1bfe060803d0192019c2de8555045235e437f87248e03019c02c8f051afe153c2aa80750f463c1c76e861507ee09cc34c40058342030401e80050192019c02c83e707c23c145c88f030b7a153c3f785db00f60fbc7838edd0c5609cc747912f02da1d9c380473f8fa60e543ec47398ef20e543c3472982ee05b46b04343840a0d0c1d9877f040a2d5c1a183b516d10d0e1a18205086e1f7237dc6950d7f441c387437587c231121a1c29b01ca0194031814100c62ab40338cc10bbe062c14d8375067a0d0c67e85db058e0bb40ec84850f221cfc074877486eb018c10280b30536076c3a98375189601d40218aad00ce33042ef80c9016a016401386bf1a423f5c22885db02fe0c2464b8241034e2b04669864320ea078c83e85f70722041a35fcb5704090dd60318aad0bbe1afa0c5c7390e52062c31e86ab040a018c67483551672019463a8067196e02cc034854f0f2e0fdc26b839f0872126c678418b840a018c03487290e722ce437d854f0f2e0fdc2aa8cd700ce32dc56e806518ea0a6c064823b19ce33a40248a9907b602cc02c818b188201d41ba80bf07be176c19c8b1703b61a640b5875c83170fa42ed818b06723f7a1bac20500c61ce467683ef00f60a6c3948ce900920d5459c806518ea03240338cb715320f6c02c8085100e0fb42ec8add0aaa0dd466b8c8d017e069c89747298536018c032873918ea03240338cb715320f6c102805907ce310402183dd07ca33b41f7835b0416328440386350e8e069c64687290bb5201e03a806700c632dc02c87fb83be17ba3a3c73900c6016414d8067196e019463a8a9907ce310410283dd19da0fbc1ad820b194203240838437087233bc67883291fae113c20483cb0e522c02105c04300ea03240d087a3017a186430a907d0be61a6410581048e731ce410283b500ce087c779435d835e10e40834205840a2b3c1ae4205840a1d1c1ae445388a6055a3f4c2231e1d1d1e3a387e88113095c04447f386f211047d147478fe615543a347f3868e1d4c03480630ace02cc2ed81db061202d453a4753816612240ed474780d22c1c60a83bb17f908161ae8069040a1d1c75e806900ce3ad411385551d951d1e1ae820500d2019c1118eb48d1f0c445a9443b8b2e10ec34787f28e6f02d405983208df70a6c072806500c604fa315c0b3004a06140b04205816a02cc0348065040a06840d18e611cd218ac19b83268c5708140d0806500d2067c71d806500d22cac031856706eb2d242ed420586ba0a6c060803d016601a4012862b0ff6201c3a98b81090a122424083e502c62d3439b87470df6) (ReplayFast.packedGroup 6 0x287a547c50512452a2e2d48a5694f7110c43d4a7583920cd2532c4ff0c4929760fe889694af0bc42e04a4b894a14ec28e437186e20d9c2644a3d949628f23e7caa10f9d29467e385b68d5f129c28384c688431abc2104a4b888a286a3d1c50b0f451a8e2c586a28f9314cc3204005800a1f22513cd591aca178c6b14705890a0e1c382465f8cfe164c32f49b1860a1c824c3c44514a125fe019903692d702dc8344869851606f4193430382920c0a41dc0e5057d206e87685b4901b110c52646378a6618da403c59f062a179a3ffc0e502920662004c4a50b2a00223fdc58b15151fde188870f1ffe1c8a3f7d0ff20321c3a3eec28d20d11f6e0f884c68fb30c343eac305054a0bb41a446bf8d7e1cc23e9c44314a103760dd80dd02c51f3e2da86b58e1a405c36086b48d931b2420f47c78c8218e43868ffb16ce16ca3ddc509094e1e8e2d384e68f2f11044a3479389fe2d4a3b7c3fd0edd1e462998a088f0f292c2da44d9872a13623bfc50d098d1496252853b0a491de61bc8ff28eeb3f94278477387ba132205ac0b5006d1dbe074859710751d7633882be8eb70aa407487931f7d1d563728fbe8ea70e2426447498b0a16244a247478c821c34387473f87ba132a39cc05d130d1cde7ec81408e533f6409f470383d20a24124470181ae03fa0edc1b303b51bfe29d89e48d7b44442f346b5883e1abe2b082be8d170bd45ed462b87e62af2194c59f12fd009e27a8026811303140444019817a006213ec5970651023603e827c808b0114046415b8356056a312c533156517be2408a8e873b0fdc1ce457b819e26c2171c04305c5159e13b86bc89df018435a4067837e019a0b4c1bf02d1135602187a289830c5480544978372076a0a5c05d0295124605d86ae891b172c0b380330b92059481b81bd002902ce059806300d2159c2e58a65164110f6144862487a301dc03c8302873715cc2df4375850608621a3c34703b50d0e2c082e6866f0d541cd432988860ff421e42cb8e5229ec744429b92722864074886884fb018c3b94243881211b211dc1bf12d5081625980368317137c1d440e181c211a447840eb843e1f1a033c4670931016602c881b03fe20aa02cc1fb03fa20da013c595094213042d9400996f216ca002c06700ca08140028009004e0ecc1da8e511cf215541118e5e804f01940318c7f0fba10cc165400980ca018c002818b040a00240138059027631b202cc3af01d6019409d83e51c81009e004806500c6001424882050536009c01e83af076a08ec12185db00ca019c02c8481164a0f941ef8e4b1ce6352c71c8e710aaa01d41f7876f1cb1090e1f480eb875e08ec13e402785360014032806301d630d4021807500ce31bc0048205016a016401387a30c2a1a5c12183e509020f7c63c8b2518fa0d541d68c6b07de0f3c64184d50a22155412487f68487018c0328a870485082e244819a81d70014004806300ca2a1c24886fc801300140c58205053602cc033806500c604ec1948373075e01241d68c6f18da320c2aa854f18e63214062826f07ee03ac31583e118d631f4065816d033e002422e845109323202075c06300ca019c637855518e609bc63680c501d6176402c8c3507da05dc26a820b18d61234592846719010ca60c5813b00ca018c0028205053602d40338059004e0ca46378c6d01d631e41f383dd186a31f402183ef06b61e8c30a8697079a0f3c2288511164a31ac26a8275049231c2044c17701110ca603283b500ce0ca410f8e54865301940338555043e08a4723427d80ca018c121c4910bb508ee0328b07164d082e031806500ce31bc02c855518e609bc89790ad011103ae05a806500c6009c03c807518e230d412e8240815b121421740ab88ee0ffc20e40298bca3f0c2da401980861a2a002c3430536062c1028005015a082c09d823b005200641c6844d01d60064014838d082603240338063008602ac2778c9a81570214059806300b202ac65483ef04fa0ca464f8a5d048606bc24d8cac865301a403380630aaa154c65784eb101909f6137827d193e154c658423b847604ec034806700c601641c283290aaa154c2758337015632bc26987fe866f019c0218063066d0ca6021806700c60ca419bcc9b034202f43454329810a018c02c80ab193e32a452e826f07de090c0d78b34848701640558043010a01d40648063004a17e437f82c7215a328c045816b14ae2c62055c04300ea03240d080bd01561e8a11dc13b01d70324059806700c601641f38c49187230ec03d83ef06b6068411d8c3f018a09bc39f86ff0872469c62680eb079908ee031806707ce30ec0348555189e154c26984eb0ffd082e1ee80ac81571864856907d0dfe041c0558391041505a62338162815b00141a1818b02760a6c064820500ce018c02c80ad02d2090c11d83d103420f841948cbb19b6311413780c502ee1eec85686fe86530f840d080c900c601641aa8049075a125c2458329066e02ac05083f70dfe42b43d18c4f0a9e314219bc3e103420324033806300b215ec61d8c3f14fe09bc06283750bf20cdc16087368af70684033806300b205dc05e820b0e06331465a82730af5125e024835500ce018c02c849708720e4c626820b1985125e0d080c900ce018c0838635215a1e8c61d8c3f189a09bc1fa873e87a308ec0318a8d06ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5c107815d889e05742634317866a1cfc0148acf0912051c1f6837315c20c5c376c44f1eb2095c6e143178fe21c3436088f9179a232a107c8d317c905762568247151e3c841298d9e805313cc39f85070dda0574245802916a60c4437f415d8dda2b8427985b70e1a43e439f8507000a0cd424481470b1e0c5c2e5874f168a23ec1f68bad08de0e041c4854f0bb6113c0a4815d02fe00dc5ce80b917d6083c0f9823111061bfa47dc3170dda13cc39f83350912051c1ee854f11f629525cec32317d923ee2db87170d221324256844f048e23ec5ce85e306622a3e12682571b2129562db870d21f213242be846d029222fc55b82ab113923ee6e082571ead229e18a8311114d0c5e37684f30b6e1c5c34885070e7e0cd42448147151e0fb41b9854f11f2113c47d81c9062d23ee5f58bfb061a178c5f948f98b6e1c2c7e0870d0d822f3445e88f911f629525e6c0ab11c52ade18882fe951f1cfc56746ed95c21bb2463c519156e0052376c6ed12551cfe36c873f0ee7153c424473f89521dca315c0b1054d0cd63578ae10912051c39f82a704d602c461183ed0746408c2aa8381000a06244638c2b052a1fc438b8691066a0724227862b179a210239fc5550e7d231e3578ae1031227b4418855517ce231c0fd8a8e97cf126c2278be6968b057c5a24c2b85020912336c5db0cda065a613c49b08dd308e57084a9054e308614082870a5930761408240983313ec5164831816e0a9a127d0391062093c2624ae1860e051c2c784890bb615dc26481d9016702cc0cb819b00fe303c06b8ae100ae00541b3c367006d305e4e084471395218e1048a42867b03240834195854a09a20a3c1470b1e0c1c0ca84870bb6417c1ed8c17067a3f9c2bc84870302218a60bc58f060e121c2ed83e1002906560a384890329304e14582488677240c0fd895c832b0c1c82f858f0bb615dc1ed84c907c6005419d833d0a32305c6098194956f17248188ab6982f0f8c00a85c9181e02641238ab6982704d455585de981f00d4018903d12633f8c00a440d800a10320a3c14707ce303c243858f1262132259cc4091671303e0a3848707ce0634606c42f0afa1322604cb5514bd2f360788bcc980b061c2ed48fb91f614ec47c47498b161d225ffc28f04292fee38783bf0e2d2fd605b849a918f234c4634bef8a3629c2376c1fb1199051e244858f07ce13242bb8095013212b45fa905f00fa176c0c686ed089e2fbc0a3803697f30c441994bf587ce2da25f9cecd1f360cbc7ab4bed85ea2fb25f7c06502812fb67b18f810bc63e125f5cecf1eb60cbc38e4be589f6236a4c4c5ab1186160a4bbc97713112e3e1888966921300f4037462b9f0a3e0c7938f751efa0d6c267851b0c55234e28284fd12112316298854904811a3e347802891870adc5f2468f91a61a3c461853b1189234e5c788d2828f051c5e6c2f502220502004c585001126b65e689ac97cf3ec47ce85e31f5d2f9615c803684473d1c68082231dfd2f861488214937702dc2a640298b2600a24c4c9bb063226225eac3110bd2444418046ff8dfe279a5e6c229043a32da5e5ccf31e7e088c7794bc98802123c8094bc7833606640e988f08d7f122c35f4bc58226050235ec3110d7a0c025e0c31121252efe5078bbd93f2111c4f94bbb9ec63cec1978ec497730c4417e4bb19472123c51f49ad9db2087c66b497b935a0c644bd4977862a0c444bb47318cee1cc206cc0d901b6160a48ac9151db2089c66b4baf89120fb25d6c48308d52eae15582a912dd2ea62c783090da717243694ba784123fd252ac31114a92e961048a6e968b10442364915844a08bc65b490f921e0c6448a46bf8d7e2d1246bc8e3088e110c46b4ba386f22bfa5d0c231078e148a28ec4a30a390efe14c83be973b3d6c12b8dc497372bd42f344b1949a11145154205896208123c3c5930f0d2e6634b86148f8716643e14b978a6e14cc4744b958de20f1c31b4b938b4e142c2e045638b4a0aa42b1465b8f5e196c24942d58b3a100424782d50bd1082e04a820a972312243904b8f8a76234226dc20909b52e1e03883a88ecf1d9c35246dd82761b72302c5970c0a3fca5c2c29104252e0e1b984ca97030aa42cc82ce96fb11dc52f4b7985320cc25bbc95d16eb24dc223893e96df2644223898c96d711dc5014aab96de2aac5b54b6f9472291c2228a1696d728c42208a5296d312ac2644a598b0a2962337c58b0cdd2d9e81b83ec96c7165c2cc899495d303e4574483b87f6158441d4afd95fa179a5b0c48f16892d76403831515f920ee41d842e96af16a42269010896716ac259858296ab123c5294b4f94be11e44454b358afa15cc59a4b49906a11e44a64b3d890a2ce607c842e966b08442784b2b887e16da56ecadd14b52c9e7e385b0964b129c2838ff6964318842754b19888a251a58bca3f08f221d2585d0150b65254e2998953155129d614a8a74960f14dc32046e78dce2aa253ec3790c4a1b9e53e86e695c711ec5714aff9fd22aa2574c1d903352b8e23b887e8f870aa489687c295bb123c5264ad788ee253256ac5650ad2139a567c371206d2abe55784229597007c31346c988820ff43644ac184120e5476f4abf8a6614d444f44d9894a14ec26c4abd8a0a285a420c4cb098e0e244204ab387fa1b243a0496d85e225b2555c443088e) (ReplayFast.packedGroup 6 0x86c057832b02b60e640d8879c8733020c04085308363204c3d984d3063232e20adca9d016200b410d80810a2215340ad81b10732134c3cd83190f590e66659851b198d06c6666851b1a05056e058802d0436020c67d8c7d197e324c163879a810f02c4057808702b616ac195415b810e02c405784f30656295c405415982de073a043c7bb00c2020c03e8073010201fc3c48d0f153a13bc59781b1073231ac61a8c71190231f422e83f506b60f3413b845d05f21aec35c81d1227a41d4314815b02b2021c00885668733343c68b8a9d09de06b42668061010601f4039808100fe1f8468d8c4d193233541f782f904ee0e64352909720a2426450080bd02e632b40968c648733020c68d835b07de00bc00d84f3073e0e6421b83ad15c2342c226838c8fc310e43f044ef899a020c03f8cfb191e2cbc63b84ef19fd2cbe057849a89df0d6c1f7845d165e13ba68bc5a709e61702687c5a709e6295a3c4c78903fe204240cc31519cd1eee40c880b09e6169c2e082f1016200b410987ba999f345c2688cbc903302c401682150f77088465e475d8e4e020466780831a1e345c28d88190f76204a15dc03500660aea374c485070a30322adcaa912a61ba42ad875c9a47214423d89ca9a3f00cc2078d1d879631842354b27964e2aa2689c4ff14c91c9e04080830e4d0e2e1c584c8973712b442742ad86222e6c5fc40e7855a039c15f4c3998722fe2686c25b2149341e2338fd6821303240844b1b8aaa2c6a682c58d0b222aaa676cb0f0c1933964ab8ce383fa2272670c1ff03f623fa66fc6070ddd336e0bb80588d9f41343674cd78b1e1644668ca41199707fc49f40d181a2310249ad0ad09a9245e50b80e910cd20ce48b8833029e24d2664c1ad067924ee2c68591143a24ec074886e95ff14cc57f4cc5911603a45234cc38b1a16445bb858f1206080453646f78b1e164437b4cbba34e0f3261ec049187932c6257852c89b7168c26d4caf98ae0dd42ab423b879608ec2354cab890a0e142144a938632166427d8c2f15261c3a617c209185d2bce579821f04523b9263dc05b18f532a62e98261118d31ee02e806118f5329e115821d1989328e2c885cb08fe176a44ac8c103fe2252532ca65088e2c9a641c319055e0bf21b3c4af06cd25866518961190532962a382c8994705dc6414ca19ebe134c77349b7936e0c644c24c9f851a092264ec5a304122fca33dcfbd061e19ea64dcc9b1e7e08747794c9b8456088476c4c97890a10c264ac58908f61902649cc931e12133c78b4c9389a613447d34c91992205cc0b68d6e9923356c0bb8e82990b321469d4c8d9fca00847ec4c8b9a7e378c0b78df2990f37740b78dec990b37bc0b78dde990735ac0b68d5698f30eac20d886492c305cc73f491383f607f44b048939126244c639c1fb1165224e0ff81fd11251b7e36f80b898df00fc0374107819e041a636c0cf02ad31a6183819683d307a42708214879312341e44c67807601ba631c3c708d50bfe15782fe98c306fc0b04c5f80f201dc6a94c5d908608244434509894e1424263428983d20a2410942d380ba017c1694c5b87b20f2a62bc29104311f3e074847b0f9d1f0e2c587c28bcb165429d85e4985b172c616434f8b921c820ebc1d7063e0d3a62ac4790c81314e18290ea97d7110c5f587f098a311747464c4f89ae13447bc4bc383662f0a625c357009617da624c1eb042d2a3e01e80cb02da03040ab8a8f00dd311e0d78435067931161fa8ac48e87018c3a149df86d63fc44ef84af075131061f7835b072d30fe065819f02ad0906122824103e214aa316c03d0c590ce619c85da987b0d541d5841b06f50ba626a82e9029530ee254852c987330e4349424388fe090a61cd0f9186130de074874098630aac17f4c2f855e0b3a616c4830e411cc640387311fe930ae15585fe9847405c15585ff0c8211d441d4bfb996e135c6754bf3855e0c3c1674bed854a155a5f5c70d0d822c4a044c04301112c5e04c8bae8a3b14cc28e4ae395c62c5a3eec5270fb92aa62998aa8811b07140464045817e0112171c0bd05c52d162418b4492cb11fc4b24be78b0a44322fcc05d0bf12b1e0cf8ac6902b017440a4be583420cf2530c07714c12c1e2c38b06979b0a8405c4b9d81d243fa372c6e50b6528f614383608fa71f4c51e4b6f80fa020c1f64b3980fe020c2384ae19f5e3ea41da8d20870712ac1c18ff6816b02c405a4acfa0920052547d0510c1929560e2832691f716ac27648f996de26922a5c4ad098d0f4e3ed8248866b151c2a5824885730ae447841479dce087c67340298052051c24483090b1e234c19a83891fb20f4c01885db0b9602cc1ed812d178d234e133826909920a8c25684a904911db649f80ab12990f4e133826905460922014c029087e12241e9838508521d3e2be884e87a72aac014424f8a32093c1e9473f85562ada37fc0ab11950dc61c28b2486cf151c2964029805212240a38367070a0fb41b88b3916cd1bb612687228d1f12a442743678952213c014433b84621c8a19ac5c9151100a6014833a862f0c445bc420f8eda3c720aec08306cd00a63578317041e00a439f8335028e057218bcae10e7e00a419a8147062e122c376868e862f0c5c01486ff175a15f426346ff89120c5c5a280050e9e00a41b88840862f00a439f8335028e)) (q (ReplayFast.packedGroup 6 0x183c03786b300a9021e0d182a50b1a0a6c17a82c1007e021c37b810a8237046c16d8346836f0484152858d05360bd403580e502822f14032802a82430a6c2c682a5024204ec09682f50582008c12d824b08862c145788ae5010e07840db816b02fa2b9c2bd82f915f60b5c1a3c21f15d906de1a381db033a06dc573810b15f6177631a90ab0acd110e14d858d054a048409d82f50582008c12d824b1a0a2ecc59881e1019217740828635215602641a381db036e2d642b38bf0853708b42aa8be280471a2c12580230aaa08b456f405380a603fa087c58f0b2224ec280829a8057175c375815300fa099a012c033003a163c2c8838d08860094087812d0dc200ac1168555180d1b8606081dd8aaa1e22015c2a50b1a009417a82c1021e035c06a844300560772359c295163500ae116802a83bb0a942c6802505ea0b04087813501ae03542218b590d162cc43708c6e80570ee4637860b20e6155459b863316bd0096012802b0dd6043c06a8b1f01ae2d2c2218025005600c42ea856b05461d740e281dd17be11b45b680c10f3a2f443c686b30c16077c8398b8b0c660b04313479d8066007458146b38886009401582a30062043c06a80d716961d740ee8b6d01822c7c03b803f00b6031c019878d0c16184483985eb0d660d741ab816f17a62f5c56683a91fe2096c1b3478d8d1631ba359c1a70d651d762b2856d05ca084c10f8b8a8def3fac2aa861100aa01ba087c6f70ada15ac08780e3037a0a942c6844300d606cc09f82f5058206fc06385550aa601543ae860b18de03043c4c22d16fd1d760ce9073020a2cec59185e316651bde012802b0dd51a2e2aa80548bbb06b410f8bf105ae2e7a25ec58d0d15110e00e8fd90979021e221858d010e335a221c58f0b1a335c22181ff14d912f606382a5003a0c940888a8705820a8c2aa80550bba2a340d081051fd62ad42a9805d0b1e00cc2b485650b1a16441c68a9f097a24e451a87cd03ea13ec6258a33154e188427345dd8aa62ae42aa8ab50b1e00740198025005616342c8829503920d84558838d153e12f44fa8a351432177440d844314410c962c682f51531021e221895c80ab0a943ae8055010e15a42b2856d0bae154c2738325180e2ff41d883b518062a7c09e905f024e1e82192c055204616342c8844f064a16342c88aab18220ed45564325956a30541d98c28810f163417a879b17a62f441da9023153101563ae85690aca163415182a50aa6015417a8bd10dee0e8c00f808680ab1e74646875d064a01541168a9e864b32343ae832516b62a7a192c2c10eba2d6c3108ad318020c943ce83bd05460004358875d0f4e06f43c6878916b618cc5a843258f3a0a8c2a9875d04960c945ad8c0a864b00ec05d805b00021ac40ce83f3064a09fc5ad8be88f3b1d742b485d70546301c37b80550aa60f7400f852b0492099a3aec2a504961e74035805b07720eec614879b05821eac094813502761d745848b7f0192052c1a28feb15be096c5db83e100f207846258c1e8f571e741dd8be28f3b15a42b2856d0bae0a943ce8ab50f36154c82f8c8d09ce099c60a8a79075630a409e812705cd1e762c682a5075a1e7417a8bd3191a2a623cec3b7075a15a42b2856d0bae1e745518c110aa604f482f812709ce1e86173879f94f2099a3cec3b70b1a1644646844f15591e6e2c682f517c51e363928b308f130ef42c6859104961e343c48055089e300a3c6c635215a12423c4c72515b51d7654383bb166d1d5e09e8be280ab015437b474593a22054009c013072d1bfe37f8ef3043e33ca37fc221045a32da36dc915179509662e4858d04b2400a35cc53706f21bfa1a0c311062a25ba12cc6b90b820d0412c85570a8e0bc465743418d7216fc2e0813d0db609662a98341092a0f6424d852f04b220c236fc315171d1b6e579822b045a088465a46bb984215242ab46b98ae61254231c49b037e316a20fc2f105c1055606786190c2a186c83e81010ca618cc8d281548657007c01a838c8003000428287ca864316bc01442cb87fa110c20f42559f7e3ffc7de421b8596322a0d8c485070a2dba057c0af010601fc6134001805e3f9400040b180fa00ac00d807f01fe04b40cb4087842613a2000c22d000101ce2008462804702ec4f74001804613cc5458001102e13f43e840018d5e0002011c00109e601cc8708255016202bc01183210dbe2b442d3879f05ea20643e2407384aa000487087270162086c03981b10a9a021c3ae407380fa01fc27985bf0b8204d409d8191163a01ca10dc2f5016202bc190802d04361e7c3e287b5102e0c3c65042ad969a3212043c0b100021c9c2a6802d0436333c26986b880e71d5c27e8744800712f469c4001a1c2000404380b1015e13cc00188170f5a0bbc19387c1062202c40168215044232e2001c001010e1eec27984d309ee02c4057802d10221eac17783270f7e0c4410a8cb88003021c3dd86b909a6000400180731025056e17985c080e702c4057832b02b5000e04180810a5d00063cd859f016200b410d8061015e020c03e8073010201fc29c854d0a2200041f7832b04aa1f043d68315100e0ab46218c8f199a1ccc0b7819f017a09d4348912f16f2000a35cc0b1005a086c057808100fe32cc644832b1972095417c87a1062a1e32277ccbb0db506c62b880b1005a) (ReplayFast.packedGroup 6 0x98a3dac30f05fd1ece2bf82e48f2327e423d885e8473145411c46eb948214cc522465f8cbe1cfa2c1c6eb0fe114a63c88a0c84f714a42c1427784f609dc76947ad82da2fe23c3c3110f0d1eae07980fb006d05660cf81588f43067c54743d587aa347a3cfc229194d114e0d5845282f311ec0bc479d87de2ca23aec5690eb9093e827824e8f1b02ec63343a5854a0e923bac43318891bd60b68c3e83af0bb40eb41b388fe1bd20bdc17b03651b9e03a8c5e8c0706ec30144b38a661b9a1b2c5a70ee902ce2e980b2832b0c140ca42b7856e12ca0d3c36506da10ba0acc0bd02b1041e0d381068f1306f44f543438ae60d0a3aec5710afe15dc5c340f581fa03d41024747851e08623a2c5030b4a0e54250820909b91d0e2d18c2e85df1434177463f8a160bcc31f4739860e328a395c5850e8d1bde18782ff02da1d52375d12517f11b8627e82091e1d0bae18282ea8d9f327c13142e7890a10a215dc07921a501c615d807085cb0b94173828f03391b0e76982f91dcd1ace0a782fe8d171624361465da00e0b3a319c5990c5b161488745f9855e44b22eec22d0afa316a2bdc1c3093515b620483d9047610ba2b3c533174513862708c568acb05840b381bf08d5052e1f9814a8a9300c401a88410719112628687da872f0fd421983970d9e1122050c6a50c1a0e5c050806e89270fc424944e7819618b2271c3f1142912f66178cdf09b5110e1828ca28367035c0d98162873b2f044be4349890a1c821a3c58b1fa90d162a480b8864b15cc2c082e485d70a941a442db8812164c46e842f087e0dcc59342d988f603a4575842285af14e461d429b83f624fa137c53917d9097e1198c8284b70c545bc422d87b214c2115c88b08f6291a0f4cb7d148d07762438095070e0fb20a6c2930299062e062818a836f0c1c1a6414b86ae2812058c2f50b7a0502007c4cd074d000e001800f045230ca001cd33029600040078c330006089c058419d83d608520c5c273213104864b183a906de14aa087c4a90991042e1b2818a81631cac6974087856e2cd42594063818201ba007c0b1001e018c699822b1a85018e0018d4300021cac1108d2e801f000c0078d3321c21cac0db8d2e801f408c6468d3b00c6000c69c83550756003c69e8083017234d4090810f1a5a03140928d29034210dc04383f71a8a0a4410e8d2e810f20541cb400f991a34ec69c83ab0242043c69680c500f60fbc69a81251a52068421b87448007000c697800f0442350a007c0031a5e08740ce4003800634a404381dc8007003c00181dc801f02dc109801f1fb20772001c1e9000613842718d451a760fdc160810f1a5a042c69b800f018a06720f4c0b7135208520eec1dd1a8630cc114819d8aaa34ca007c19d04fe0fdc00784391a8206fc69589d700ee17e2007c8150e7201e40078d31073e133453c41dd845a30ca001cfd91a6a0b5c6a180511a7204f469f83b71a6e1f9c00182ed13ea0c444e1410b851e043c69681a121c2408c7ec87431a72007c6a08355042a10e4266825f021506de10e82211a66052e2aa8d42825301c47f2412184d609b413782731a6234bc0f48d4482272b2c7ec410f826e34d2058cd3f027a34d2043c1251a6901a64258c3080cb2584407405580a6260c18c89b480a70c541888970807f26dc18a831112e500ae45388a9063222e2012c981063226ca011c023004a00fc5468053027600aa029c023153200fe012803f026e04f46828b7a807f00945b68d0502722f6a012c023054a0094160832521aa0a9401282c10b1a0bd40e485d50bae2bdc01f819b0aaa0154087879a807f0a9401282c1004600fa012c725004a008c015cd051559009601285690aca175c2aa8553191a139c82f879e804b008c0128a91005634145cf402b827a2e2a012c02500a601941528023064a044c0154053804a049c0928d0517b50096125802500a601a4043813d163e0d14099813d15ed021e09e8acc80d3014c01282a5049634142b2856d097a021c09882e680a7014c01280230aca15b4152824b064a2a1c5518a7f05ce06841a28a83026a2ab421b810b0c7a1aac2aa855300aa0e7455c4053804a008c2ea85650ada175c2c68591054a092c02982f505d604845438a7f068a2a0c0588135155a01a42b485650aaa154c3a58ab509d22ae455884d1086a293a090c5650ad215542a984e902373f6401083a8810f2b6c59883451609014e01185650ada0a9412582e7064a2b3458f834521aa2bda012c555004900fe82f8324804b008c82f82211569008e2aa808701820a6c152858d05ea00fc16c82d70582008c012805518de182c839821f0b222c540a5863315da2d0c0c08052810f0a6c152858d05ea00fc16b8121043e2d9201fc12103ba0a6c0438129052a00fc58d829b010e04a401f822d166d00fe14d8087026a00fc2aa822d161100fe06082a50b1a0a6c17a82c1007e1bdc0a540878046096c043822d0aaa2eda043c02300d61634152829b02420bd40db811b02821644012805303020b0412581e105b6030404342db96e22c4416d8b3e810f1634152829b05ea06dc08d8087045a15545fb408783c2008c035858d054a0a6c09081410b220094029818105ea0b04125808716622d6416dc5dd0c65021e0f0802300d604840a08591004a014c0c0803f0496021c58685670cba))) (q (q (ReplayFast.packedGroup 6 0xff425185f91365039e7db80e701f21ba2073ca910b3216c438686f10dc6282429484a315520dcc532851c819b21ec23c8a48802f16642d9870d202e1d04023870b0ce60aa416986f10b0a14cc25186cd12a607e40668c950c6644b4073847906b217dc00b84070cca11141bd40cd808e16cc38686f10b0a128c366895303f244b406683590e121c6255fc91103fe267a55cc27d15512ac62cc8b0b043a2e02553c4a504120e5426e48a3a02e17443a045fb8b3216c438686f10589147649582011199115e2998fbf0e16166415484150d451156100804b0d9a128c2cc82a90e8207e43e182d306b203342fd85f7227a101c22a84570a3a18dc3da827911450b1629982c480130ff42cc8008858b128c593827d86e62992004c4a500120e5426e82c504f920ee1fe8008897718cc23a84ba8ba303943744549872a3de225dc373097620ea280c58b18550a8e18482a289431404250423984f208e2016c02d0a910f5624083d481671744059491580ee245253ec5d304d2116413344bd8b16308a0d4c5a3097905560d481548a93007c2a44493834a124a2b6c4810ad908ee240823a91af235c4814a65902e2e8458b49178b6e1c3480b86e30946245c55449b7936e2d222acca650ab229f2356c5730d592a8e7cb8d01075e3e422ffc0550a6e00aa20ac5850946254c20a85fe953f290c23d8886901b20345204a9ba046132a461c58f1ff122de461899091672a6c4598533116d2a6e29a8537134d28de51b8a40952314145488c18952b2a545c0413587ce10bc09a82e69533164c2f34a758cd619cc7fa4a578b5e2aaa461c47b10850956119825490830e1426547f191c611dc47a470194ae24fa367c3851fed108e5d6823c881f292c2458c62864f152c26586d90d9d0b9648e8311125505060de832681c7132c1c0884080030b94176800114ea2a6c1c08389118616bc54c844f152200a427984c7108215f4088840f01c6076c8118140881f0e8c27980e502621c042d78aab0fe21c343608373089e0f741e5849515c6108c5d88ae1081d0b960008a7515360e041c488c31522163c00084f3098e21042be85770ae204441724a9d86a20004279814d97da05341754a9b94ea13cc265431d863a02e254cc00109e60f0e1c1838507863fdc25687aa881f103c50b4a918d5e29d2519c30507ca2a22376c7f10e2e1a4438690f906221bb433e434b860e2ba2192c325033907560ea834a8a0314042828a32951f050c86a8144951b102423f823a950f1c541274a838b2210344c4442b90f628e43e7894688530a542ab4387890a0e1c215842906fe1eaa1c3c485081610343d58387086111c624d81bf08e129fe243857d01ea10aa53ac5010a0a28aa4ecc47713b129ce55f895a94af11ec41a4a3d838a02e216ac47905a91dbe23d876e9173057c45c4a3788f62212237c46f142d288e5118a35891e287a4d5ca2b12f307fc49b4197813212240cb42ff86323f0485f900b09160bfc0a482428dbf0a24590447d8dbe25e436f831913550b2623e82c883df07bc1234a3389f628ca510c40d085528663a0890b81ca242a48bc373107720ec3e1490b92ea29d457748178612242a356c57d0b02205a207c9371446245c3564005800a103a3d5c0050f5503d600280f48f1300143c44549800a1522102c00504090d160028344942b0014835414d800a05324c4c00513111be600286f88bdb00142f64a05800a2f32500c005178527d60028a3c82bb00140ae48c3800a230a420c005108127be0028a9a82a700140a949eb800a27aa1b0c00506c11cee002873a8e9700143a540b9800a02e201bc005006d11f631084f088df11ec4334237846e11ba199c33105a308c414a8804819f0abc3da830f05a22b1c19980cf02e2055c080847c869f12241a742d784620b5a4ebc37f05cd0a8e002809915de0a8c2448975178606624e1c35506f5224623f8890937f3e8478084d31f3124364868e6c936f0dcc4b2480f8552203a04ec09d00dd26d62d385c293532d042be8846930308a466044f7921a39aa250c4a114e6140c51b44a189fa13dc51a43c3870a12141e143c18942140c1e0497d890e10c24b9c50d089a23b24b8c2ab225a127c263496f99c233924b0c87f091e21ea49dc8a7129924e66d181771d8d17c62f88014922b01d403d8d5e85ab053c16a490d921a10e421a8f92921b3e5421b8f9a881f104420780368cd301740308e5a878319a434383c1043e137225bc4b7047e14b245cc41101c522a64c689a1072a2652453c48f128d1c1e2c8870690bf06940d78e4490973fb4083483d80f201d46c6481b8f3a46cc6204575886610d473444e98aea15fc274481981322d9a40bc12909e11d3e3a78caa902b052461c48138612222a32ec65d066520461188300811f0c3c0478c9c8a63161c57f4165837e05921f1c25d09920f8c298480f8b321f8a3f3c86708f2288a3e3c5850f8d1f862ca84fb0b651f6e18886fa8fa33cec10e8eee8eab0c3c1578fbf0eaa0b443868717034a2f9487c869120fa0bfc198865102da03140e746cf87ce1b3a15fc30f055e0afc3358671202e19cc38b869317cd0c9e14983268df71bec1994283842a29e414182628f770c1449087ba8f9b08c465847cb8066008407f47c58b261f8a3e0c9bf06220c6441e47bf862a0c4448647bb8fca) (ReplayFast.packedGroup 6 0xf2c5a081bf068904d62c3864080b31c3c38686e308f214cc02c83050de2161c25c83a5032a08c431b83c707d226ac31286bf0e0e15e400a89ef026a0d4235fc70f0e163f0438686bf113e0c142c985cb0bb615ac235848b0bd20c644e546bf916e1caa23cc6bf04bf07fc4ad40598d7e016425c87b104be11e440c872a80b31afc02c870f0e1a405c38587b104be22ac64a88b105fe238a455c4b914e622cc61b82ff172d097e387870d21f208044ad825f12211ec645f82011239016625c805888f323d423c88288d7f1afc65287b107c2065244fcae30c811afe3d881ff060a1afc2e487071222227c49f870f0e1a1b04451c895126d227e4a88a9312351afe580856b0ad21afa3d8c70f0e1a161c44f864103fe1c3c38686e316921c0420486bf0f6215b244fc1ff0a6e227235fcb41108e14e435f489586f202aa447c70d0e2e405c87c869101f522263998806884303a425f842090fb12bc4c4487984621fda3b7c5910edd21de20589d687c712a41f142db88fe0b6a439c3af180521c622385b08a5b16bc5bb820111ad06de0ec81b683db07b429647b3803e085a302c4470c091eae4c38a2e8d6b1eac44844878afa15dc3d940fd890e007407e8bc68697121c1a545b181d22a8435a85b090cb33bc1148f3a90c70c8c7b18f7510c30e7423e8395007d216e2ec8268904320844558c37112d216653c89ac9093153c1ee88488157111c05546bb8aae1aec1534819920214cc47f42c9895e0b223f1c7e310e2100443947e387fe0ff443c47c9872a1b823dbc4891031000e6488c8700051ec624f87b08f6b00bc1c68b6e86831ed42ee8fbc804b0d0401245dd846205242ee47ad891614e44d4476f890a22021d8cf8d07623e3a384c70915451c461d68f5c896b258c1d4803509691c263848cf7076a3e32384c3bb075a33e22fdc7110e1217ea2b3cf5f0ace0aba388cf8d19ee0ecc7c7470987720eac67c46f79f3a0eb47c946df9f423e641da8d028d4713442678ef68c67172c80244b5896a18ca1cec39d06322f044d7466592f60c4418a89688c67231429545fb99fa0ebc7c945f9893611b22b3c3791eb914a6019838c89b7151c65286df06cd12b625684c8829b05341a844d989b213442698f7a89b33bac2678ef489770d9c61d850e88af1edc4c08ee288ab015c1c6414d8eb20532215c6210e2910666bd82531da5105e2ce84d8880b161c2b344039ef63bd42698f8a81f71cfc3d690fe801300244d180fb0012100c0798321116d100e0048abe81f703ec20180090b5e264448889950ede00a442140fb880603ce0d88385090a303407980fb0df2213a201c0091522267c2998b630c590d66522847b11110026004835912b607ec48043598b320024548895b05521f8c201840506b203a4522435980120d6444444058552166454885d10fc5100e00483590806256c202895b0552166454885b30e1a43e43f189ab130e1bdc4f3440583fe223a201c95b03fe284a1acc0090b322a441ac85b30e1a1c5c80b86911432256a1acc00914190b4e82f8cb684fb128c13e8952858b129429d84da84ab106452041f9948211dc52d40e794b611e44424017963224da004c009002e10fc3a78a568013095407380170b32002454885b30e1619cc38686c10b5e07e4380844f05ea3e0c28382c506e60e8c7ba82d31626252464e891885a724f4499839512850b162838bdd0b1e13242be857118923bbc2aa821d1e7507e62cc85b30e1a405c2d786af089e0bd40fc837307463dd416982c508de2a7c1ca842a85a7166454a8eef061a0dd410c8fdd17750b162cc85b30e1a1b0443187cf1626082443e42af90e221dc1ca886483f32f743a0858f099207e42be85711892218c77742558642005a0fcc4c91eda127c20b87c281cf039c00b8a91128e16642d987130d0e0e145928937154e2562073ca91002e033e2cc85290b65005e54880cf01ce2dd400b880c81cf033c54881f904aa1c04073895684ab07e406781ff14821f3c44241f983f2255c00481f90b322a442d987170d221c3480b8a1906b107e60b580cf0b320024548853303f218b42cc8a910b661c34378870b058a24741578255082a22620fcc599164e012c2d9870d0de21b3425185330e1619cc87c901705521d040fc86a30f86115c16984550806101438840cf819e25ba1acc359113e095448f43598b3216cc385867306b20c3c558435983f62252067ca910012033c1ac843f0b3216cc385867301f225f41b9895312ae0c5455840cf8012033c4ab84078b322a442d9870b0ce62ac418789e2819f2a4400484070b3216cc38690170a662c9c25d80e7169211442098599152216cc38b86910e1a43e4067891c880f16642d987170d221c3480b85fb1432255a1acc599087e12c44a98017136e039e29986328013039c5488fb7080e17e43c885990b621c2c36587130d0e1c343608009124e248c49283591fe500262cc85b10e161b2c38986870e1a405c3578009186e27c44fb8aa713f5002642b885b10b2002443045f9880e2a442cc8fb70b621c4c34385f9124e248c1c28b25154e24ba2fcca910b323edc2d8852991461c32203ca910b323edc2d8870d080e24ac5488fb7090a245c50444078f2228242c287c886b30dcc0048b25125d039e19080e7152216645de85b10e1a16144fc89ff1412)) (q (ReplayFast.packedGroup 6 0x120f9cae30b9611d4544870103e613cc0008a8b045507ce13a826503e62a7c13385a103fe28dc237839512da08ac555822906bd09d60f98a9f06e607fc51b810f06b21294133846f072a09942d0821d12da137411586870e261f82133ca3908f621ea132cd2304ca099c348867c84cf07fc51b81f3153e1c5c3f0896d045509963c881d3860a074c0fd86b883e71c040ff86af146d074e183870081e31fc443181f881670f2c0f980048107172404187030ba615dc264902307ce09a41ee8714810715dc2e9826707ce132201bc58f061202640418975032e035c01b8fd30cda15dc0598c0f016e3fdc1248274806f03c425487530e4e222401b40f187021aca041cba90052143404180f101c5020e24483090b1e020c3cc8acf0bb503c624c802903a60f4c04c8489061203c40cc815f04ca1edc1ee80150e4112661c08b6887a70f4c22cc50d0051112e04c819487a70f4c215c2a510090f4e5d483d3051a2fb2212c3091101108615482ce881b1a4448542d18b16173c342834705a21c8a199c40d01ca43fc3359017217e1a4c1998722881b122404c830912ea06640e4881488170c4404c840b0d26405c87c90ff0ffe30c2205c67d052a2bba1e4c3050edd0c7e18f831c8743162c320438d818241021a6c57509ed0bde21983ab0eea1aa432c844a807700ec05d84e305bb2e6404542918b0e21ca127c4250719089663a82dd196d084e228849482bb057448981ff11490576489890680db008401a85c91fb201b4109815d002a1c546098ca8829707440a5415d893a174c2e585770ade17240108033006a0f1c7f8815d0bea14f41d683e1014e15542a7824f0c2e13c41d084d7007e178c1a68fd70bc1084e2e589dd04260e8405b82910c2e126417b406d80423f641ed83c909e600847ec803508421274036840b081901b60108fd9006a0f242798421093a172c2bb856f0b92089453384590e2a01b41d084c51fe217d423e82f909da134c15286010466236a112c3c900423f6411285188843189c8628212881713cc2bb856f04060894276842b0a310f2620583c9135510364b3820913890f262e5840d145200a443786ad079110362b7850d0b7e029c09e85c08817172c2d789ab00520f2441989ab0b5e00a4548840b12ce213440780e901e626f2205c5af135600a4205814f107e2a4c357886a881726ac2e5898b15261abc51243c98aee0b241e443d78d82405c64a847b08410e6618c874286ff18843d143518d2219c434280fa845f0e54117422799ce3b9c1138f66845f0d441178d15044a32f2117c22f0fd10d467a98cdd044e3b7a111c22306a208bc1138eda86a333641128cb88593408c264421180c201ec1f79098840b147449681fb119d077628584da812723940fd8940810f0d4404980f50b56021a07ac7b10011021e0498591010e172c2048739154a1c1400480f50592262207ac087154a024c39c800908121c142bf820501ea14b2043c0870afa084453f80f5015a0dcc049843f14a22aa412f4087810e077416482110e0a16444c4813485930dfc59e41dd8e0a3f64053854f0aaa07741ee8b3c83bb00542f88a870132231a043c40b0b0215e40498591025240dc0ee8087081a08460ff8782810f164409a80870422153c47d4093826a12bc1cc8547194a0d9c5a083d7012610f416485910e0a12ea049c4af0b9212dc184809315050b262b982c891732a4439548b38a0e136a2a8c5510dfd22be19180149157137c1d34013a0e6413421c83f500260d72450c21d1e1515d62ba890c86eb334c79683af1e550a26144837504c514a600e8528913f3bf467f82271f3d0e6e1cd842c91373bac1fa8ef09133000438e42ad8a4e1532132c7e51242099213ac5551009078e0f182750575086e24083dd184d000e001821b07560ab21c5c57d0716103244ac5cb090226c243ec48107b23472336c4890cd921ce2c4858b12811ed60ff8a5c8f370c246164793892a17823aac1ff11411ae6471847b10510f061ca877907821b12192c1ff03fa226a170c5a90b1a0c9417041d5860e0c7c0ea46b387ae2c5a07bc30703b203da356c14f139117fe4238b41045a316c0df85ec8a5b044445c44ff96d627e225dc5c910f903f607282a28127024c07e447980361ed209ac059026a0c2424487b10012172425c89ab09fe11e43cd85da88f315545774135897226ac27f81350f620c8c2d782f51ece07f40154135897216bc02c87b1001217242a7850f0976329414483dd08f214b409a44798b221ab459e41358a9e1ec400484b90b5e143c2578b41135613fc387870d08f217fc09a44798f6212e44d5870f0e1a1b0480b8873026a2c1c3c984790d66238c87f8379112a2fac35c8755115d222611f8816826b04d4439c7f110c7080440ccad7127d1ec602c81d900b2082c04c848918d20a94629861d10091eb62878556841712e44b740f781ee082a35fc87318211ace45d889511790d1618283448c6f361c26b8db888c73e5c26b8efe83670d040d98b4080b30d4402c41b38d0a14e4444405980b206cc0ff85930b661c3487c894d004a244441a86b3123906ce02c800907b218dc2048463036518de02c80090b5e0f6465283d51556113c1d482f510c5189640387ad098111e644c88951135016602c835189fe25e21a2c48107b22c042b5856908d6) (q (ReplayFast.packedGroup 6 0x5be0e4803b087e050a0a2c6211dd504be0628ad8823b1dd43b38718822f03241ae40b3886610e40598eee81ff04e465b40418082018a06dd023196d035e77a82731db1015e3c680bb0da100ee02b803b025e3aca01dc0d700ae04cc65b80c100763ba402081170f96047472481a11fca3bac3c2806f143e182c21c81010d2e3bc424d8495037e11447468c6d0f3a05bc77680d987c235ea06bc0d700ae2e340998cb7018203640c6818f0e41036601d8ee900ae04cc65b804102d6035c6bd808b0c32183c865878d1de61e142858963175d035e02b8117089d03561548a750e81015e77781171556035477885af1dde00ec77482f70c460e9c775403b80ae2d6c775803b1dde035c77884330289035e01d80d589360bec0e18a8e8077045c22783dd0076035428685c10ae6036206ac03b022e04747248133196e113c5ad80d71dd500ee5ad8eeb07ba3bb41ad83e71af60f9408b8133196e035402b8b8b171a036c77885db01fe05ac0c1803b1d19036e08b845506d20f7406cc495093606fc1e540d78a1a3bc47798439076a287a06ac1170a52035472480d701b62d6c775805717162e340fc8eef089e04cc65b822b01b2130c2e0422b8b723bcc1da8a1f08723bc424a83dd079507e621b8145943e0ecc0a2417b87ce35ea0a2cfd9196d045e0fc81171dd62d6c5c58b8d05ce15cc2c081288233302409a8adc822f07e443b8eef022e3ba44b2822a822f07e4777841307ba3bb41ad8117023232dc1d983970af63bc2095c3b304a9045e08b81f92046051208bc1f91dde05ec1f383dd1af63bb40958117196e39241d9843704ab03443c6417b9dde3ba44b28fd702f6045c7788e8d1c9210d4425877483f3109c7748133196e104c0978eb303f20eec116cef30aaa26b2115cfe51dd60eac50f8437086639247f78ef083f30304020806f0c1a19544e1837b1dd60d4c7f241d98aa63b620eac54f1de9074e5ad8eea82171e8474640f1834202ce0938e48815f0ee41de83b31dd23bcc0858eea811f152c5c2402d811e03c4057802d016608cc14c867a832f14e440340af815e0762059c0af0166256a078c02d03f62472059c08f016603c40478197005a13fc11581f9061e167c14c867b05ae2bf2078c02d049612e4078808f016702cc1ec831903a614e44d4852f091608c48059111190502ce0478197005a26cc12d8af50c49023e047802d03f62442047c0b3011e075454541e98d260c5a047c08f045a000401481e8845b023c014822d005a0954100895c84ab00b42c9870f04021c2c48e81d91f820c445968a99091614e449f89a912b6344c49b422d832e00b450489e314da255c3f782550dd9075604781d5005213cc0cb802d045a099438781fd0e2e28244f18691062d09960cb89e90622283a116c1e9032e00b438781fd0e2e0efc50441e9922600b20eac50d03a907664958197832e0756016824b12dd065e04780b30b9611d446140b3903202be0fd802d815e00b4047822d07a60d040fc40af811e02cc016822d08ea02bc1768099060e07545028268816708b401684750166065c0578344816700b4047822d07a602cc0f487b103f1065e11680b3005a07643d889a50b3e29c44f4831904ca13cc0cb814921ca1a14399826f0bcd09962e6808f045a0994059802d0f622694641823108550996251867f0d021a743448ab8832f11d4057808f045a00b4183819704ca0d841508aee83b300b4047822d07a602cc536899f15220762132c02d011e11d47e7846c83b302cc016808f045a0f4c53681d912ea03944078956845b1fc42e5808f005a11d444e81ff118623fa059c22d005a16340478307016508b6016808f08ea26c40d9c0990365086e0368fe283670a948274199833208c4181402d805a06cc10d802d036609940478099045a173413a84ff0b261c3c38686f104fa28341ec85ef194a0dcc0138a0a868307fc40c4275805a06cc1328275053b07fc48e4275805a06cc047822d04cf0c2438787db06221c3438b81c921f21a440cb8267066109960478037045a282453689e304ca255a133c295029220444024265811e00dc40685b70fea103438b422d9522086e507808f061211d44ae840b13d106ce0168903011e1fc445f88cd0622164c10d848b036622c444c80010a720fe438786fb13521c2c38b81a512021a443b5876911c614fc198829d005223fc20a8953056a0acc025837683670b0400488470afa06ca10dc02d1206164c3f888bf119a0c442f4872f21f2086c45883410011086e0008b52805b16340478475005a02cc4a585cb043608ae4ec89ca8437023c23a894b0b96206404784751296172c27f81f386220cca059c08f0c661fc2016c08f06122274016850d03fe23fa016c08f061200b410588fe805b07cc04783090fe211d436c810d09961abc3bf8389005a2f842be8b3901c6057c1ee80b2812b02541c483ec83e7023c18481f311fe14342ab88310fe2023c23a80af0996038c0af821a83e7023c184820a811f023c11641d38b3e0c642f3872f21f2320c2ee90e4811f023c23a8ae30b96074c544408f83e622dc5718791011e08ac00484a90366348a047c7910e0214340fd86b91a46023c14a83270aad023e0f988b7011e142454f423f88ea173420785e483e707cc116ca3703fe1c02002c10f095208b411f885d0712) (ReplayFast.packedGroup 6 0xbc05c8091027d004e01d8df90092027c037860b008a3bb41f8838f057a004c72480c11db2154c26c805a8123011477681bb18a20242040c09f007637e40208ee90092011477680af1c92020465b80d71dd61e1406840d784d63f941d38a1f005e0eec3d38ef31dce137c13f8ef4810302bc724826b00823ba401d8df90102032c746807f03761ac47758a1f0756036a040c0af1c92030476c80811da609e42a98ef4810302bc72480c11db209ac0208ee9000e00ec6fc80810aa63bd413f8ee703821ac477580d7023a036e0938eee81af00ec6fc816b02ee34346bd40c184e209b41398ee71da63bd4040872c815f00ec6fc8be5015e32dc0c7810c815f3fac308809f00823ba4865805b9de6015e2aa854f01ad01060e4803b0082408c09f4041a04632dc0578e8d00b601040228eed000e0fc40d2807b071a06ec03f8056815f32dc060803b1bf2016c02080451dda001c1f881a500f6117437a907502021ebc32681cd052e3b64042c5550dfd015e13580b8808300ec6fc817702f5001e7788057008a3bb400383ef1dd60fcc77a80411dde00ec6fc8b5b1dd2106c03181c3074e3f9445585c500662b0c7798a1d00020452031c03b0392050a020ceef16b63ba41db8062800f010477a80571dde001c0578cb7010a02368118ee8810b010477a80571dde001c1d583b71dd6018e4558ef2800f010477a808d1dce068c02b8eef1de20114776807b007637e40038cb7007a030403180850c2209dc32985ed01e206fc6bd8e8d02da139c06d400780823bd40468ee700ae3bc40e4803b01fe001c07682770bda070c0a1400780ae3bbc01d8df900ba001c0308e491dd62d6c774841b01b903fe06281d881db3bc40208ef5011a3b9c0d180451dda01ec01d8df9220a1a642fe864d01e235ec03e804d01da05ac0b6809b1d1a092c0df80b9050e079c76c40ed83460114776807b0d32193407640f1834600ec6fc817701db04bc0ec408580b603c2020c0ed1af600ec6fc80bd00823ba40468ee704fe14e40d180451dda01ec5ad8eeb00c244bc856808505c503c6814806281db010406dc3e71dd101060468ee704fe068c02b8eef008a3bb403d803b1bf2106c0208cb701b6001c2dd810c81bb01147768357007637e4024837b0d361a7c34b8631079a03b4228816b02da037474640db808a3bb403d80571dde023477381a304fe010465b803b1bf2417c6bd80bd126a44ba020c05b077203048148040811b015c77780451dda00ec6fc80db1dd2012420d8357011a32dc1dc8ced0081023601d8df900ae3bbc06d8ee908363bc40788ef5011a1cec6bd807f0b76032c74640f1807637e406d8ee900923bc40e289eb1da6072413c80f10e9601fc03e8e8d032201946bd873516e503c60228eed1da6146c7748ed91332052c33140db81b6015c77780f10766074a078c03b1bf20f9c6bd817704a9015e07f8ef1008a3bb402b8eeb07de018403d803b1bf2042c7748785075a03c477985550a9e3b6477a80c504e644bc85684d5021b417c6bd410b9de203fc02b8eeb007637e41f38d7b021603c400c410b996e0ed411640ff9de200ec6fc80ff021632dc01e80c100de183485683e70319042e81180ff81fe041605e80c105a635ea07fc0451dda015c77583ef06b63ba407f864f0c6a183401d8df90092018403d806f196e03c4897826b024e39240648105021601f405c8a3d037e3b9c7468313205d042e01d8df91dd201240228eed00ae3bac1f7835b01fe18340378cb7024e08ac6bd40ffa34e011477682130799015e01d805681b311c424a40579fca0e9c24a8481034e2e4c22740458c420f846bd80451d6600ec6fc817707ba3ba40248159196e1e1402b40a98a4e0432022c0d907ba011409c80a90c421e12054c03b008a0f746fc80a91d1a05cc09c8cb71dd2012402b40a980ea011401d8df9024639240648d071de206bc500826b0c423bac44d843913a202ec07f406786ba10e431e86ab02a1011606c80451d66042c77880a900ce3a32054c0451d66042c778803b1bf205dc777816f038602a43178192815319440a9404581520f1c02240a98c42060c7758eef023e392421b803b1bf20d541d581cf01522b1477983f703a9090608f8e4881533bac1aa803b1bf201840218075019210dc0a28ef10372073c56283370152136438d85ed03c23b4a0e7c41b00862c3c3524145988e3fb43ba410b807637e477780bd034a05dc0e783dd0ca23ba484b87750289011665b80bb008a3bb2048c03b1bf206d40dd810b1d6501167778cb7007637e401e8b8b171a0f841ef83dd1af63ba41dc806f00ae18340b5817702e642b47598e8d03b602440228ed881a303440374085810a106412b8ed90502092c1ee824084ab036c01d8df90086015a115c03b1bf239240d08018833f3234775418f807637e45f289350c6905661f0818f1af6186430d90ad00ea02f483e865302b23a343108067033d07e65f28e48833f3bac030803b1bf23bc444d81a5016644bc19e826b1c9206ec50a4193807637e40b680cb1dde1c640c1418f807637e41f0818d89aa35ea0a9ca15007637e43218193031a3b640a982850d85063601d8df90196067c321815708a228540c68ef5025e3b9c145818f13be3baa0c7c19f00ee01841fb818a831b0a1c1498ed9025e3b9a0c1c3dd1dd1))))) (q (q (q (ReplayFast.packedGroup 6 0x255c27a8537004e18b41b9802d169202b40234049815e0124087806e815f16bc014896e813f25bc0248b24808f2a4444e895b0a6a027c0168b4912ae256c251889d010208cc29a847f081202bc3798523078e2a34217894706e6165c02340af9522256c883869d15520dcc595896480df2a4444e895b010208cc0378593005a2d24057895705b616cc5468b950e1902be44e806f005a2d242048a9112b614d402486e919562a3421f83c70b6e1c343788a4b164a2562037c06f12b501261b98385126e00b40028049128d02864ac80010f061c3c386870b0d823f0405085370a6622744ad8305068a1dbc4a688a30009028637885af01420dcc2c280af106a3154320894d005a10242b6823f12b502be225820a815b102444885ef0ada060462d40a192ba00043c18595014214dc2d98047113a1c3418283450d821dbc5bb876c8143009c4ae409f8c5a165c4a3409d80021c3a040c91d0102028401b80908103247404e80051382020422089d28103214404f89e9010202444e0850909fa2792050c1fb117d0206428809f13d20244284809d000a2144074809f13d20244286809117060274016800501022abc1788baa813f02740168005182e2a442d8891c813b03cc048c29d13c5023665786e0810327944e08f7113a60e8c2a4407f8c6e3722037c5351171019e4a181fb11cd018e01f839d045e11f202ec3a907460dbc264405b9e8208a467a405788f616c2026c2df033901265488604808f256c022ca9112a5010e214867c808343e401dc489061202640cc8816805f2fec67a4005927e07fc520800512da00ba019c1ff148200bc1778004805f3344002850d132214242658a43195e285c1d187c914710016002803b14810016523802f13220a6c47185990fae00dc55e88750b661c3438590f91f8200cc00289cb147e053c8724033948e2af401789910b3216cc3898687005a1cac522800900660b14521403b948e04d4017c9cb127e00bc4fc803b148a291c000802d0e561fdc28a803c8077291c01789f9139600ec29c803d8622226201dca47005e27e44e580011996290461d8879127d00be4e58a47000200bc38740338536238c3758b25010628ca017c70d127e43e414d88e305560e9411887d905f9004e5378977002500660178c4f0805004e6508f66800f001c7598013007a0062009c0131fca0db41d380331dd200bc65b803b07760ee47798eef015a018a01ec0131fca008401d8df9005e32dc0038eb317162e3401e89090f1a030c6bd8ed907d21b1c38f809a807b011477683f100663ba41ab860b0d2e28d41e6403396b6004a017c0071d6604e481180071d6609047778ee9007637e4064805d083601147768357009201ec017837d006617dc31881ff01dd00ce0228eed06ae00ec6fc841b009200bc0fb837c805f00ec6fc80c900ba106c0228eed06ae012403d869b0d3e17ac31881f501dd004e01780071d66004c0228eed1dd60d6c01d8df9023e32dc091803d1dde04ac1d98d7b01420f9c32a8c3d1dd100be0038eb3002606d4775802f1dde10cc24d8ef0805f001c759812300273bac0038eb31c92004c017843702723bba017c0131c923bac0178ef1000e3acc01d8df902723bbc0a2808c805f3bac0228eed06b60fbc7248033073e00bc31a91a7079e1294288879d08a218ec0ba90ad20a2133400980071d6606e402385ed1da6010c02086091dce01340b28e8c809b0cb429c80451dda00ec6fc8b8908be0be418d89b90b460b0c6bd8363009a2a7404d4043800e3acc0dc85ed1da600ec6fc80c902d6010c746877120423b9a021c16b000e3acc01d8df900fe05f44fa8d7b1db2010c05f808a808f3bac0228eed06b60fbc7248033073e00bc31a91a7079e14ec77a4041800e125c759402f808a3bb47758e4906b60fbc01d8df90192018403d810906ba041c66482c11de23a347738047005e0f3c35b85f303c21874769402f80fe1cec022802e806700ec6fc80c9008a3bb41ad83ef0d4a1aa48d38feb079e04241ae810719920b047788e8d1dce01fc39d802f8c3a11ca009ce491dd60114776803b1bf232dc01e8033005e004c620402f806600bc65b8e49008a3bb477583ef076a3bcc01d8df90192001c75980451dda01ec5c58b8d07ce0f942ed80571af602ec4e88a61035a3a34773817f0672076a019ce491dd6001c7598439003100be01d8df91c9203240228eed1dd60fbc0038eb31dd21e14033801985f63bc2009c6a90d563fac309809d0679001e00381a5007637e400980191af5004e02d80130082001c0d280451dda00ec6fc80331dd60414108802f20fa02043c2403380660242017c013007637e40208ee90092001c0d280451dda041410890970c1e01bc620802f196d00ce0228b8b171a3f941b6803307d2176c0c285648123011477680411dd20d5c003803b1bf23a3422e86f50c9207442714081824e02cc0fc40638a16113a02dc0451dda01047748007007637e4777805b1d1a0204228860300c50206777803b1bf20114776800700823ba402d8e8d07e20d5c031808109de124a040c1bb091601145c58b8d0866264c7758fe5074e0db44ce84230571016e065816d08ba1c643ca86f4802702040098cb7033e00be05980068027010477480130776016a009c04100d609ac01d8ee9000e07240098eeb1fca) (ReplayFast.packedGroup 6 0x4343f2811d01be038408085c904f50476084809900ee01d4513410d8f3625ac184834e8217042c08380750bc636ec21c8d4e821701d46d48da51a9210e43ef41098f361252083c7b906221e92082cd851b8e135c6db410192d625fc478409b813601dc03d88090fd601243ef8401010e113401684650dae1a141e8808081372024080809b04b2211c2b9815a813722542c6878f0a16200425a83d9020a153c5a0809b0afa007443e410580f601d403c8d8f087a153c1288d82820301ec03c80870102200c1e886810d12149436688010a121ff207fc201017103e607c80b8819b0f6411d402f843e00ba05dcaf715f2176a028c43100a22882024c2f3010e171c28680cd136a403c0ff899f017601242e340cd8b8e143404381ff136a29a2036cc7f1a4210e4688404580da24c200bca57019a0394022843f15221eac00b87c70a6603fa066c045087e2a4464b86e90f560dcc29884b0808b0114066802d087e2a4446e896501ca0dcc3d580b90ab603fe3a784b081f343fc0404045805a11d421f87ab01f210c42c98373008a00b41c284b0819b033422287e681e30f1436240ef8a1a1b62076ca910b6503762c583470b9e0a54342833b04c1010638787ef0e1a039402040d789521b3a04fc547013d02562448094811f138404740d186d2093a060c5710ad2121a056c53304f9029e44789f0811b0a940ca83a520be2162021c509011a029c05682f5018225cc4d080a7149e16940468a0b010202e42c5800507fa25c4349872f032e010a060c0a7011a02e405682f5018203442d085a31329034604080d1074e152c10b80d7064603b406e84fd08c503b62c5855d12e219d43a140dd89fa06a206bc08101a222a427e83231f2d03462c5898d143e28b42d187430cea25c41fe8973000903060468024815b152c10b8007015a0304061c5c10ae21dfa056c6d90011029e04680b90a1a141c17a80a7095a085c00380c1021e0022053c5070a1a0dcc26180a7000e02b4060cba5134902b64278005006e020462e82d901d223e415f8bbe814f0f9c144408d854a030c28380a70a1a26945378209011a02b406880c1017103462e486090d410306283850d14de26942d1820905520c341678675202e03041e9888a81830c1461b8707000902b6061850d0a0e029c4d28a6f0412023405682a50eb20c1405c8c53036e04ec09681371116127454480c101d2001406884ad071610b2068c3eb0329030662c82291bed029e05382a5015a030406b80dd029a034400280ed18a606dc09d8c5d09f629ec78d40ed97da0a4c2a685c914660cfa06ec4f301ae03042ca80b901ba0c3422c884318ba2a045c040dd81ae02b415282eb18a606dc09d813710ce03cc22b80db888e001206bc0c3017203042798595060a020c3838005017e03a4542898c81a31d641e140c18182030e5f682a5064d03060608321110d030651684f30172268406780bf805a21c400240bb8412023205cc087014325740238027014202e43d88957014f2c942838a912046029c51940b9808e009c152878303ae0bb418e82ea8143021c4ae8027008e02e4041895701421ec205cc93712b2021c4ae8047004e0c14383800516ee02e44ab8a89090225341ff8947072a24ec21d40b9810e25744ac85950175021e0138047060a24dc04389590b360bcc0a6850d12ae02ec80e856f069102b630f83a4811b0bac3a38006810f18fc013406f829e0202013c02712b201bc043808d12ba0004013895900de02344ae84af0a8e2d044a683670462011c040892b05ca099c38788350e1a053c87c8300811b32942a384af06fd021e013895900de22cc4ab813503ba2572037c08d12ba0024548895b004e25643c1808700de0dc44ab80170a6616442db8a590e1a2d2437185cb07aa102455482b706e61ad2037c937005a0014202806e810f24dc0238037002e255c043802d0ab20012046c02712b2188c226802712b224dc4ad802d000a14244ab85030809009e01384fd126d009e495804704961df42cd808d12ba1c3c386870b0e2e43e47e086730d22009c4888009100e1304288854101022fe433e8fbd17e6069406281e2804f02344ae892b004e02e44ad4027804e1734266808d12ba1c3c38b86910e163f0438686c121f2166c49582e51132406c37283310a7215042a18295018a02b461d87ac815b02040d2848b12ba24ac3be878104622ee418082b5029202b40b6814f129a196c12182cb000902b63c081a50efa1ebc83a88a702ad009e046895d0e1e1c5c348870b1f821c3487c858512561df43c080b912b60b9444c901b0a7215042a1808117f219f432081a5052a03143d79075004e08c45dc8301056a05c42294027805a011c61d895704c2009c1848373015902e629d803d0101023605c850d12ae023449b859b16ae02ee0028379005a251c3cb83c081732a2c04640b38b1a3f4a046c911011a24dc2868957128e1d14377860707320202046c937128e0e5448884cd074e0232057cb57000902b60568b48809314344b74047808e2574024850d19c9012602486d912dd027e257850b0d750126024895919c601be357895680931334023895d12b6227449b84fd19ca1434040823300920e0c1d48947072a3cbc22482468093256c252889d0a6a00b400285890a76147a023c09f12b2165444e80af0092)) (q (ReplayFast.packedGroup 6 0x8c577409581fe28aa047c08311b2002c36c408383f602e203bc0b9017e221203ac13d00e901c61078077049a365202bc44700ad019e41581fb106d017642a85351039011615581fb002e02d44128823107620b2021c05d0a1a011412c80430a12126c05b89bb01910116022805d8a1a0bcc06140458a1a2a2c012805d00861434284818900e2113421f83a7106227f40228a9b195e18ac2c7889f00ce288c800830b168a038a033c02d0e121b7c1b980df149e019c33a8693019501c628688ec80c70d3452780df137d0176286855715161424047806305e617042b8805d1fed018e28684cb07ba010c286855715160c8c038804515120c2c1d3808f012a3f64031850d15160c8c2ab808f044501c628683e50995010e4b680428027002c2a580ef00120bd40098703042e023c4ee8b2512ee0f747918f6917de3d82009c0ef05ea0024005858f064625dc00984a7001603bc17a82c9044d004e1918977179e004c2d6807106460ea4009407d80fa163c580849480fb002c2ec84c7099615f4036c3dd01b1017681186da809714ec01e400b809612b400580f30a1a141c2aa902304c604045558a7908ad012e00580370a1a03bc080804b021e1324469857d095617645b3855504c6092405b8fdd0bf22aec0b0823d003a1cda025c5550986002c164850d01e62aac08085070506115a005c50707ce13243ae80f307ce041402e83e907c2025c03e84c90df2031c2be905f010614342c785550dfa09740808aab01b211ac08383750222002c114829e801731ec6848d1918fe348403681e100960d5c0d7800a820f2aac5118d2104523d5a082c0830b1e043c1f583e30bb50176077832320be1434283800912ee01741f381010bf628c2080c0f3089d03be15283050b1e020c37e826881db417c0ca40e1851a0ab206fc6a308c5034e33785610d15032e065898516f222d2065c5a501a624bc065842081a71e7c19840678d822c4c03340cb841207ec46840c9854e155a05ac82f00ae23a2059c09d11921c32005c00b0e3502be005818a8153002c82540a580161cf2051c00b0c51027e00587ae8137002c89740998016195a045c0b504290226226804880ff30dc07486c880f7087479b407991c2209c07487c480ef094c10740758016417c6d18fd92046013c7b88e1b00ee3e1c6468f7907ea01d430c865100f23e0c09381391cce217c7638939019210e405e808905c607344e88f3f04960cb413582a680f30d5420d83ab072d01de7ec802100f2417c8118fd9003a0084027807b00ee386c7b8807f1f0604e40c88489037e23c423383ec80ff10fc20d83ab12fa24cc0ff84cb145501ee70d8f711b4605ac49c81730272047c0dc8e9f1f06399c0b1816908a23dfc7f28f79075610dc40d40779fb2008403b80799fca3de203bcfd9009e386c8118f710072007400d801f20be368c1aa80771d8e02f403c8e9f037e058c0b484511efe0fbc16e83cc80f3002c82f8da31fb2007c00d90231ee2013c70d80771d8e02f41aa8039019601e47c181271cce0ba404582c10c2a055453b8f6713ba001a03cc41b0b7501de09c8f83070e31e203ad09720fa1dd47c18127022e399a01dca7903da085a006c0e50075002e0058593001a03b4005400d81021c3487c83d10171002e005876b03f6021c404400b81361ef4040807700f2220c341864b0136009c005874d101201dc03a8179001a02bc021400d83fe1ff2005c809013601fc00582f100ee01ec03a8bd91b42003474e407f801601dc03d8075115e0c8c3de80990f160c5403f409980161ef419188af00ee01ec03a831100ff3a8c0068da6801701fc245800b013e0264052409f801602a43b0409980ee01e4040888321f207a203fc07900fe026405180751b26061c5da809e815307ec3bb40a580ee01e43b0875f17aa16743b1409981020264052880100fe01dc03c83010d021a241b388030d9a1abc3fe40998016178c04c40a5801602a404cc0a5013102a603f80a3099a258c05490e9001902a603a8079107a135c6bb85e31072362a03fc0a30016163403a90ef087a02a4434807f048a040405b815f08d207bc2d485a7022a258c40080b3020a034c2f18d7d09ae3692069cdad1b76353c21c839c8167002c080848321de027e0c2872080ff01fc00580a9087a01d41f0809f1002258c082407f814602cc1f08869001602a421e90ef00ea027c400807f0242002c04f880101de01d45c8817f01a6135c2f18da481a735e46b38d7d065e081203fc0a9087a30742aa8035075201fc26884cf1b0102ce00580a48147002c05180a90016028c21e807700ea02cc123803503e20d94400896301a6026406f84d707c2354206fd03100ee178c75040d39d5e3a4c26b8ea88167002c077876b0ffa080402340a580ee01e43de80810d7a166c04f880081470f84373409980ee01ec03c87bd01021dac40188830a6a2a5c290400d8b1a0614602400b813202cc48a807500f601e46c7800b0f12369a005c07b016601d404c800b1b7e04242f18dbc8017026403a807b016624540a08da70f36180c6a681091b7a041c21c8db5074e01d403d800d0016028c05284cd09ca360c16380d3041902ce04c80df00ea01e456480b281bf04243cd809900ea1f7406f85a90b4e0c8c40089630c3e047408286030215037e3cd87dd0b1a) (ReplayFast.packedGroup 6 0x207c025882c80bb1c3480b8b9d0009015e548805d00ae22ec29a89cc80ef0c840064017801202cc0068009013a1c3480b802d01261ba2006c96f00d200344428a910e1e1c5c348870d21f2405c0408017011e01dc05c848501f628240ca8305054a018482f82ed20dd00364b78017013a1c3480b90f90102003405c409381ca03e203fc3a90c42329203cc30900c101ce235801080df010c534406983fe02e2026c0e900d1003600690fe8047008c026406d804604a2033c02303d5018601185da80bf0274386901701f1016624080108027023c00b805900be2a442d780130052011c05f81fb1051017e00b810f002e212436c801680b303cc00b40418cfa09345dc4017826a005c5048017133e101c013403380be267a00bc0610066164c00b87b10172010402c85b50e160bfc0fd88c080b31ec4639401780c200cc2048059087e2374066801680671ec440687b100b200cc05c40618f6201640208593133e2b7425880e7002216d438686d500c201cc037806680c30ca44ea405980b20d2c3d8905f060e1ce43838add0f250166011848901ee0c1c02080b90f62023c2ed863315223f6400883db0126224c1ff8477088e1c3c3e18a590bbe1c3436e86d50292119428b86008067267c442875b00650106047844b00b21ec42c288850a0a1c3c386870b0daa3f0436584b1149a110c00880e715ba31545b08bc91f72144c02040598f62141403b4041933e29ac534806d010100de80681bd08d9004605c81ff0022010c52d4011808201e409a809900b223d40088061006e276a030c05911ea01e404e870d202e028c00888f500b200dc4a7401180b223d40088079013a1c3437880010b2602b2008c079013a1c5c348870b1f821c4c343870d21f20004160859300fe01640b580970132232c3b288bd0fb619f401e8b2d034a09cc06283f900c2026c15d9051002207940ab8ab68133025c02c802901fe23dc0fd894e812f0204052809680c30c445dc83010abe0ad415981570c8e41d43308099013e151403084dc814b016403c809d0e1a405c051c0fd21fd025e03c800100fe01641338928812b1c3c38b86910e163f0438690f90e7e1fdc3ed8b2d0cfa00f40d58279018a0fe415d407f8046016418386d300fe01e402087b1013a1c3437880010b260164056825e80ff0c94020c04100520162020c9db129e01040fd88f6808301e402c8a91008101b6387870d21f21dec0368c8280f3016403c802914c501e60118059091201fc18385db00f206cc47e407f93c2281c188805900fe23f4199895481130de404740598172016402181ff14b5016602c8a0314be023c2c980890b6a11145244089817221fc043c88f0101020e005884080b3016404188f480b31fb402c831f0fa901fe0fd895480f308044aa406d8a721f3202cc06d14be01e402c8a5a80f301e40368a5e80f302e40778a9113360aa406781fb00f101b6044802d011e021c43f899b000a01fc524405f8582016450482c10012017c27985af09420b0426d405f80da0c5416080090b3216cc38e8b530e161c5c3398691066209cc1fc83150a221ea40d280c50a8a199c33080a3014a017c166406d858201b402c85990b661c5c348870b0ce61c4c34383150e3a15045a987f9110a1ea419881cb015e41f41048ba7059a157c158835d09b901b627c808e8047175c036802320be09a404b806d004617542c785d720be3f64134804f017604f409b809515b6029c5bd40bb8046175c134806d0baa163c5ed80bb159a04e45b680a78336336a04ac06d027a04c4582406d9a0a01b43928aac80db01b404a85d50ad6188406c406d80da023c39280c880db02542ea856b00d902562ea858f0b1a16442b580a7011e030c39280c701920dcc1ee83e708d62aac6088c1b15b60fd41da835b012a2b7460480ff013a124438686150dc61a5c55483ce81931afc1dc83b317f9031e39280c3011e17542c785910ad62d6c7f2836b08d634146018add06f22ec2061c58d0b221c945558c24814f16342c8872515562ab204bc08f0b22036c66140238aa6025c047858f0b1a008c28784a1156a408c7ec8c0700420ea460a83ab0eae30a2011c555012e163c2c68ad5191a2ad4548802302b9025e2c8858d011e030c5ad8555014e113c04b40c3811e16342c88555018630541d9844f1851030e2aa858f0b1a12842a98ad4814f0ef41dc8c06812f300c1dd8c28812b163c2c6811880cb04cc09c905f00c9024610d88ae811f24dc047804303fe28aa047c0911456023c01681b117360e2c0808caa811f28c404780950122161404b809d0e1a1904517853511b1025e518808f14562a44014898d0b3218b42d9870d202e025c29a81fb12b5025e44b88210e82174446a409594620244515808f002602743869017012a002c0778037108202e4518809d0e1a405c04086af012e2e74053409790ae012c43540958016256c4e390ff01ca132c37482a306e6286c3e982d910d902460478a310b0a03d404e9107012218e42998a2e812328c404780f5013a1c2c3868a91143e165c12f802d0b9a1b8c25c8aa9094624dc1b984bd0121023e0478a2b146204d404a80971462027438b8867017227cc1a88080812f025c1828a31011e28ac04a809d0e1a172405c886707ae1c1c0194097811e1ed45154095811e025446c8489084a))) (q (q (ReplayFast.packedGroup 6 0xf6c4d68a79003a0a240388013062a22b2024c04900a3155402f40498006219201bc03719d601447b54037809201746744001806e000203eca8b0001006e00d809080f707740004077803602c203ac2e10001009600d802480cf006c7ee40558036015201fc01b007d00ae00d802a80bf171c000405985e2000202bc5b9000101362d480008097169c000404780360c8a022c01b1411010e00d8a0c8083006c4c1403d8b7a000201cc5c3000100ce033808a8053006c4ff402780361efc4874023889a000200dc00105e60004021896f00320232001c003000100665c98000802f086410b80b70062045200ac5e31e79004e6738f6300ba01447af83a31eb900462858000801b339c1148f328017188c000400980860006005800901060002005c00b0171000605c8001002a002e0fd8026800302e40238081001a00043a4800b005a19e485f83a10d260aac008804100650046016800b0e9219143468679217e0e8434982ab00222c4c02088d680230104009400d8102002c023802d001a0c44168400d800a00340234001808e00040088017007a07cc0fd80328023000404480290125000600280b90032002c0008aab01a50036005801901721fec05c8019001603a4188807701b9002e05c800b03fe024a005c029000a00e400d800d0a6a02e4013804b00fa002c02b8045008e0204071831105aa013402c8023002100e600d800d0a6a0054013401b889e2aac24c807f0072017c35780870036012a01cc6d900721dca02fc05f04263ea2037c2a90b3e1972032cf5d00c23d7a031c0eb00ba115a008c149002101861d7808e80bb0ecc04740518772023a027c503011d01261d5808e802311b4008403987b20042011c411002100862c58562803b1d1c14780228033002402e802d070a043c0068409168e03942e6837101022a3404383c714961bcc7fd90ff0141002604981ff0141000e81180370042046c00485551fb2007c0278019192e408c01b80030042046c00485551fb2007c00c82170072417c0478043003a018402887d1024a04dc02486691d823d3c7718d9f1cbe077c44980bd07260e4410381a1020602a2024c049000a018c14c8db106f22842031c75512090146028808e80c30e54030805111410186560889280a31104002401d8006010c52681fd11dd006610b808f09e6010c035843f0b7a11340038019149e082410e898f132e0de479a4019800e00641ca807a803301bc01680050ef20de407840098042002401080370032315c2a9801d027a326a00ec021006e006462b85530236000c8118043011e13f400e8f53043a3c3a00ec4fd1126082478d83ab1e09006e1ca808e803300dc01080090032171c09890230b7e15cc216801b0236000c021808f00a2019400e405193da155a00cc11b027a3f643d980188043188c09e8b92803b02547ce8f9707563e42004c00300d2010c004401b806e012409e8fd91726007c10b80750442001a001c01b0006053409e80488007006c01b902300863f6482f801f003a00840278fe500a2154c08980610736000a030c4eb064601d409e806109b200fa001c11309d60c8c2e38065026e049404780951f3a3e4470f841b1f2e13ac0318975011e318400182ae812b0ec41db86f680c3023c03a813d0e223d7a028c55710b6098c19a80e107d9006e01b90230086142c2aa8fd90236023c82f80ed003e006c027885b04c60a0c53e894b064601840288065012a00142208096812b0c8c04b8095147607fc49e40979e8a087477d4095a0ca1e5a032c08f073a218433287f300a901867ec801d003e16f4226811b2046001c030806518c2058405b809480c30c8c04787c10ace018204ac139024e0c8c82f90230492025450a8161046e01944b087c11ec902560e385ef02cd00de81180430b522a2c285854f0aaa3f6404a905f003e2d5c17880ed10b6098c134828314fa00b414885c31296049c060841f06861eec1458c1310d2295401b852b00ca00443f18961078e11847b784bf11090256021896e801300244824061908a08244464015889603b40ca830507c20fa403085cb091a005400890210d4d00060008cc4812700045364087800229ba03bc0011025017e0008b5480bb00045a740578002202a025c00114a5011e0008a0e808b0004445403d80022512019c00111d5009e0008902802f00044e74013800223ca006ca71000301dc000400983f6257a000c001002e002c04785050012000406b870f0e1a1b0406d802d067e0dcc2548027000900060098001001a00241e48016800300cc0348a09013a02e404380010172005c12580090a2201a43a8885303ea0252019c0690065009e055841d00220fec2ff4017808e33840fd80090d1e16bc46b80050f9e20a2006c09d0e1a405c03480050172221407480f88013004c004800d0dd2039402f4009802602e40fd80b9001a0024077809d0e1a405c0168a910b5e0c8404788d7016a005c3578027173a0112013c08f013a1c4c34388e7082e237a00bc58500ae1902004c027001a005c03b804b00162104040800d002e01dc004809d011e036c025800b09960dcc263849f03ea092c2e6870b1522164c280803d000a2fac4ff403d813a1c3480b90ff0b061e1c32f803d0fee116c37a82350471012e004809d1522023c07980db00ae07ec05a86af00ba) (ReplayFast.packedGroup 4 0x224c2668539096e085c0238027002f33e426b8cb880270034009401584be269a009c047099a0e9c657802501bd000605c81ff05520b0426685390412004c18a8ba701aa01bc33b80e503921a5419882950452011c2ab80030002005c65c401380120112000c0770001003602c8000800f00f4000c01900120004003801300fa008c2a78555003a0f941958479003e26b402d8bff001a00ac11480148057178c678401f800e00041ed8bf5005d0076003800100fa15541d383db003a007c0158cf117ea2cbc017c57b147a01d2015c001000e01f42a7855500b600744d683a7003e33ac10185e3005e02e483284390449007e03082291e6d007667482291e69000600080078032001c0098017024e0e9c00e89ac800f0064003848900060f6c03c801e803b154400e401f808e002400183db002600dc10b8caf003e00c401a805700660ea4068802f005607f402a4037800602144d640078026008c003401d808e0072003c009000e00b4009843f000a02e40ff8036800f00640728039000e001405c80e918b900e610c821700ce007c3944037933e2acc526402f80ca339a009c051002500760038147005e00fa009c0030092002c1d38037007215cc1f283dd01b201cc009848f19e201747bb4013801601241d38037007215cc1f3804d0052)) (q (ReplayFast.packedGroup 2 0x14e4022800381720c54008804b0552155c14a83310d2a19dc7fa820309d613a40364001800201a45344001801214ec000800d002a14e4266800d0026000c007803b00d6001c2aa8062800713341d3800300120034000853b002a003400084cd0a7200640208893096e085c0238053002d0066006800103fe) (q (ReplayFast.packedGroup 1 0x7fc0224001957e14e4000800b00f6006c21f8023000e000c0168029000a02241fe8b130d1a003c4ad804f0965003e01084a30085001e000801b157e) (ReplayFast.packedGroup 0 0x12003405c8003000201a44cf82a916ba087439840038172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31767 : (runProg 6 (evenMask 217) (s31767,get4 s31767 0) p31767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h48 h63 h64 h76 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31767 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4655 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z882 18),(R Z5621 u107 107),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u57 Z2095 57),Z6606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3331,Z7105,Z3331,Z3331⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5031,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5956,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6761,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3594,Z7298,Z3594,Z3594⟩⟩,⟨⟨Z493,(R (R Z5294 u48 48) u112 112),Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),Z6144,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u20 Z2681 20),Z6854,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3833,Z7604,Z3833,Z3833⟩⟩,⟨⟨Z683,(R (R Z5436 u48 48) u112 112),Z683,Z683⟩,⟨(R u102 Z1744 102),Z6344,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2963 121),Z6964,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4287 u48 48) u90 90) u112 112),(R Z7763 u28 28),(R (R (R Z4287 u48 48) u90 90) u112 112),(R (R (R Z4287 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4925 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R (R Z5674 u100 100) u107 107),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2161,Z6668,Z2161,Z2161⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z306 7),(R Z5203 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z6000,Z1210,Z1210⟩,⟨(R u57 Z2509 57),(R Z6783 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z7363,Z3641,Z3641⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5336 u90 90) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1600 u93 93),(R Z6196 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2743 u61 61),Z6878,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3875,Z7639,Z3875,Z3875⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5489 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6440,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z3032 57),(R Z6995 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4372 u93 93),Z7796,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4958,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R (R Z5768 u48 48) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2244,(R Z6721 u28 28),Z2244,Z2244⟩,⟨Z3443,Z7194,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R Z5229 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6038,Z1341,Z1341⟩,⟨Z2581,Z6814,Z2581,Z2581⟩,⟨Z3708,Z7440,Z3708,Z3708⟩⟩,⟨⟨(R u76 Z594 76),(R Z5376 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1643,Z6236,Z1643,Z1643⟩,⟨(R u63 Z2842 63),Z6898,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4064,(R Z7696 u28 28),Z4064,Z4064⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5525 u48 48) u93 93) u100 100) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1842,Z6504,Z1842,Z1842⟩,⟨(R Z3119 u128 128),Z7031,(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u82 82) u118 118),Z5824,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R Z2316 u61 61),Z6741,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3524,(R Z7250 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),Z5269,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z6096,Z1388,Z1388⟩,⟨Z2646,Z6835,Z2646,Z2646⟩,⟨Z3763,Z7582,Z3763,Z3763⟩⟩,⟨⟨(R Z646 u93 93),(R Z5406 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1677 1),Z6288,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2947 57),Z6928,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4203,(R Z7735 u28 28),Z4203,Z4203⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5564 u93 93),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6560 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3230 63),Z7062,(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R (R (R Z4596 u48 48) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4667 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z926 20),(R (R Z5632 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u121 Z2115 121),Z6624,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z7116,Z3341,Z3341⟩⟩,⟨⟨Z268,(R (R Z5038 u48 48) u112 112),Z268,Z268⟩,⟨(R u71 Z1167 71),Z5964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6766,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3609,Z7303,Z3609,Z3609⟩⟩,⟨⟨(R Z517 u12 12),Z5305,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1546 126),Z6162,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2694,Z6859,Z2694,Z2694⟩,⟨Z3854,Z7612,Z3854,Z3854⟩⟩,⟨⟨Z689,Z5441,Z689,Z689⟩,⟨(R u102 Z1757 102),(R Z6409 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4308 u90 90),(R Z7767 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4930 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 (R u18 Z982 18) 20),(R Z5685 u100 100),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨Z2183,Z6694,Z2183,Z2183⟩,⟨Z3390,Z7156,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z315 7),Z5209,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z6008,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),Z6787,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7380,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z582 76),(R Z5344 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1604 u127 127),Z6204,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩,⟨Z3879,Z7654,Z3879,Z3879⟩⟩,⟨⟨(R u7 Z719 7),Z5499,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6456 u28 28),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z3048 121),Z7006,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4396 u48 48) u93 93) u112 112),Z7827,(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R (R Z4396 u48 48) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4962,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u93 93),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6725,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3449,(R Z7217 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z389 1),(R Z5238 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,Z6056,Z1360,Z1360⟩,⟨(R (R Z2611 u82 82) u118 118),Z6818,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3715,Z7455,Z3715,Z3715⟩⟩,⟨⟨Z599,(R (R Z5385 u90 90) u107 107),Z599,Z599⟩,⟨(R Z1654 u128 128),Z6252,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2855 120),Z6908,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4086 u107 107),Z7705,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨Z758,(R (R Z5530 u93 93) u100 100),Z758,Z758⟩,⟨Z1885,Z6524,Z1885,Z1885⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7036,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R (R Z4486 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4996 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1128 u82 82) u118 118),(R (R Z5838 u48 48) u112 112),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2339,Z6747,Z2339,Z2339⟩,⟨Z3550,Z7258,Z3550,Z3550⟩⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨Z1392,Z6108,Z1392,Z1392⟩,⟨Z2661,(R Z6840 u28 28),Z2661,Z2661⟩,⟨Z3783,(R Z7589 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R Z651 u93 93),(R Z5421 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z6304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2951 121),Z6934,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4225 u48 48) u112 112),(R Z7740 u28 28),(R (R Z4225 u48 48) u112 112),(R (R Z4225 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6570,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7072 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4622 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5638,Z958,Z958⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨(R Z272 u38 38),Z5047,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1174 71),Z5978,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u63 Z2415 63),Z6771,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3614,Z7326,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1557 63),Z6174,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2719,Z6865,Z2719,Z2719⟩,⟨Z3861,Z7619,Z3861,Z3861⟩⟩,⟨⟨Z699,(R (R Z5466 u48 48) u112 112),Z699,Z699⟩,⟨Z1767,Z6418,Z1767,Z1767⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4330,Z7774,Z4330,Z4330⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1023,Z1023⟩,⟨Z2188,Z6712,Z2188,Z2188⟩,⟨Z3417,Z7172,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5215 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),Z6018,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2547 121),Z6792,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,Z7412,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z586 76),(R Z5348 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6218,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2770 u118 118),Z6889,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3883,Z7676,Z3883,Z3883⟩⟩,⟨⟨(R u7 Z725 7),(R Z5513 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,Z6472,Z1826,Z1826⟩,⟨(R Z3092 u64 64),Z7012,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4407 u93 93),Z7851,(R Z4407 u93 93),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1080,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1080,Z1080⟩,⟨Z2295,Z6730,Z2295,Z2295⟩,⟨Z3471,Z7223,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z404 1),Z5242,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),Z6068,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2620,Z6823,Z2620,Z2620⟩,⟨Z3729,Z7567,Z3729,Z3729⟩⟩,⟨⟨Z615,(R Z5392 u90 90),Z615,Z615⟩,⟨(R Z1658 u128 128),Z6262,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2911 120),Z6919,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z4097,Z7715,Z4097,Z4097⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5551 u93 93) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1895 u38 38),(R Z6538 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z3198 126),Z7051,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5012 u107 107),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5848 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,Z6752,Z2346,Z2346⟩,⟨Z3570,Z7266,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z467 76),(R Z5280 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),Z6122,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2665,(R Z6845 u28 28),Z2665,Z2665⟩,⟨Z3803,(R Z7594 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z656,(R Z5425 u93 93),Z656,Z656⟩,⟨(R u65 Z1704 65),Z6314,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2955 121),Z6939,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4240,(R Z7746 u28 28),Z4240,Z4240⟩⟩,⟨⟨(R u65 Z856 65),(R Z5588 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z6586,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3320,Z7076,Z3320,Z3320⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5666 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2149,Z6652,Z2149,Z2149⟩,⟨Z3375,(R Z7131 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u102 Z293 102),(R Z5198 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u20 Z1193 20),(R Z5990 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6776,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1566 63),Z6188,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2731,Z6870,Z2731,Z2731⟩,⟨Z3866,Z7627,Z3866,Z3866⟩⟩,⟨⟨Z703,(R Z5479 u107 107),Z703,Z703⟩,⟨Z1788,Z6425,Z1788,Z1788⟩,⟨(R u57 Z3022 57),Z6984,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4348,Z7781,Z4348,Z4348⟩⟩⟩,⟨⟨⟨Z35,(R Z4948 u90 90),Z35,Z35⟩,⟨Z1046,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1046,Z1046⟩,⟨Z2207,Z6716,Z2207,Z2207⟩,⟨Z3427,Z7180,Z3427,Z3427⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5222 u93 93),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1277 121),Z6026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,Z6809,Z2560,Z2560⟩,⟨Z3666,Z7421,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5357 u90 90) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1635,Z6228,Z1635,Z1635⟩,⟨Z2825,Z6893,Z2825,Z2825⟩,⟨(R Z3939 u107 107),(R Z7691 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5517 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,Z6488,Z1833,Z1833⟩,⟨Z3105,Z7020,Z3105,Z3105⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨Z88,Z4981,Z88,Z88⟩,⟨Z1104,(R Z5812 u107 107),Z1104,Z1104⟩,⟨Z2304,Z6735,Z2304,Z2304⟩,⟨Z3505,Z7240,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5251 u48 48) u100 100) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z6080,Z1373,Z1373⟩,⟨Z2634,Z6830,Z2634,Z2634⟩,⟨Z3742,(R Z7578 u28 28),Z3742,Z3742⟩⟩,⟨⟨Z623,(R (R (R Z5398 u48 48) u90 90) u112 112),Z623,Z623⟩,⟨(R u1 Z1668 1),Z6278,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4108,Z7728,Z4108,Z4108⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5559 u48 48) u93 93) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1905 102),(R Z6548 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z3209 126),(R Z7058 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5906,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2358 62),Z6756,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3579,Z7288,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z479 76),Z5287,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R Z6132 u28 28),Z1461,Z1461⟩,⟨Z2674,Z6849,Z2674,Z2674⟩,⟨Z3823,Z7599,Z3823,Z3823⟩⟩,⟨⟨(R Z677 u30 30),(R Z5431 u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1726,Z6328,Z1726,Z1726⟩,⟨(R u121 Z2959 121),Z6960,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7752 u28 28),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨(R u18 Z873 18),(R (R Z5610 u48 48) u112 112),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u7 Z1997 7),Z6596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3324,(R Z7097 u28 28),Z3324,Z3324⟩,(R (R Z4649 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4659 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5625 u48 48) u112 112),Z917,Z917⟩,⟨(R u57 Z2097 57),Z6614,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,Z7106,Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5032,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5958,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2384 126),Z6762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,Z7299,Z3595,Z3595⟩⟩,⟨⟨Z509,(R (R Z5296 u48 48) u112 112),Z509,Z509⟩,⟨(R (R Z1472 u30 30) u61 61),Z6148,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u20 Z2682 20),Z6855,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3835,Z7606,Z3835,Z3835⟩⟩,⟨⟨Z684,Z5437,Z684,Z684⟩,⟨Z1746,Z6348,Z1746,Z1746⟩,⟨(R u121 Z2964 121),Z6965,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z4288 u48 48) u90 90) u112 112),(R Z7764 u28 28),(R (R (R Z4288 u48 48) u90 90) u112 112),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4927,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2162,Z6672,Z2162,Z2162⟩,⟨Z3385,Z7150,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z308 7),(R Z5204 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),Z6002,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2512 57),Z6784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7364,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z5340 u90 90) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6198,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2744 u61 61),Z6879,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3876,(R Z7643 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5490 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6444,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3033 57),(R Z6999 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4386 u93 93) u107 107),Z7799,(R (R Z4386 u93 93) u107 107),(R (R Z4386 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4959 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R (R Z5769 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2245,Z6722,Z2245,Z2245⟩,⟨Z3445,Z7196,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R Z5230 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,Z6040,Z1353,Z1353⟩,⟨Z2589,Z6815,Z2589,Z2589⟩,⟨Z3710,(R Z7447 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z595 76),(R Z5377 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1644,Z6242,Z1644,Z1644⟩,⟨(R u63 Z2843 63),Z6899,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z4068 u93 93),Z7699,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5526 u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1843 u40 40),Z6508,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z3120 u128 128),Z7032,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4455⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5826,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R Z2318 u61 61),Z6742,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3525,(R Z7251 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z436,(R (R Z5270 u48 48) u112 112),Z436,Z436⟩,⟨Z1389,Z6100,Z1389,Z1389⟩,⟨Z2649,Z6837,Z2649,Z2649⟩,⟨Z3776,Z7584,Z3776,Z3776⟩⟩,⟨⟨Z647,(R Z5413 u90 90),Z647,Z647⟩,⟨(R u1 Z1678 1),Z6292,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6929,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4219 u107 107),(R Z7737 u28 28),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5566 u48 48) u93 93) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1957 102),(R Z6562 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3231 63),Z7064,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4668 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R (R Z5633 u48 48) u112 112),Z928,Z928⟩,⟨(R u121 Z2117 121),Z6626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,(R Z7118 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5040 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1169 71),Z5968,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2401,Z6767,Z2401,Z2401⟩,⟨Z3610,Z7320,Z3610,Z3610⟩⟩,⟨⟨(R Z518 u12 12),Z5308,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6168,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u120 Z2697 120),Z6860,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3858,Z7614,Z3858,Z3858⟩⟩,⟨⟨Z692,(R Z5446 u100 100),Z692,Z692⟩,⟨Z1758,(R Z6410 u28 28),Z1758,Z1758⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6973,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4315 u93 93),(R Z7768 u28 28),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4931,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z983 18) 20),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨Z2185,Z6700,Z2185,Z2185⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z316 7),(R Z5210 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z6013,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),Z6789,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7385,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5345 u48 48) u90 90) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6206,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2766 u118 118),Z6885,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3880,Z7663,Z3880,Z3880⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5509 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨(R u121 Z3059 121),Z7007,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4400 u93 93),Z7828,(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4966 u93 93),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1076,(R Z5792 u107 107),Z1076,Z1076⟩,⟨(R (R Z2267 u12 12) u48 48),Z6727,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3456,Z7219,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),Z5239,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,Z6060,Z1361,Z1361⟩,⟨(R (R Z2612 u82 82) u118 118),(R Z6819 u28 28),(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,⟨Z3716,Z7472,Z3716,Z3716⟩⟩,⟨⟨Z605,(R (R Z5386 u90 90) u107 107),Z605,Z605⟩,⟨(R Z1655 u128 128),(R Z6254 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 Z2858 120),Z6909,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4092,Z7706,Z4092,Z4092⟩⟩,⟨⟨Z761,(R (R (R Z5544 u48 48) u93 93) u112 112),Z761,Z761⟩,⟨Z1888,Z6528,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7037,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4488 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4997 u100 100),Z141,Z141⟩,⟨Z1129,(R (R Z5839 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2342,Z6748,Z2342,Z2342⟩,⟨Z3563,Z7261,Z3563,Z3563⟩⟩,⟨⟨(R Z461 u12 12),Z5275,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1393,Z6112,Z1393,Z1393⟩,⟨Z2662,(R Z6841 u28 28),Z2662,Z2662⟩,⟨Z3787,(R Z7590 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z652,(R (R Z5422 u93 93) u107 107),Z652,Z652⟩,⟨(R u65 Z1698 65),Z6308,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2952 121),(R Z6936 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4227 u48 48) u112 112),(R Z7741 u28 28),(R (R Z4227 u48 48) u112 112),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5573 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1968 102),Z6572,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩,(R (R Z4623 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z5639,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2136,Z6644,Z2136,Z2136⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩,⟨⟨Z290,(R Z5193 u90 90),Z290,Z290⟩,⟨(R u71 Z1175 71),Z5980,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2423 u48 48),Z6772,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3615,Z7329,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z525 76),(R Z5321 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1558,Z6176,Z1558,Z1558⟩,⟨Z2722,Z6866,Z2722,Z2722⟩,⟨Z3862,Z7620,Z3862,Z3862⟩⟩,⟨⟨Z700,(R Z5473 u107 107),Z700,Z700⟩,⟨Z1770,Z6420,Z1770,Z1770⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6979,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4334 u107 107),Z7778,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4940 u90 90) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5693 u100 100),Z1032,Z1032⟩,⟨Z2194,Z6713,Z2194,Z2194⟩,⟨Z3422,Z7173,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),Z5216,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),Z6020,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7413 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5353 u90 90) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6222,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2777 62),Z6890,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3886,(R Z7688 u28 28),Z3886,Z3886⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5514 u48 48) u93 93) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,Z6478,Z1827,Z1827⟩,⟨(R (R Z3093 u28 28) u64 64),Z7014,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4973 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1082 18),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2299,Z6731,Z2299,Z2299⟩,⟨Z3472,Z7224,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z405 1),Z5243,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1365 u28 28),Z6070,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2623,Z6825,Z2623,Z2623⟩,⟨Z3733,(R Z7568 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z618,(R Z5393 u90 90),Z618,Z618⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6920,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4098,Z7716,Z4098,Z4098⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R (R Z5552 u48 48) u93 93) u107 107) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1897,(R Z6542 u28 28),Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z7055,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z194,Z5013,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5855,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,Z6753,Z2347,Z2347⟩,⟨Z3572,Z7270,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z470 76),(R Z5283 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),Z6124,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2666,(R Z6846 u28 28),Z2666,Z2666⟩,⟨Z3805,(R Z7595 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z657,(R Z5426 u93 93),Z657,Z657⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R u121 Z2956 121),Z6940,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4246,(R Z7747 u28 28),Z4246,Z4246⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z5591 u48 48) u100 100) u112 112),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u7 Z1993 7),Z6588,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4921 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5668 u100 100),Z969,Z969⟩,⟨Z2151,Z6658,Z2151,Z2151⟩,⟨Z3376,(R Z7135 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z294 u72 72),(R Z5200 u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1194 20),(R Z5992 u28 28),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6780,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3632,Z7347,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5332 u90 90) u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1574,Z6190,Z1574,Z1574⟩,⟨Z2735,Z6871,Z2735,Z2735⟩,⟨Z3868,Z7628,Z3868,Z3868⟩⟩,⟨⟨Z704,(R (R Z5481 u48 48) u112 112),Z704,Z704⟩,⟨Z1789,Z6426,Z1789,Z1789⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6985,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨Z4352,Z7791,Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4952 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R Z5755 u107 107),Z1047,Z1047⟩,⟨Z2210,Z6718,Z2210,Z2210⟩,⟨Z3428,Z7181,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z5225 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6028,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u18 Z2570 18),Z6810,(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3668,Z7428,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5361 u90 90) u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,Z6230,Z1637,Z1637⟩,⟨(R u63 Z2836 63),Z6894,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4056,(R Z7693 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u71 Z742 71),(R Z5519 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z6492,Z1834,Z1834⟩,⟨Z3107,Z7021,Z3107,Z3107⟩,(R (R Z4442 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5817 u48 48) u112 112),Z1105,Z1105⟩,⟨Z2308,Z6737,Z2308,Z2308⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z422 65),(R Z5253 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z6086,Z1375,Z1375⟩,⟨Z2635,Z6831,Z2635,Z2635⟩,⟨Z3752,Z7579,Z3752,Z3752⟩⟩,⟨⟨Z625,(R (R (R Z5399 u48 48) u90 90) u112 112),Z625,Z625⟩,⟨(R u1 Z1672 1),Z6280,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2941 57),Z6924,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4114,Z7729,Z4114,Z4114⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5560 u93 93),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R Z1923 u103 103),(R Z6554 u28 28),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7059,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5942,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2367 62),Z6757,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3589,Z7294,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z481 76),Z5288,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1464,Z6134,Z1464,Z1464⟩,⟨(R u20 Z2675 20),Z6850,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3824,Z7601,Z3824,Z3824⟩⟩,⟨⟨Z679,Z5433,Z679,Z679⟩,⟨(R Z1734 u38 38),Z6334,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2960 121),(R Z6961 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4284 u90 90),(R Z7753 u28 28),(R Z4284 u90 90),(R Z4284 u90 90)⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z5612,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z3325,Z7099,Z3325,Z3325⟩,(R (R Z4650 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4660 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z919 20),Z5628,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u57 Z2099 57),Z6620,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z7107,Z3337,Z3337⟩⟩,⟨⟨Z247,(R (R Z5036 u48 48) u112 112),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5960,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6763,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3596,Z7300,Z3596,Z3596⟩⟩,⟨⟨(R Z514 u12 12),Z5298,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1541 126),Z6154,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u20 Z2686 20),Z6856,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3839,Z7610,Z3839,Z3839⟩⟩,⟨⟨Z686,Z5438,Z686,Z686⟩,⟨(R u102 Z1755 102),Z6404,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6968,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4292 u90 90),(R Z7765 u28 28),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4928 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z977 20),(R Z5682 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2164,Z6690,Z2164,Z2164⟩,⟨Z3386,Z7152,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z309 7),(R Z5206 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),Z6004,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2518 57),Z6785,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7367,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z580 76),(R Z5342 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6200,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2745 u61 61),Z6880,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3877,(R Z7646 u28 28),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5492 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6448,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3034 57),Z7002,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4387 u93 93) u107 107),Z7817,(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4960,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1073 u93 93),(R (R Z5770 u48 48) u112 112),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2250,Z6723,Z2250,Z2250⟩,⟨Z3446,Z7200,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),(R Z5231 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z6044,Z1355,Z1355⟩,⟨(R Z2607 u118 118),Z6816,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3712,(R Z7449 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u76 Z597 76),(R Z5380 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1646,Z6244,Z1646,Z1646⟩,⟨(R Z2848 u56 56),Z6900,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4076 u100 100),Z7701,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5527 u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u40 40),Z6512,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3121,Z7033,Z3121,Z3121⟩,Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4992 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),Z5828,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2320 u61 61),Z6745,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3545,(R Z7254 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z440,Z5271,Z440,Z440⟩,⟨Z1390,Z6102,Z1390,Z1390⟩,⟨Z2658,Z6838,Z2658,Z2658⟩,⟨Z3778,Z7586,Z3778,Z3778⟩⟩,⟨⟨(R Z649 u93 93),(R Z5418 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),Z6298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2949 121),Z6931,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4221,(R Z7738 u28 28),Z4221,Z4221⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6564 u28 28),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7070,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4674,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5634 u48 48) u112 112),Z943,Z943⟩,⟨(R u121 Z2119 121),Z6628,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩,⟨⟨(R Z270 u38 38),Z5042,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),Z5970,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2412,(R Z6769 u28 28),Z2412,Z2412⟩,⟨Z3611,(R Z7322 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z519,(R (R Z5313 u90 90) u93 93),Z519,Z519⟩,⟨Z1553,Z6170,Z1553,Z1553⟩,⟨(R u120 Z2703 120),Z6862,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3859,Z7615,Z3859,Z3859⟩⟩,⟨⟨Z695,(R (R (R Z5447 u48 48) u100 100) u112 112),Z695,Z695⟩,⟨(R Z1762 u100 100),(R Z6412 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6975,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4316 u93 93),Z7769,(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4932,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2186,Z6704,Z2186,Z2186⟩,⟨Z3413,Z7162,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z317 7),(R Z5213 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),Z6014,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,Z7387,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z584 76),(R Z5346 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,Z6208,Z1606,Z1606⟩,⟨(R Z2767 u118 118),Z6886,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3881,Z7669,Z3881,Z3881⟩⟩,⟨⟨(R u7 Z722 7),(R Z5511 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z6464,Z1821,Z1821⟩,⟨(R (R Z3069 u107 107) u127 127),Z7008,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4404 u93 93),Z7830,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4967 u93 93) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1077 18),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u76 Z2284 76),Z6728,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5240 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1362 u28 28),(R Z6062 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2613,Z6820,Z2613,Z2613⟩,⟨Z3722,Z7483,Z3722,Z3722⟩⟩,⟨⟨Z606,(R (R (R Z5390 u48 48) u90 90) u112 112),Z606,Z606⟩,⟨(R Z1656 u128 128),(R Z6256 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6911,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨(R (R Z4095 u48 48) u112 112),Z7708,(R (R Z4095 u48 48) u112 112),(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨(R Z779 u12 12),(R Z5547 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1893 u38 38),Z6532,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z3191 62),Z7040,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4998 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1132 7),(R (R Z5841 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,Z6749,Z2344,Z2344⟩,⟨Z3564,Z7262,Z3564,Z3564⟩⟩,⟨⟨(R Z462 u12 12),(R Z5277 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1426 76),Z6118,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2663,(R Z6842 u28 28),Z2663,Z2663⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z653,(R Z5423 u93 93),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6310 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2953 121),Z6937,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4228 u48 48) u112 112),(R Z7744 u28 28),(R (R Z4228 u48 48) u112 112),(R (R Z4228 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5577 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6576,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩,(R (R Z4624 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4702,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2141,Z6646,Z2141,Z2141⟩,⟨Z3372,Z7127,Z3372,Z3372⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z5194 u90 90) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1182,Z5984,Z1182,Z1182⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6773,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3616,Z7332,Z3616,Z3616⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5327 u90 90) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1560 63),Z6182,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2723,Z6867,Z2723,Z2723⟩,⟨Z3863,Z7621,Z3863,Z3863⟩⟩,⟨⟨Z701,(R (R (R Z5474 u48 48) u107 107) u112 112),Z701,Z701⟩,⟨Z1773,Z6422,Z1773,Z1773⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4342 u48 48) u112 112),Z7779,(R (R Z4342 u48 48) u112 112),(R (R Z4342 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1034,(R Z5696 u100 100),Z1034,Z1034⟩,⟨Z2196,Z6714,Z2196,Z2196⟩,⟨Z3424,(R Z7178 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),Z5217,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),Z6022,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2550 121),Z6807,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7416,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5355 u90 90) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),(R Z6891 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3898,(R Z7689 u28 28),Z3898,Z3898⟩⟩,⟨⟨(R u71 Z736 71),(R Z5515 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,Z6484,Z1828,Z1828⟩,⟨(R (R Z3094 u28 28) u64 64),Z7016,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4975 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1086,(R Z5803 u107 107),Z1086,Z1086⟩,⟨Z2300,Z6732,Z2300,Z2300⟩,⟨Z3501,Z7225,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),(R Z5248 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),Z6074,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2629,Z6826,Z2629,Z2629⟩,⟨Z3735,Z7572,Z3735,Z3735⟩⟩,⟨⟨Z620,(R Z5395 u90 90),Z620,Z620⟩,⟨(R u1 Z1663 1),Z6268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6921,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z4102,Z7719,Z4102,Z4102⟩⟩,⟨⟨Z787,(R (R Z5553 u93 93) u107 107),Z787,Z787⟩,⟨(R u102 Z1902 102),(R Z6544 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3205 126),Z7056,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5014 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2348,(R Z6754 u28 28),Z2348,Z2348⟩,⟨Z3574,Z7275,Z3574,Z3574⟩⟩,⟨⟨Z473,(R (R Z5285 u48 48) u112 112),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),Z6128,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2668,(R Z6847 u28 28),Z2668,Z2668⟩,⟨Z3806,(R Z7596 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z661,(R Z5427 u93 93),Z661,Z661⟩,⟨Z1714,Z6320,Z1714,Z1714⟩,⟨(R u121 Z2957 121),Z6942,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4254 u90 90),(R Z7750 u28 28),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩,⟨⟨(R u20 (R u18 Z866 18) 20),(R Z5592 u100 100),(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R u7 Z1995 7),Z6592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,Z7095,Z3322,Z3322⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4923 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 (R u18 Z971 18) 20),(R Z5670 u100 100),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z2157,Z6664,Z2157,Z2157⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1199 20),Z5996,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6781,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3633,(R Z7356 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R (R Z5333 u48 48) u90 90) u93 93) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1584,Z6192,Z1584,Z1584⟩,⟨(R Z2740 u61 61),Z6872,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3873,(R Z7633 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z705,Z5483,Z705,Z705⟩,⟨Z1790,Z6428,Z1790,Z1790⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6986,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z4356,Z7792,Z4356,Z4356⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4953,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5757 u107 107),Z1049,Z1049⟩,⟨Z2213,Z6719,Z2213,Z2213⟩,⟨Z3430,Z7182,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),(R Z5227 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u18 Z1296 18),Z6032,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u18 Z2576 18),Z6811,(R u18 Z2576 18),(R u18 Z2576 18)⟩,⟨Z3670,Z7437,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5373 u90 90) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1638,Z6232,Z1638,Z1638⟩,⟨(R u63 Z2839 63),Z6895,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4060 u90 90),(R Z7694 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5522 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,(R Z6496 u28 28),Z1838,Z1838⟩,⟨Z3117,Z7024,Z3117,Z3117⟩,(R (R Z4443 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R Z5819 u48 48) u112 112),Z1110,Z1110⟩,⟨Z2310,(R Z6738 u28 28),Z2310,Z2310⟩,⟨Z3521,Z7242,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z424 65),(R Z5256 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z6092,Z1384,Z1384⟩,⟨Z2637,Z6832,Z2637,Z2637⟩,⟨Z3754,Z7580,Z3754,Z3754⟩⟩,⟨⟨Z629,(R (R (R Z5401 u48 48) u90 90) u112 112),Z629,Z629⟩,⟨(R u1 Z1674 1),Z6284,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4197 u93 93),(R Z7733 u28 28),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩,⟨⟨Z811,(R Z5561 u93 93),Z811,Z811⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6556 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3228 63),Z7060,(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5024 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5950,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6758,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩,⟨⟨Z484,Z5290,Z484,Z484⟩,⟨(R (R Z1469 u30 30) u61 61),Z6136,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u20 Z2676 20),Z6852,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3825,Z7602,Z3825,Z3825⟩⟩,⟨⟨Z680,(R Z5434 u107 107),Z680,Z680⟩,⟨(R Z1737 u38 38),Z6340,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2961 121),Z6962,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4285 u48 48) u90 90) u112 112),(R Z7755 u28 28),(R (R (R Z4285 u48 48) u90 90) u112 112),(R (R (R Z4285 u48 48) u90 90) u112 112)⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),Z5613,(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u57 Z2086 57),Z6602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7100,Z3326,Z3326⟩,(R (R Z4651 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4666 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z922 20),Z5630,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2105,Z6622,Z2105,Z2105⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩,⟨⟨Z261,(R (R Z5037 u48 48) u112 112),Z261,Z261⟩,⟨(R u71 Z1165 71),Z5962,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2393 126),Z6764,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3608,Z7301,Z3608,Z3608⟩⟩,⟨⟨(R Z515 u12 12),Z5301,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1542 126),Z6160,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u120 Z2693 120),Z6857,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3840,Z7611,Z3840,Z3840⟩⟩,⟨⟨Z687,Z5439,Z687,Z687⟩,⟨(R u102 Z1756 102),Z6408,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6969,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4294 u90 90),(R Z7766 u28 28),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4929,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R Z5683 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2177,Z6692,Z2177,Z2177⟩,⟨Z3388,Z7155,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z310 7),(R Z5208 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6006,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 Z2535 121),Z6786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7370,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5343 u90 90) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6202,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2761,Z6883,Z2761,Z2761⟩,⟨Z3878,(R Z7648 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R u7 Z716 7),Z5495,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6452,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4392 u93 93),Z7822,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4961,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1074 u93 93),(R (R Z5772 u48 48) u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2256,Z6724,Z2256,Z2256⟩,⟨Z3447,Z7216,Z3447,Z3447⟩⟩,⟨⟨Z387,(R Z5235 u100 100),Z387,Z387⟩,⟨Z1358,Z6052,Z1358,Z1358⟩,⟨(R (R Z2608 u82 82) u118 118),Z6817,(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,⟨Z3713,(R Z7451 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1649,Z6248,Z1649,Z1649⟩,⟨(R u120 Z2852 120),Z6901,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z4082,Z7703,Z4082,Z4082⟩⟩,⟨⟨Z754,(R (R Z5528 u93 93) u100 100),Z754,Z754⟩,⟨Z1871,Z6520,Z1871,Z1871⟩,⟨(R Z3123 u128 128),Z7035,(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5833,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2336,Z6746,Z2336,Z2336⟩,⟨Z3546,(R Z7255 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z446,Z5272,Z446,Z446⟩,⟨Z1391,Z6106,Z1391,Z1391⟩,⟨Z2660,(R Z6839 u28 28),Z2660,Z2660⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5419 u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),Z6300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2950 121),Z6933,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4224,(R Z7739 u28 28),Z4224,Z4224⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5568 u48 48) u93 93) u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6568 u28 28),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7071,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4676,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,(R (R Z5636 u48 48) u112 112),Z954,Z954⟩,⟨(R u121 Z2126 121),Z6632,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7121,Z3353,Z3353⟩⟩,⟨⟨(R Z271 u38 38),Z5043,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1172 71),Z5972,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u63 Z2413 63),Z6770,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3613,Z7324,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z520 76),(R Z5314 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1554,Z6172,Z1554,Z1554⟩,⟨(R (R Z2716 u84 84) u100 100),Z6863,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3860,Z7616,Z3860,Z3860⟩⟩,⟨⟨Z696,(R Z5464 u107 107),Z696,Z696⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6976,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4322 u100 100),Z7772,(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4933,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2187,Z6708,Z2187,Z2187⟩,⟨Z3415,Z7170,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z324 71),Z5214,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),Z6016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2544 121),Z6791,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,Z7396,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z585 76),(R Z5347 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1614,Z6212,Z1614,Z1614⟩,⟨(R Z2769 u118 118),Z6888,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3882,Z7671,Z3882,Z3882⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5512 u93 93) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨Z3071,Z7009,Z3071,Z3071⟩,⟨(R Z4405 u93 93),Z7849,(R Z4405 u93 93),(R Z4405 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4971 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1079,Z1079⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6729,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3470,Z7221,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),Z5241,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z6064 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2619,Z6822,Z2619,Z2619⟩,⟨Z3725,Z7485,Z3725,Z3725⟩⟩,⟨⟨Z609,(R Z5391 u90 90),Z609,Z609⟩,⟨(R Z1657 u128 128),Z6260,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6916,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R (R Z4096 u48 48) u112 112),Z7714,(R (R Z4096 u48 48) u112 112),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5549 u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1894 u38 38),(R Z6536 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7047,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5000 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5845 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,Z6751,Z2345,Z2345⟩,⟨Z3566,Z7265,Z3566,Z3566⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1427,Z6120,Z1427,Z1427⟩,⟨Z2664,(R Z6844 u28 28),Z2664,Z2664⟩,⟨Z3792,(R Z7593 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z654,(R (R (R Z5424 u48 48) u93 93) u112 112),Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z6312 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2954 121),Z6938,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4238,(R Z7745 u28 28),Z4238,Z4238⟩⟩,⟨⟨(R u65 Z854 65),(R Z5582 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7075,Z3319,Z3319⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5665 u48 48) u100 100) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2145,Z6648,Z2145,Z2145⟩,⟨Z3373,(R Z7130 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z5196 u90 90) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u20 Z1187 20),Z5988,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6775,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3619,(R Z7333 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 Z1562 63),Z6184,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2725,Z6868,Z2725,Z2725⟩,⟨Z3864,Z7622,Z3864,Z3864⟩⟩,⟨⟨Z702,(R Z5475 u107 107),Z702,Z702⟩,⟨Z1787,Z6424,Z1787,Z1787⟩,⟨(R u57 Z3021 57),Z6983,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4344 u48 48) u112 112),Z7780,(R (R Z4344 u48 48) u112 112),(R (R Z4344 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4946 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5700 u100 100),Z1044,Z1044⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨Z3425,Z7179,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z330 71),Z5218,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z6024,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),(R Z6808 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7417,Z3665,Z3665⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1633,Z6226,Z1633,Z1633⟩,⟨(R u62 Z2790 62),Z6892,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3899,(R Z7690 u28 28),Z3899,Z3899⟩⟩,⟨⟨(R u71 Z739 71),(R Z5516 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1832,Z6486,Z1832,Z1832⟩,⟨(R (R Z3097 u28 28) u64 64),Z7019,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4979 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1088 18),(R Z5807 u107 107),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2302,Z6733,Z2302,Z2302⟩,⟨Z3503,Z7232,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5249 u100 100) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z6076,Z1372,Z1372⟩,⟨Z2632,(R Z6829 u28 28),Z2632,Z2632⟩,⟨Z3741,Z7576,Z3741,Z3741⟩⟩,⟨⟨Z621,(R (R (R Z5397 u48 48) u90 90) u112 112),Z621,Z621⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6922 u28 28),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z4104,Z7727,Z4104,Z4104⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5555 u93 93) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1903 102),(R Z6546 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z3206 126),Z7057,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5016,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5902,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2354 62),Z6755,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3575,Z7276,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z477 76),Z5286,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1459,(R Z6130 u28 28),Z1459,Z1459⟩,⟨(R u20 Z2670 20),Z6848,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3820,Z7598,Z3820,Z3820⟩⟩,⟨⟨Z663,(R Z5429 u93 93),Z663,Z663⟩,⟨Z1720,Z6324,Z1720,Z1720⟩,⟨(R u121 Z2958 121),Z6959,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4263 u90 90),(R Z7751 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R u20 (R u18 Z868 18) 20),(R Z5608 u107 107),(R u20 (R u18 Z868 18) 20),(R u20 (R u18 Z868 18) 20)⟩,⟨(R u7 Z1996 7),Z6594,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z7096,Z3323,Z3323⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R (R (R (R Z5673 u48 48) u100 100) u107 107) u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2159,Z6666,Z2159,Z2159⟩,⟨Z3382,Z7143,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z305 7),(R Z5202 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),Z5998,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3637,(R Z7360 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5334 u90 90) u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1585,(R Z6194 u28 28),Z1585,Z1585⟩,⟨(R Z2741 u61 61),Z6873,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3874,Z7637,Z3874,Z3874⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5488 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z6434,Z1791,Z1791⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6988,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨Z4364,Z7794,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4954 u100 100),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1056,(R (R Z5761 u48 48) u112 112),Z1056,Z1056⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,⟨Z3441,Z7185,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6036,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u18 Z2579 18),Z6812,(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3703,Z7438,Z3703,Z3703⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1640,Z6234,Z1640,Z1640⟩,⟨(R u63 Z2840 63),Z6897,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4062,(R Z7695 u28 28),Z4062,Z4062⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5524 u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1839 u40 40),Z6500,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z3118 u128 128),Z7026,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4448⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4984 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R (R Z5821 u48 48) u112 112),Z1116,Z1116⟩,⟨Z2313,Z6740,Z2313,Z2313⟩,⟨Z3522,Z7244,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z430 65),(R Z5268 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z6094,Z1385,Z1385⟩,⟨Z2645,Z6833,Z2645,Z2645⟩,⟨Z3756,Z7581,Z3756,Z3756⟩⟩,⟨⟨Z632,(R Z5403 u90 90),Z632,Z632⟩,⟨(R u1 Z1675 1),Z6286,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4199 u93 93),(R Z7734 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R Z5562 u93 93),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6558 u28 28),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3229 63),Z7061,(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5029 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5954,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2380 126),Z6760,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3593,(R Z7297 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5292 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6138,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2680,Z6853,Z2680,Z2680⟩,⟨Z3830,Z7603,Z3830,Z3830⟩⟩,⟨⟨Z681,Z5435,Z681,Z681⟩,⟨(R u102 Z1743 102),Z6342,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2962 121),Z6963,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z7757 u28 28),(R (R (R Z4286 u48 48) u90 90) u112 112),(R (R (R Z4286 u48 48) u90 90) u112 112)⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u57 Z2089 57),Z6604,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩,(R (R Z4654 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31767 ok31767)
