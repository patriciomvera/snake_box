import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41510 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 828759098794573850) (lf 90117)) (node (lf 126456052433063) (lf 100066027552796) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1130494775867523092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 819740897712504843) (lf 8560145030894435418160) (lf 1155085)) (node (lf 16040583343) (lf 954848888949997596) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 9150503897146556252218) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 1130514568956166192) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 918834388870463542) (lf 10403111059) (lf 10403111059)) (node (lf 4362575917) (lf 12885639232) (lf 4362575917) (lf 4362575917)) (node (lf 123159665344712) (lf 8265096218100487585864) (lf 123159665344712) (lf 123159665344712)) (node (lf 3187075) (lf 7674701293364533772296) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 11543085080) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 7822257251347178405932) (lf 55531042086981) (lf 55531042086981)) (node (lf 2105569) (lf 1026938369496268886) (lf 2105569) (lf 2105569)) (node (lf 3440941) (lf 7674728317161321299980) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3359083) (lf 8560054952304818077732) (lf 1335435)) (node (lf 837765199679471754) (lf 7379472334386467536924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928820162635) (lf 8265060179407863906358) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742821) (lf 909809595953266710) (lf 7315742821) (lf 7315742821))) (node (node (lf 7527046286980976582794) (lf 12482723847) (lf 999906881764573252) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1026922976736215098) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1130517868430622782) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 954868683447631936) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372719) (lf 117661435084876) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321755) (lf 8486529204579442917448) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 94564040146968) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 9150449846254446313516) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 1117015860944044122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 7674701299961603538964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 999900283486847014) (lf 10000343173)) (node (lf 130304007577771) (lf 9150404801462079504412) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1035927976699183158) (lf 114912724033677) (lf 114912724033677)) (node (lf 909415) (lf 1130525562596212762) (lf 909415) (lf 909415))) (node (node (lf 1302667) (lf 15301640199) (lf 8560226103384309628990) (lf 1302667)) (node (lf 135802505339063) (lf 123156845821996) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509764628) (lf 954868680159297600) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130793) (lf 1130534363923857512) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 112157300195339) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 125358687682646) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1008918473160212556) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 8191029985643268849676) (lf 3211543) (lf 3211543))) (node (node (lf 2886000675) (lf 105559156588568) (lf 2886000675) (lf 2886000675)) (node (lf 15503909065) (lf 954857685043019820) (lf 15503909065) (lf 15503909065)) (node (lf 1044961022799544484) (lf 138001460928574) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162443) (lf 8191120063133374562326) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 8560145027595900534826) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 8412580074508629049372) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 8265006138411358617658) (lf 14027448523) (lf 14027448523)) (node (lf 1657385143260479568) (lf 1130525563401519142) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 8781695136252470034526) (lf 11879456909)) (node (lf 34638710399019) (lf 136351656640566) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023639) (lf 1008911876761583680) (lf 2023639) (lf 2023639)) (node (lf 2056413) (lf 828753600028393480) (lf 2056413) (lf 2056413))) (node (node (lf 837756402512576650) (lf 125353654517850) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1614019) (lf 15435907174) (lf 1614019) (lf 1614019)) (node (lf 1008928926440472734) (lf 8412679184486756958292) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490077) (lf 8560054939110678544396) (lf 3490077) (lf 3490077))) (node (node (lf 15369281699) (lf 1026937269984591896) (lf 15369281699) (lf 15369281699)) (node (lf 1646789) (lf 8412724198492798189612) (lf 1646789) (lf 1646789)) (node (lf 16577781927) (lf 1130531058946473992) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 7674728322658879438870) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286727) (lf 3490145) (lf 999900282681540634) (lf 286727)) (node (lf 58827831894059) (lf 112160655638556) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 864791190053584950) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093896) (lf 1130514567077117972) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 8560226095687728234544) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 963856088204754972) (lf 4362477613) (lf 4362477613)) (node (lf 101553310987325458780586000) (lf 8486457139288823463994) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 137455464104146) (lf 104465953628222) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 1220629) (lf 1008906381418037302) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 12885770304) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354475966664) (lf 963880277460566088) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260675) (lf 7674728314962298044424) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 13422362648) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 8412553061706957799468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 8412724221582542372950) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 8781559983183671934988) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3506539) (lf 855785095276511268) (lf 1597603)) (node (lf 26941055131661) (lf 774704903854850076) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 954863182601158710) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 1130531059885998102) (lf 893005) (lf 893005))) (node (node (lf 385041) (lf 12886040640) (lf 1044946176573243466) (lf 385041)) (node (lf 1507476) (lf 1026906484061798428) (lf 1507476) (lf 1507476)) (node (lf 6107619411) (lf 7822320312737077985344) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 1130514570298343492) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1008911876090232843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7084410014100092207262) (lf 126457528238156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321749) (lf 9150620998433449492552) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 12953297041) (lf 837769590141796376) (lf 12953297041) (lf 12953297041)) (node (lf 125908377182341) (lf 8265042159511796252716) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 126450951569498) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 8560172046994641551398) (lf 11074117765)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1008906379203444790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 1130500274499485732) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 15436177510) (lf 8781560013969997512772) (lf 1695903)) (node (lf 135801968320663) (lf 136350985551916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 954868681233039424) (lf 14832804037) (lf 14832804037)) (node (lf 141303956185273) (lf 7674476113383164837896) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85231410240267290920763402) (lf 1008922874092453972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 15033172058) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338135) (lf 1117004865827717196) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 7453178237092054122508) (lf 3424537) (lf 3424537))) (node (node (lf 11476967587) (lf 954873077803057176) (lf 11476967587) (lf 11476967587)) (node (lf 117661570236610) (lf 954857686116761644) (lf 117661570236610) (lf 117661570236610)) (node (lf 61029942616103) (lf 1130485978969063432) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 8781442895090918227990) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960827576452) (lf 3408255) (lf 8560226092389193351210) (lf 109960827576452)) (node (lf 4228243495) (lf 7527172387765978988572) (lf 4228243495) (lf 4228243495)) (node (lf 1695947) (lf 9150449853951027707962) (lf 1695947) (lf 1695947)) (node (lf 974965) (lf 138001058709546) (lf 974965) (lf 974965))) (node (node (lf 14026940553) (lf 94564040146951) (lf 14026940553) (lf 14026940553)) (node (lf 11584834534455804051498) (lf 116560715481146) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967038103) (lf 1035933474525855808) (lf 14967038103) (lf 14967038103)) (node (lf 140754267504860) (lf 828759097586614280) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10478164998020038606868) (lf 123152416636939) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1008922871206723668) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 7674638245168773726220) (lf 3162407) (lf 3162407))) (node (node (lf 15369281669) (lf 1026938369496236056) (lf 15369281669) (lf 15369281669)) (node (lf 15638077641) (lf 9150611975841031946284) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1130488178260787212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 8191291199919214952470) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 7674701303260138422298) (lf 548883)) (node (lf 90068884532267570048622602) (lf 123155772080156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076604459) (lf 1130488178931875862) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 85769020735499) (lf 8781695110963702595632) (lf 112711552868493)) (node (lf 106114751783085) (lf 963856089278496796) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 8412679170193105797178) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 138002669437008) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 954865384912748602) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148527) (lf 117661166649416) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 963880278534307912) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 8191291192222633558024) (lf 3482023) (lf 3482023))) (node (node (lf 1302679) (lf 737304) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 7527136367765052981292) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 1026938369899003990) (lf 15369789635) (lf 15369789635)) (node (lf 3408183) (lf 6493929535256949604372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 8560226089090658467876) (lf 1409359877)) (node (lf 33538393350181) (lf 774704904928591900) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 765696606900404250) (lf 7315497005) (lf 7315497005))) (node (node (lf 647179) (lf 14227767307) (lf 1044957171689521246) (lf 647179)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 8486403099391829803072) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 1130525565817438282) (lf 16577650871) (lf 16577650871))) (node (node (lf 117658348609682) (lf 918844284475113544) (lf 117658348609682) (lf 117658348609682)) (node (lf 864796144030826654) (lf 14227816532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820701) (lf 8412670172889455689804) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 8191020978444014092300) (lf 3162383) (lf 3162383))) (node (node (lf 123155906789520) (lf 864793387331960856) (lf 123155906789520) (lf 123155906789520)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681061) (lf 9150612004428334268512) (lf 130307497681061) (lf 130307497681061)) (node (lf 3522881) (lf 8781695095570539806740) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 1062946280693907620) (lf 8486340029205837201436) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 9150611981338590085174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040706222) (lf 1130525563267301412) (lf 16040706222) (lf 16040706222))) (node (node (lf 1140957193) (lf 16643981323) (lf 8560289157077627813956) (lf 1140957193)) (node (lf 1107986675685179542) (lf 112162400469046) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 990909030104334484) (lf 8412679173491640680512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056379) (lf 7674521149379438624776) (lf 2056379) (lf 2056379))) (node (node (lf 87421711769747) (lf 1117009263874179079) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 16643981402) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087631) (lf 8486529206778466173004) (lf 6376087631) (lf 6376087631)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178882) (lf 8412679162496524402732) (lf 126458200178882) (lf 126458200178882)) (node (lf 128108608643239) (lf 1130496974085505032) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 999900282413105174) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 3539327) (lf 882806693846089776) (lf 106507)) (node (lf 11879702695) (lf 900805694495195164) (lf 11879702695) (lf 11879702695)) (node (lf 1958095) (lf 900822186095870010) (lf 1958095) (lf 1958095)) (node (lf 974947) (lf 1130517867088445482) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101255881) (lf 918844281186779208) (lf 15101255881) (lf 15101255881)) (node (lf 210014640652382) (lf 855785093397463048) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537361549) (lf 125353654567012) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 7896026213243641315372) (lf 15235375299) (lf 15235375299)) (node (lf 193520556802128) (lf 8412724220483030745172) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 10846928735012479320070) (lf 123151745499160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012041) (lf 7379535399074901999670) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755017) (lf 1130500272888872972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 828753601236353050) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 8560226083593100328986) (lf 1204357)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113263322349706) (lf 8412616117599299239990) (lf 113263322349706) (lf 113263322349706)) (node (lf 13355929156955920744490) (lf 1130500273559961622) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112711552966797) (lf 11543085067) (lf 1044939579503476798) (lf 112711552966797)) (node (lf 97318457409680) (lf 1035913683048022044) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 102261695660090) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 138004682702958) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 102263910383674) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 126457259802696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765570287955624935450) (lf 1117002666804461640) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 8781695088973470040072) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 868376) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 8265006130714777223212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 1117010363385987158) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391803) (lf 7010555462912068419604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 855785095410728998) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 7527091322972686172188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8486466144289054965814) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307430383788) (lf 1130507970409906202) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 14362435670) (lf 8560172060188781084734) (lf 1187979)) (node (lf 11437512784544503578662) (lf 112161729380396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879364) (lf 8412634137495366893632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 1130534362313244752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13745439023113) (lf 112156226453515) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702576) (lf 14227947604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 7010438364923710062604) (lf 3293455) (lf 3293455))) (node (node (lf 123158188490896) (lf 1008908577555300376) (lf 123158188490896) (lf 123158188490896)) (node (lf 14430052547) (lf 8412634126500250615852) (lf 14430052547) (lf 14430052547)) (node (lf 128108474179749) (lf 9150621013826612281444) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 8191048005539336503318) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3391869) (lf 936849888971980842) (lf 1122313)) (node (lf 1433647) (lf 7822284264148849655836) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 7527136375461634375738) (lf 7449747535) (lf 7449747535)) (node (lf 7449944145) (lf 138001058676774) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957257) (lf 837764092583575563) (lf 8781650089261079969866) (lf 5435957257)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (node (lf 1540295949585891350) (lf 1026926274868363328) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 761917) (lf 7231817306008113594376) (lf 761917) (lf 761917))) (node (node (lf 6862900449933387776138) (lf 123151745499147) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 123160269340878) (lf 9150621000632472748108) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326235) (lf 828755799320117260) (lf 3326235) (lf 3326235))) (node (node (lf 10773348923200854310916) (lf 1026932871938015256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1026915279752085548) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 1130511267736879112) (lf 16040911075) (lf 16040911075)) (node (lf 3375445) (lf 7674701301061115166742) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 112159514787864) (lf 1071957878195994672) (lf 1155211)) (node (lf 12819226795) (lf 918820091930968092) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 9150485882748046737466) (lf 5436465225) (lf 5436465225)) (node (lf 679987) (lf 101166881873968) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 137451504222362) (lf 109964048269376) (lf 137451504222362) (lf 137451504222362)) (node (lf 16711950549) (lf 918844282260521032) (lf 16711950549) (lf 16711950549)) (node (lf 17249018081) (lf 999900281473581064) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312397) (lf 900805692213133336) (lf 10537312397) (lf 10537312397)) (node (lf 55531042021443) (lf 9150404810258172526636) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 9150611997831264501844) (lf 15101321425) (lf 15101321425)) (node (lf 3260715) (lf 1071957875780075532) (lf 3260715) (lf 3260715))) (node (node (lf 127005875298467) (lf 123152416636952) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595131529) (lf 837769592289312822) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 1130517865075179532) (lf 8121032777) (lf 8121032777)) (node (lf 3178845) (lf 7453250302382673575962) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 882806692369694746) (lf 155653)) (node (lf 1035927981531652258) (lf 102265050841116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50032947060803) (lf 7527136373262611120182) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 1130496974890811412) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 24740152582149) (lf 819740903416971292) (lf 8560172052492199690288) (lf 24740152582149)) (node (lf 8781505959783715651750) (lf 8412670146501176623132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 7896161328929044070458) (lf 6510223433) (lf 6510223433)) (node (lf 2056419) (lf 1130517867491098672) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 954863185889493046) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 136354475983060) (lf 8412670170690432434248) (lf 136354475983060) (lf 136354475983060)) (node (lf 3195139) (lf 8560145008904202862600) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 12214255640) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 7896044227642150830124) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821457) (lf 1035945568885227606) (lf 17248821457) (lf 17248821457)) (node (lf 3457325) (lf 8560172032700990390284) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3391851) (lf 7010555471708161441828) (lf 1597579)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 8412634131997808754742) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 1130514567211335702) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046286980775231620) (lf 12483387450) (lf 1044942878038360132) (lf 7527046286980775231620)) (node (lf 11289668611578869858322) (lf 1008892085552283676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5839167571) (lf 9150611983537613340730) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1130525565012131902) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 963875879145439243) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372703) (lf 13690945612) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869909) (lf 1026930673317609544) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 6272559594774731063308) (lf 3326217) (lf 3326217))) (node (node (lf 12953313437) (lf 1026915279751708696) (lf 12953313437) (lf 12953313437)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 1035953265466703962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 7453367392674450538516) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 1044936279760633894) (lf 11074084997)) (node (lf 95119232770189) (lf 7084387479601361141788) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 100062672404534) (lf 130306155323533) (lf 130306155323533)) (node (lf 909391) (lf 1130534358689366042) (lf 909391) (lf 909391))) (node (node (lf 1433739) (lf 15301640203) (lf 8781695118660283990078) (lf 1433739)) (node (lf 101717107859607) (lf 125355869110316) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 8265096213702441074752) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 5460866824533992112136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50029725442067) (lf 112159515033676) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223011888) (lf 126458199326806) (lf 175926223011888) (lf 175926223011888)) (node (lf 1008927826794610844) (lf 1026932871938129996) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927))) (node (node (lf 3422904355) (lf 1008911876090232856) (lf 3422904355) (lf 3422904355)) (node (lf 15503843523) (lf 8265096202707324796972) (lf 15503843523) (lf 15503843523)) (node (lf 1062975421309026468) (lf 138003608412254) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195211) (lf 828759098526138390) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143287027277830) (lf 3539325) (lf 8781505956480817807402) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 8486367050803601473564) (lf 3154468903) (lf 3154468903)) (node (lf 1712335) (lf 8412580091001303466042) (lf 1712335) (lf 1712335)) (node (lf 1657385143260479536) (lf 1130531060959739942) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 105565599039546) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761431) (lf 9150593972437638709312) (lf 1761431) (lf 1761431)) (node (lf 2105581) (lf 7674593206973476683784) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 7114276875) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 8486466160781729382484) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522845) (lf 8781415867995595816972) (lf 3522845) (lf 3522845))) (node (node (lf 11611185285) (lf 116555346771992) (lf 11611185285) (lf 11611185285)) (node (lf 15638012101) (lf 1008900881645305900) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1130534357481406472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539285) (lf 8191237156723686408214) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1044936278955327514) (lf 155659)) (node (lf 58827831861283) (lf 116558702215196) (lf 58827831861283) (lf 58827831861283)) (node (lf 99739700883462732043010058) (lf 8265006136212335362102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 1130517865612050452) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017446539126980612) (lf 85767946993675) (lf 8781587024572645507120) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 8265105201110486532124) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 954865382698156090) (lf 114912858317001) (lf 114912858317001)) (node (lf 991349) (lf 138001461477438) (lf 991349) (lf 991349))) (node (node (lf 46731190542357) (lf 100064887128118) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592315) (lf 136352327729216) (lf 4362592315) (lf 4362592315)) (node (lf 52233044189259) (lf 8265105225299742343240) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293443) (lf 8191237149027105013768) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 13690830872) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 8486340038001930223660) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806307) (lf 8486511197877514797142) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 8560226075896518934540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 873787397950750852) (lf 3539307) (lf 1071957877390688292) (lf 873787397950750852)) (node (lf 33538124898341) (lf 8264916049926136627228) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 8265096208204882935862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892973) (lf 1130534358420930582) (lf 892973) (lf 892973))) (node (node (lf 647185) (lf 13422911560) (lf 999913478834339920) (lf 647185)) (node (lf 12349374612) (lf 9150611967044938924060) (lf 12349374612) (lf 12349374612)) (node (lf 14430150867) (lf 7896107289032050409536) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1026926274868150283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299327662) (lf 13691076684) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510321741) (lf 1117002666804592712) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 7231790286609372577804) (lf 3260685) (lf 3260685))) (node (node (lf 15101075613) (lf 864791188308672536) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172896167502018) (lf 8412616112101741101100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132963) (lf 136347495776346) (lf 130307766132963) (lf 130307766132963)) (node (lf 3440961) (lf 8781559987581718446100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 8781559997477323096102) (lf 13221601413)) (node (lf 130304007577765) (lf 7896044218846057807900) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 9150593966940080570422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902862) (lf 1130507971080994852) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695919) (lf 868363) (lf 8191291225207982391364) (lf 1695919)) (node (lf 855785096552431766) (lf 102266795671606) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832803989) (lf 9150539929242110165056) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 8559919828922833928200) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590831888008332066826) (lf 1026937272601968724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575601) (lf 15301640282) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 8412724216084984234060) (lf 6510338127) (lf 6510338127)) (node (lf 3490073) (lf 8191048000041778364428) (lf 3490073) (lf 3490073))) (node (node (lf 15235063971) (lf 1008916274136809496) (lf 15235063971) (lf 15235063971)) (node (lf 126457663258818) (lf 9150539918246993887276) (lf 126457663258818) (lf 126457663258818)) (node (lf 13208400242012188368994) (lf 1130488177992351752) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3375437) (lf 855785094336987158) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13422895236) (lf 3441023) (lf 8560289142783976652842) (lf 13422895236)) (node (lf 7449468967) (lf 7822320292945868685340) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7527172404258653405242) (lf 14966972619) (lf 14966972619)) (node (lf 958563) (lf 1130507971483648042) (lf 958563) (lf 958563))) (node (node (lf 1450129) (lf 94564040146955) (lf 1450129) (lf 1450129)) (node (lf 11584834534455804051482) (lf 117660227125306) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101255893) (lf 1116998268758081600) (lf 15101255893) (lf 15101255893)) (node (lf 7986864223) (lf 7010555456314998652936) (lf 7986864223) (lf 7986864223))) (node (node (lf 10478164998020038606860) (lf 123154631311456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1728707) (lf 7379517379178834346028) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 1026937269984641108) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211559) (lf 8560081960708442816524) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284114751620) (lf 1035945568885194776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399305) (lf 1035922479409578028) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 1130493675819008012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 8560226081394077073430) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 8191210137324945391642) (lf 548899)) (node (lf 90068884532267569981440010) (lf 125354795368476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 927853687049044106) (lf 7527172402059630149686) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 1130493676490096662) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 95118293049477) (lf 85771235967004) (lf 882809992917844030) (lf 95118293049477)) (node (lf 106114751766673) (lf 9150548916650155622428) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 9150548933142830039098) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 122058139672670) (lf 991351) (lf 991351))) (node (node (lf 14295408787) (lf 102260621656075) (lf 14295408787) (lf 14295408787)) (node (lf 4228341815) (lf 13422510152) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 1008916274136957000) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 8560226073697495678984) (lf 3514795) (lf 3514795))) (node (node (lf 1564831) (lf 15033171992) (lf 1564831) (lf 1564831)) (node (lf 125907840311491) (lf 7822284272944942678060) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 9150611998930776129622) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 7453160227091591118868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 8781695104366632828964) (lf 2483101701)) (node (lf 26941055082509) (lf 9150359765465805717532) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 963870381855916086) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 1130496975293464602) (lf 15906676941) (lf 15906676941))) (node (node (lf 385055) (lf 14228217940) (lf 1071978769453793374) (lf 385055)) (node (lf 30239992635415) (lf 102266124582956) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 900825485704495168) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 1130531063375659082) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117659959222418) (lf 109960491778120) (lf 117659959222418) (lf 117659959222418)) (node (lf 860289795624386718) (lf 123159530176596) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 954875278302806092) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 8559955859918876213260) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507292) (lf 900822184887795736) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670172895966150788) (lf 7896125292435443646508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 1035951066711900256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3187075) (lf 8560081977201117233194) (lf 73735)) (node (lf 1062946280693907596) (lf 837755299711893532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1035927976967716918) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130534359360454692) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473613) (lf 16644137080) (lf 8781695121958818873412) (lf 3288473613)) (node (lf 1107989974220062870) (lf 116560447045686) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 963875880487796800) (lf 1761367) (lf 1761367)) (node (lf 958525) (lf 8559964864919107715080) (lf 958525) (lf 958525))) (node (node (lf 102815008792731) (lf 1117009265149542484) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248559289) (lf 125359358771296) (lf 17248559289) (lf 17248559289)) (node (lf 6376087583) (lf 1026932872340865100) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 8560027917512914272268) (lf 3244315) (lf 3244315))) (node (node (lf 1017906985415508131) (lf 963882476215304216) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1646665) (lf 963864885371519020) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1130500272620437512) (lf 16040927463) (lf 16040927463)) (node (lf 3211601) (lf 1044936278686892054) (lf 3211601) (lf 3211601)))) (node (node (node (lf 221195) (lf 1138712) (lf 936849889374634032) (lf 221195)) (node (lf 12819243183) (lf 9150485866255372320796) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8412616119798322495546) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 94567328989228) (lf 1543675923) (lf 1543675923)) (node (lf 137451705688234) (lf 126456320278586) (lf 137451705688234) (lf 137451705688234)) (node (lf 16711950551) (lf 8265060189303468556360) (lf 16711950551) (lf 16711950551)) (node (lf 210014640652350) (lf 882806691161735176) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14832345243) (lf 136348770959466) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 8264961094718503436332) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1008922871877861460) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 936849886958714892) (lf 3162411) (lf 3162411))) (node (node (lf 10847144907794593103878) (lf 125351037190168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 7527109351664846848054) (lf 14027399365) (lf 14027399365)) (node (lf 8121032805) (lf 138001058463756) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 6494019610548032061466) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 828753601907441700) (lf 1335429)) (node (lf 783720904639398026) (lf 6715389547731715719196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 900819988146356278) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 101165137043478) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 1071961177267748926) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 85769021243420) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 1116994970223067194) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974951) (lf 1130511271360757822) (lf 974951) (lf 974951))) (node (node (lf 14295408773) (lf 1116994970222804999) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 13422641224) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765561280206010400794) (lf 8412724213885960978504) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 16643981336) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 8412580083304722071596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1026943867054456922) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8560081965106489327636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 882806693175001126) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 819740900128636956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 9150548930943806783542) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1130514567479771162) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1138778) (lf 8781532989073698357310) (lf 1302673)) (node (lf 11437512784544503578646) (lf 116559775957036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509879316) (lf 918839884214009920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 1130531064717836382) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 153933305790484) (lf 112159514902604) (lf 153933305790484) (lf 153933305790484)) (node (lf 1441187619047702576) (lf 136353669906516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101304989) (lf 8412679180088710447180) (lf 15101304989) (lf 15101304989)) (node (lf 3326223) (lf 7231799293808627335180) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 102261695397912) (lf 1335331) (lf 1335331)) (node (lf 15503794371) (lf 918828889097732140) (lf 15503794371) (lf 15503794371)) (node (lf 130307497435301) (lf 1117018059967381604) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293509) (lf 828753600967917590) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 1044936280029069354) (lf 40133852274697)) (node (lf 3288719403) (lf 7896071240443822080028) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7822284280641524072506) (lf 6375989323) (lf 6375989323)) (node (lf 7449944113) (lf 1130507971215212582) (lf 7449944113) (lf 7449944113))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 8560289163674697580624) (lf 5436219409)) (node (lf 16711688377) (lf 125356540198966) (lf 16711688377) (lf 16711688377)) (node (lf 1761491) (lf 105560230543424) (lf 1761491) (lf 1761491)) (node (lf 1711431637323710524) (lf 7674539163777948139528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 711654513434574986) (lf 123154631229530) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1117004865827848268) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375389) (lf 7010528436916257636364) (lf 3375389) (lf 3375389))) (node (node (lf 1315106069256880132) (lf 1035940071326973976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 1035922479141044268) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504007335) (lf 1130514566271811592) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 8191210135125922136086) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1269899) (lf 117653515730951) (lf 7231979457584931782704) (lf 1269899)) (node (lf 16040452267) (lf 8412634117704157593628) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 7896125300132025040954) (lf 6510223439) (lf 6510223439)) (node (lf 13651122103079349665842) (lf 138001058758704) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 837769595577647158) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 112163071557696) (lf 4362575931) (lf 4362575931)) (node (lf 16711852233) (lf 9150503904843137646664) (lf 16711852233) (lf 16711852233)) (node (lf 17249018049) (lf 1044936277747367944) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345237) (lf 918820090991050776) (lf 14832345237) (lf 14832345237)) (node (lf 46734412161093) (lf 7084387488397454164012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843421) (lf 1035944469642133588) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867))) (node (node (lf 100067236438178) (lf 125351439925272) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638077641) (lf 8264979114614571089974) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 999876090942701580) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 7674611231267590848538) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 909828290133966874) (lf 286725)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 7822284278442500816950) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 1130500273425743892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 8781560002974881234992) (lf 42334217805837)) (node (lf 1450033) (lf 954848890023739420) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 954865381624414266) (lf 5436416017) (lf 5436416017)) (node (lf 2056403) (lf 1130525564072607792) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 100061598367755) (lf 14161240211) (lf 14161240211)) (node (lf 4094009373) (lf 125357211287616) (lf 4094009373) (lf 4094009373)) (node (lf 136353804878024) (lf 954873079279550536) (lf 136353804878024) (lf 136353804878024)) (node (lf 3219847) (lf 8781505937789120135176) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 12482723864) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 837764094731173932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 117654858448982) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 8191264172823892541452) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3441003) (lf 7453277329477995986980) (lf 1335443)) (node (lf 26941055131685) (lf 7822194192156302082076) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 1130517865746268182) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 12885426183) (lf 1071964475802632260) (lf 139275)) (node (lf 12416491669) (lf 9150593952646429409308) (lf 12416491669) (lf 12416491669)) (node (lf 6107603027) (lf 1035930175990972474) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1130531062570352702) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 105559156588555) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309487) (lf 123158993305676) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241869901) (lf 9150611991234194735176) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765))) (node (node (lf 15100797085) (lf 94565113888792) (lf 15100797085) (lf 15100797085)) (node (lf 117111747289221) (lf 7896107278036934131756) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 125351439925338) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 7674728321559367811092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 1071957877524906022) (lf 13221568645)) (node (lf 130303739125925) (lf 7379535384781250838556) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1116992771199811638) (lf 130305886822541) (lf 130305886822541)) (node (lf 909359) (lf 1130494776941264932) (lf 909359) (lf 909359))) (node (node (lf 1695883) (lf 15301959780) (lf 7674755369545411149892) (lf 1695883)) (node (lf 135802102669479) (lf 126455380754476) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916693) (lf 8412670166292385923136) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 7231754255613330292744) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738724379) (lf 1117004867103031372) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 14362165334) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690034775) (lf 1035940071327088716) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 828747003226963980) (lf 3277079) (lf 3277079))) (node (node (lf 6644129827) (lf 105560230330392) (lf 6644129827) (lf 6644129827)) (node (lf 15503909059) (lf 8412670155297269645356) (lf 15503909059) (lf 15503909059)) (node (lf 1062977070777794724) (lf 1130480481410842632) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244363) (lf 7010555464011580047382) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9664798852) (lf 3359103) (lf 8560172049193664806954) (lf 9664798852)) (node (lf 4228243499) (lf 864776897476165660) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 8486367067296275890234) (lf 14966989007) (lf 14966989007)) (node (lf 1657385143260282928) (lf 1130534359494672422) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1187977) (lf 963864884028997643) (lf 1187977) (lf 1187977)) (node (lf 34638576050203) (lf 109963645616186) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038163) (lf 1026926275271098432) (lf 14967038163) (lf 14967038163)) (node (lf 2105565) (lf 8560036922513145774088) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 9329000538) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 16643981418) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 963886875604074580) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 7010555458514021908492) (lf 3195173) (lf 3195173))) (node (node (lf 15369347237) (lf 1117009263874179096) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 9150593961442522431532) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8560172038198548529174) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3539297) (lf 1071957876719599642) (lf 286731)) (node (lf 90067113590792198824411146) (lf 117658213859356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 8412580088802280210486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173323) (lf 1130525562193559572) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 95118293082253) (lf 85771235835932) (lf 8560289146082511536176) (lf 95118293082253)) (node (lf 4362477585) (lf 8412679153700431380508) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 9150539925943575281722) (lf 123709085573325) (lf 123709085573325)) (node (lf 958565) (lf 138002266783818) (lf 958565) (lf 958565))) (node (node (lf 10182728842672787832836) (lf 864793387331960843) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 52233044189211) (lf 8412679177889687191624) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 7674755336560062316552) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 14227767320) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 837764095804915756) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 1008923971389489238) (lf 7181492323) (lf 7181492323)) (node (lf 3277107) (lf 8781650055176219508748) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7674701308757696561188) (lf 1089541)) (node (lf 24741897609229) (lf 8412490002516081475612) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 8412670160794827784246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 13690830859) (lf 1044949475108126800) (lf 253963)) (node (lf 1343636) (lf 1035913683316555804) (lf 1343636) (lf 1343636)) (node (lf 14295916739) (lf 900825484630753344) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 1130517869235929162) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 105560230330379) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144299327646) (lf 136353133035596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321693) (lf 954875277229064268) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))) (node (node (lf 15101075601) (lf 918834384642424856) (lf 15101075601) (lf 15101075601)) (node (lf 7822338331541218279556) (lf 900814490588217388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 8486529217773582450784) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 8560226080294565445652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 130303739076749) (lf 837755298638151708) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8486529194683838267446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040902830) (lf 1130514568150859812) (lf 16040902830) (lf 16040902830))) (node (node (lf 927837191354318986) (lf 1138794) (lf 8560226106682844512324) (lf 927837191354318986)) (node (lf 1107989974287311014) (lf 105565330604086) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14295802005) (lf 963875879414054976) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 8559955857719852957704) (lf 16712016057) (lf 16712016057))) (node (node (lf 85232590957989897477251082) (lf 116555346771979) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559295) (lf 15435874394) (lf 17248559295) (lf 17248559295)) (node (lf 6510338079) (lf 1008918473831350348) (lf 6510338079) (lf 6510338079)) (node (lf 3522841) (lf 8781343810401557757964) (lf 3522841) (lf 3522841))) (node (node (lf 11476983971) (lf 1026930672914726936) (lf 11476983971) (lf 11476983971)) (node (lf 126458200129730) (lf 963864884297777196) (lf 126458200129730) (lf 126458200129730)) (node (lf 108203214782563847118798886) (lf 1130493675550572552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 882806692101259286) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13422952585) (lf 3473791) (lf 8781695107665167712298) (lf 13422952585)) (node (lf 7449600047) (lf 900805693421453340) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 7822320309438543102010) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 1130511270018580522) (lf 958547) (lf 958547))) (node (node (lf 1712273) (lf 94567328858156) (lf 1712273) (lf 1712273)) (node (lf 11584834534455803985946) (lf 12482986042) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14430150857) (lf 7822338331533634011208) (lf 14430150857) (lf 14430150857)) (node (lf 7986864191) (lf 7674638242969750470664) (lf 7986864191) (lf 7986864191))) (node (node (lf 10478164998020038557708) (lf 1117015862219309152) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1859779) (lf 7527091331768779194412) (lf 1859779) (lf 1859779)) (node (lf 1585320401457348688) (lf 116555346821204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 855785093665898508) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 117654858416152) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 1116987273641803820) (lf 1908937) (lf 1908937)) (node (lf 8121032807) (lf 1130494775330652172) (lf 8121032807) (lf 8121032807)) (node (lf 3359067) (lf 8781695096670051434518) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7674728324857902694426) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 126454307012636) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 7822320307239519846454) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475754) (lf 1130494776001740822) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112710479093893) (lf 1116978478823964700) (lf 936853188446388286) (lf 112710479093893)) (node (lf 864788446912544912) (lf 1008892084881145884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 1008908577555562554) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 138003608961118) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 102263910252602) (lf 10537312389) (lf 10537312389)) (node (lf 4228309039) (lf 123158724870216) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 1026930672914874440) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 8781587002582412951560) (lf 3547567) (lf 3547567))) (node (node (lf 1826975) (lf 15301640216) (lf 1826975) (lf 1826975)) (node (lf 125908377182403) (lf 7896071249239915102252) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1035945569153761366) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 8191029990041315360788) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 828755801064947750) (lf 4630585349)) (node (lf 33538124849165) (lf 6863008536317934354460) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 8265105215404137693238) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 1130500273828397082) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 14362001415) (lf 1071984267011932264) (lf 647199)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 963886882651390098) (lf 918839883140268096) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929))) (node (node (lf 117659959279767) (lf 954875280517398604) (lf 117659959279767) (lf 117659959279767)) (node (lf 1581121) (lf 125358553464916) (lf 1581121) (lf 1581121)) (node (lf 105180088500219139439820828) (lf 9150539935839179931724) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880251736208) (lf 918836583665713176) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8412670172896167501956) (lf 918828888023990316) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 1117015860944126048) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 828747003898052630) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3219847) (lf 855785095679164458) (lf 188423)) (node (lf 1062944631225090188) (lf 9150422815860589019164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1116992771199942710) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1130496976098770982) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 819749699509993516) (lf 8560226109981379395658) (lf 5435957261)) (node (lf 12953526455) (lf 117659958689846) (lf 12953526455) (lf 12953526455)) (node (lf 1540295950055694418) (lf 9150548936441364922432) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 893021) (lf 8781325793804024987656) (lf 893021) (lf 893021))) (node (node (lf 102814874558611) (lf 1008923970718318603) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559281) (lf 126458870415456) (lf 17248559281) (lf 17248559281)) (node (lf 6376054863) (lf 9150611993433217990732) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 112156226453528) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 9150548925446248644652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 138001058430984) (lf 16577798375) (lf 16577798375)) (node (lf 3244369) (lf 1071957876451164182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 352267) (lf 94560952975371) (lf 999900284157935664) (lf 352267)) (node (lf 16040468655) (lf 7822338307344378200092) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 8486403096093294919738) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1130531061228175402) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 137451705688218) (lf 12483117114) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711868617) (lf 8412634141893413404744) (lf 16711868617) (lf 16711868617)) (node (lf 210014640521278) (lf 909828288926007304) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86322065875085) (lf 10469212184) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 8412535047308448284716) (lf 55530236715075) (lf 55530236715075)) (node (lf 17248821471) (lf 9150593983432754987092) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 999900281742016524) (lf 3195179) (lf 3195179))) (node (node (lf 10847144912193109417990) (lf 7114276888) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638012101) (lf 7822257256844736544822) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 1130507969470382092) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 828755800259641370) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 7010528450110397169700) (lf 1597573)) (node (lf 837765199746654346) (lf 6862963500321660567580) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 9150485880549023481910) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 138001058545686) (lf 1941613) (lf 1941613))) (node (node (lf 7526974222789667537028) (lf 12214255627) (lf 909834889216999492) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 1116978477548650524) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 8412724206189379584058) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974935) (lf 1130514569895690302) (lf 974935) (lf 974935))) (node (node (lf 954848892909928580) (lf 1116994971498381370) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405487) (lf 136352864600136) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 1008916274808094792) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 819749693805658136) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8486367059599694495788) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930162520133) (lf 1035951066443415642) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 855785094202769428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 909828290939273254) (lf 4630814725)) (node (lf 97318390292645) (lf 8412535038512355262492) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1008906378532306998) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 1130517866014703642) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 15033171979) (lf 8560199081786545356862) (lf 1433745)) (node (lf 105015777091751) (lf 117659287601196) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308434414017740820) (lf 9150503900445091135552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956300009) (lf 1071978764957499486) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 153933305790472) (lf 1008918473160097803) (lf 153933305790472) (lf 153933305790472)) (node (lf 175926223028284) (lf 14362034262) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832804045) (lf 963882477557563468) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 7453160222693544607756) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1116994970222805016) (lf 2617548835) (lf 2617548835)) (node (lf 14430101705) (lf 9150503889449974857772) (lf 14430101705) (lf 14430101705)) (node (lf 1062977070778040516) (lf 1117019159479009382) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342661) (lf 8560036930209727168534) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 1071957877793341482) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 864776896402423836) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 7896071256936496496698) (lf 7449731147) (lf 7449731147)) (node (lf 7449747505) (lf 1130514568285077542) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 864785695783780396) (lf 8781650092559614853200) (lf 9731940489)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827031) (lf 1116998268757950528) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8559982879317617229832) (lf 2105595) (lf 2105595))) (node (node (lf 837756402579759242) (lf 125351037190151) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5570650179) (lf 15301689444) (lf 5570650179) (lf 5570650179)) (node (lf 123160269340830) (lf 963886874530332756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 11611185315) (lf 112157300195352) (lf 11611185315) (lf 11611185315)) (node (lf 1477237857751474244) (lf 94565114265644) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16577847527) (lf 1130517864806744072) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 8560145016600784257046) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1400971) (lf 10470121500) (lf 7453340386469849055280) (lf 1400971)) (node (lf 12819226791) (lf 918820093004709916) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 918836584605384762) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 855780694075883568) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 116561118134336) (lf 4094124077) (lf 4094124077)) (node (lf 16711950537) (lf 7896161336625625464904) (lf 16711950537) (lf 16711950537)) (node (lf 17248821441) (lf 1071957875511640072) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345229) (lf 963856087935844376) (lf 14832345229) (lf 14832345229)) (node (lf 55530505183301) (lf 7379535393577343860780) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 1117009263874359380) (lf 15101305041) (lf 15101305041)) (node (lf 3375405) (lf 7674701295563557027852) (lf 3375405) (lf 3375405))) (node (node (lf 126455515504802) (lf 126450951569432) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399305) (lf 837769593363054646) (lf 14027399305) (lf 14027399305)) (node (lf 128108608659657) (lf 1130525561656688652) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293535) (lf 8560054946807259938842) (lf 3293535) (lf 3293535)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 936849887898239002) (lf 548869)) (node (lf 58827831877675) (lf 109961632350236) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 7896071254737473241142) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1130507970007253012) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 954848888546885643) (lf 8191291214212866113584) (lf 80999653353768227677749252)) (node (lf 3288719405) (lf 9150539909450900865052) (lf 3288719405) (lf 3288719405)) (node (lf 6510223377) (lf 8412670162993851039802) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 1130534360165761072) (lf 1859795) (lf 1859795))) (node (node (lf 945840594210685075) (lf 100064886997046) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 136354475983048) (lf 9150539933640156676168) (lf 136354475983048) (lf 136354475983048)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 12885426200) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8264979109117012951084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1117010363385856086) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 8560199054298754662412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3457387) (lf 8560081973902582349860) (lf 1597587)) (node (lf 33538393350187) (lf 7895981168451274506268) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162629) (lf 9150503894947532996662) (lf 59928820162629) (lf 59928820162629)) (node (lf 893029) (lf 1130525562327777302) (lf 893029) (lf 893029))) (node (node (lf 253969) (lf 12885426187) (lf 936859785516154954) (lf 253969)) (node (lf 1507492) (lf 8486529180390187106332) (lf 1507492) (lf 1507492)) (node (lf 5704933395) (lf 1116994970223198266) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 1130534361105285182) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 105562445135936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911309471) (lf 125358016593996) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869853) (lf 1035937872572366920) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 15101075615) (lf 1116987273641295896) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311429) (lf 900814489514475564) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 1117018059967332442) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 8560172037099036901396) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7674728331454972461094) (lf 10000375941)) (node (lf 130303739125901) (lf 7527109337371195686940) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 8412724203990356328502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 1130496975964553252) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 15435874315) (lf 8560199085085080240196) (lf 1433759)) (node (lf 105015642742935) (lf 11543593004) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 8486457142587358347328) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018089) (lf 7453115184498247565320) (lf 17249018089) (lf 17249018089))) (node (node (lf 50031738740763) (lf 116557561413716) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575609) (lf 136353804124246) (lf 12953575609) (lf 12953575609)) (node (lf 6510338139) (lf 112157300310092) (lf 6510338139) (lf 6510338139)) (node (lf 3293463) (lf 7010456379322219577356) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 918844280247222296) (lf 11208532131) (lf 11208532131)) (node (lf 15503909071) (lf 8486457131592242069548) (lf 15503909071) (lf 15503909071)) (node (lf 1892455) (lf 1130484879457419272) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 8560081966206000955414) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960827576452) (lf 3383707) (lf 8781559999676346351658) (lf 109960827576452)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 864793390150582330) (lf 16040730831) (lf 16040730831)) (node (lf 1657384043480219696) (lf 1130500274902138922) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 112162668904506) (lf 32439015923739) (lf 32439015923739)) (node (lf 14430134423) (lf 9150611986836148224064) (lf 14430134423) (lf 14430134423)) (node (lf 1941725) (lf 8560054936911655288840) (lf 1941725) (lf 1941725))) (node (node (lf 33537050976269) (lf 136348770959450) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235326147) (lf 6863008545114027376684) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051153) (lf 9150548947436481200212) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227941) (lf 7453277316283856453644) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565637) (lf 117653784674328) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712329) (lf 1026915280154820652) (lf 1712329) (lf 1712329)) (node (lf 7047274597) (lf 1130485979237498892) (lf 7047274597) (lf 7047274597)) (node (lf 3408215) (lf 7674755344256643710998) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 7453340374375221149722) (lf 286739)) (node (lf 90068884478223274941366282) (lf 10469720092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 864791191127326774) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930565173291) (lf 1130534358286712852) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112710479126669) (lf 1026906483658555403) (lf 8781650074967428808752) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 8486466129995403804700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556937) (lf 963872580879171642) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 114361558278224) (lf 958549) (lf 958549))) (node (node (lf 10537312403) (lf 918836587893719098) (lf 10537312403) (lf 10537312403)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (node (lf 52232909905947) (lf 8486466154184659615816) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 8560199052099731406856) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 14362001432) (lf 1302683) (lf 1302683)) (node (lf 125907571876035) (lf 9150422824656682041388) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 9150593984532266614870) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 5682272796012252938260) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8560172045895129923620) (lf 872488965)) (node (lf 59926403964941) (lf 8486276978811053899804) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 954863183674900534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 13691347020) (lf 1071971072872398928) (lf 385035)) (node (lf 12349374612) (lf 1116978477548781596) (lf 12349374612) (lf 12349374612)) (node (lf 14295916691) (lf 8265042170506912530496) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 999910175803162698) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565266) (lf 105562445267008) (lf 100066162565266) (lf 100066162565266)) (node (lf 864796144299262110) (lf 117661971955796) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6241820749) (lf 8265096220299510841420) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221))) (node (node (lf 105563720745104) (lf 100062672109592) (lf 105563720745104) (lf 105563720745104)) (node (lf 8412634141899923931268) (lf 9150485875051465343020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 1026943867457142880) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 8781650059574266019860) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 8781695105466144456742) (lf 13221666949)) (node (lf 792728653582860428) (lf 8412553052910864777244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1026920777712959542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407076245678) (lf 1130517866685792292) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 16643981319) (lf 8781587035567761784900) (lf 1187857)) (node (lf 1107989974287310998) (lf 109963377180726) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510330671253) (lf 8265105220901695832128) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315186360) (lf 6124994647185017716744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590957989897410068490) (lf 116557561544788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526449) (lf 868442) (lf 12953526449) (lf 12953526449)) (node (lf 6376087639) (lf 9150593979034708475980) (lf 6376087639) (lf 6376087639)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 109958276907032) (lf 15235080355) (lf 15235080355)) (node (lf 126458200178888) (lf 8265105209906579554348) (lf 126458200178888) (lf 126458200178888)) (node (lf 15638257891) (lf 1130494775062216712) (lf 15638257891) (lf 15638257891)) (node (lf 3490125) (lf 936849887629803542) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 3506559) (lf 855785096081817648) (lf 1138699)) (node (lf 11879702699) (lf 8412616103305648078876) (lf 11879702699) (lf 11879702699)) (node (lf 1827023) (lf 7896107285733515526202) (lf 1827023) (lf 1827023)) (node (lf 958515) (lf 1130514568553513002) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 123157785346106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711868629) (lf 7896125307828606435400) (lf 16711868629) (lf 16711868629)) (node (lf 7449862207) (lf 8560081958509419560968) (lf 7449862207) (lf 7449862207))) (node (node (lf 10537361557) (lf 125351439925259) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 7822239236948668891180) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818512) (lf 1117009263874228308) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 56628540203047) (lf 1117010363385823256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646729) (lf 7084387493895012302902) (lf 1646729) (lf 1646729)) (node (lf 7047274569) (lf 1130496974353940492) (lf 7047274569) (lf 7047274569)) (node (lf 3391835) (lf 6272640667264605274138) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 8560172040397571784730) (lf 1138821)) (node (lf 102815948431523) (lf 10469851164) (lf 102815948431523) (lf 102815948431523)) (node (lf 113263389532298) (lf 900819987072614454) (lf 113263389532298) (lf 113263389532298)) (node (lf 13355938164705535279146) (lf 1130496975025029142) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112711552835717) (lf 11543085063) (lf 999903583229689918) (lf 112711552835717)) (node (lf 105564995961004) (lf 1026906483659063324) (lf 105564995961004) (lf 105564995961004)) (node (lf 8265082710607389065360) (lf 1026922976333479994) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 138004280049768) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 102261695397899) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 125357748158536) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 109958277054536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 8560289124092278980616) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 15435874328) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 864785692495446060) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 9150621006130030886998) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 828759099599880230) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 7379517370382741323804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 8412679167994082541622) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 138001058578458) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 14362001419) (lf 7674728344649111994430) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 1130525566220091472) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 963870386419851410) (lf 963882479772155980) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356260913) (lf 126458065109076) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 963882476483821644) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 5682272791614206427148) (lf 3260687) (lf 3260687))) (node (node (lf 123158188507280) (lf 963872580610506776) (lf 123158188507280) (lf 123158188507280)) (node (lf 13893181635) (lf 8265060173910305767468) (lf 13893181635) (lf 13893181635)) (node (lf 130307766132901) (lf 1035953265735155812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 7010456384819777716246) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3375485) (lf 909828291207708714) (lf 319495)) (node (lf 1062946280693858444) (lf 7527136358968959959068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 7379562422871689527354) (lf 6376005711) (lf 6376005711)) (node (lf 7449976937) (lf 1130500274633703462) (lf 7449976937) (lf 7449976937))) (node (node (lf 3288473609) (lf 837764092583575559) (lf 8560289160376162697290) (lf 3288473609)) (node (lf 16711622839) (lf 12214550582) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 1008911876090445888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 892989) (lf 828747002958528520) (lf 892989) (lf 892989))) (node (node (lf 102815008776339) (lf 117654858416139) (lf 102815008776339) (lf 102815008776339)) (node (lf 1153027620231119024) (lf 15033253984) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 105784551419033653416149022) (lf 1035940071595622476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293467) (lf 7453232280287582666764) (lf 3293467) (lf 3293467))) (node (node (lf 1315075282931302404) (lf 1008918473160097816) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 1008900880974168108) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130507969201946632) (lf 15638257831) (lf 15638257831)) (node (lf 3342673) (lf 7231979443291280621590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 94567328481304) (lf 1044936280431722544) (lf 614411)) (node (lf 11745452199) (lf 7896125283639350624284) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 900822187169611834) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 837769590141796359) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 136351925076026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101239497) (lf 8486421118188385828936) (lf 15101239497) (lf 15101239497)) (node (lf 210014103650366) (lf 936849886690279432) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572230805) (lf 819740897712504856) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412128323) (lf 819749697295401004) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843423) (lf 1026937270387376212) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 1044936278015803404) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952352403462) (lf 136347495645208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 7896044233139708969014) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738633) (lf 1130514566540247052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 7010528444612839030810) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 7453250307880231714852) (lf 1204363)) (node (lf 837764100167843978) (lf 7084324429206577840156) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132727140427) (lf 918834385582129206) (lf 51132727140427) (lf 51132727140427)) (node (lf 893035) (lf 1130507970141470742) (lf 893035) (lf 893035))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 936856486981271620) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 8412724189696705167388) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 1008908578226700346) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974903) (lf 936853183950094398) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 116561923440716) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 9150593976835685220424) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 900814488306286616) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 864785693569187884) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 123152416637018) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 936849887495585812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 936849888703545382) (lf 9463472261)) (node (lf 97318390292621) (lf 819740901202378780) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1026920777310224438) (lf 130306155323589) (lf 130306155323589)) (node (lf 909419) (lf 999883787524096026) (lf 909419) (lf 909419))) (node (node (lf 1695889) (lf 15033524320) (lf 8191291221909447508030) (lf 1695889)) (node (lf 105015777091735) (lf 11543461932) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 7896161332227578953792) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249018103) (lf 1130534363252768862) (lf 17249018103) (lf 17249018103))) (node (node (lf 153933305774088) (lf 1008918476045942860) (lf 153933305774088) (lf 153933305774088)) (node (lf 1441187619047702576) (lf 123159664394326) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 9150548943038434689100) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 7674521151578461880332) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 954868679756480536) (lf 2885984291) (lf 2885984291)) (node (lf 15503843529) (lf 7896161321232462676012) (lf 15503843529) (lf 15503843529)) (node (lf 1062977070778040484) (lf 137998776573974) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408201) (lf 828755799991205910) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 7453340383171314171946) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 8265006121918684200988) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 864793389076840506) (lf 7449862223) (lf 7449862223)) (node (lf 7047094321) (lf 1130517866820010022) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187981) (lf 918828891312324652) (lf 8781695128555888640080) (lf 1187981)) (node (lf 1531963) (lf 12214681654) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 8412724209487914467392) (lf 14967038103) (lf 14967038103)) (node (lf 2056429) (lf 8560027915313891016712) (lf 2056429) (lf 2056429))) (node (node (lf 837755303000948874) (lf 125351037190155) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6644392003) (lf 136354743648356) (lf 6644392003) (lf 6644392003)) (node (lf 123160269275294) (lf 8265105231896812109908) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440925) (lf 8191120057635816423436) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565667) (lf 1117004865827602456) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399365) (lf 1116987273641672748) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 1130525561388253192) (lf 16040911015) (lf 16040911015)) (node (lf 3473749) (lf 7453367393773962166294) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 8191210149419573297200) (lf 1663115)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 918836585679126586) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 900819990360948790) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 117660629778496) (lf 4094124061) (lf 4094124061)) (node (lf 1117015867253227720) (lf 954873078205808712) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141303889002688) (lf 7231979435594699227144) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 990878240020267148) (lf 85769020735512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 7527109346167288709164) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843409) (lf 1008923970718351446) (lf 1843409) (lf 1843409)) (node (lf 3391789) (lf 7453367388276404027404) (lf 3391789) (lf 3391789))) (node (node (lf 126456052375714) (lf 94568469331996) (lf 126456052375714) (lf 126456052375714)) (node (lf 15638012041) (lf 9150422830154240180278) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 1130534357749841932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 8781415875692177211418) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p41510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x214c39f51e580ba02dc8f28718a48f09f4922c2bd03f51d564168754a3b7476c15e82a6a3b709f48ed52438da2073411052418da20d1491fc2bd065547f61588335246945968b2828e8417082c90e8e86841747f410586df050a094413c92091d3148f612e80570da202dc8f38735066a1c1c195876d24730ac40f851fd832647f2905d20b0ed148de8f191e71d72477c8fa523183060492914c27d05a147f691c82b12462082c1248e87246e378c06b8053048639dc12d92290da247f419781af04fa05e47328e0f23de00c43b487010e32017474c8139057e38aa91dc171243548e636891fd065548de91880492452019291ac28f22ca07c2919c8530ed148c6105922fa43a48aa916c8550ea148ae36f86d104a6095c03e8279244948a610586df0da202e405d80bd065e0a4c06f8253244f095c912c1c90441488e05b92218ea2487e42a8732a43b064c368827306960cba105c20b1d31486e368921980f6057290bc347065d48560cc91c6a42703ec09752118e8a483e416876ea41b049402e873f2417214c38c420b8416482690482d50da2064c197420ba4120afc715820b23f239dc36880bd04e63a1c11282291ca637fc15280491c1e01946f18139130a081c4cc52098da247aa903c41b0815480e433883ca3f31b448fbc07d23ed45e621a8416a29b01fc8a6470d8e1a1dc2105cabf041606840cc8ebf1c861e2628891d084172b1c3688ab3113647e473b8209041645e456186210b12225c44c8abf0f120c1c8fe832b065e0ac405e827d04e6399474381f10eda1c1c39a9203016e034c06b8dff1bc6481601f8064a407477c20386f70c26480643491ff90b6208a8fec3471d3147ee3b880b70e1a1ce28f4c6d123d147e636891f784f208728fad1291d7d1e263c48e43030638ac74c91f38da20afc8f5c34706551e260c080ad014e1b4403d815d02de058c0b88e0f1bfe00dc04387270e0a1e240c080b3014e1b448f5832f066a0d2c1478e86a3e301ec8f451ef838207c28f5c1810186032c8f58ebf23db15dc2af51eb8da2062c0c38e2b1c8647a60808160a3cf0a3c05b878723cb214c39851e381b60a3c3c387010e6202dc22a91d0a3c3011c04d51df88b647468b38eb4a2f347448bc51dd8bda2b128edc6d103260cca8ecc0bb23af02f419951d584fa474e0e381faa3a31b448e8832b05b63a628e8d1790dba19f48e882d70d9d47468bc86cd1d31473e13e91cd838e07f241ac6630e231c4441a5179a2f22b242f2830723971a4c37990fd0d6d45e65648ec10dbe1a0c2de83e122f1472623a8446a38f1b44880c07b02c10cb6349910086570cb4063832a8f2b032419747158e2a1e528e2c1cf0d111c4e389884ea38714b42b551c18f4e0cf2047c08f08a117c634a85f10d6d46fe0a28168a37b211438bc71710ca46ee34986f48e1f212438787ab067546e633986f4a36f202438987af067946d6084919ea367454c01551b18ad61a3c25188050fba12ea8d7c1c9009207aa8d6c69f0de946ae3d3878f90ce1e3a8d4c0cb0ac1469e2b491a58fb6216c40151a38d161aea8d0c1230575467e16b82a89083210433d475f8ebe1f7642587dc8fdb1fb4433875a8e971c4c3a5519d809a07aa8cdc7f510161e7a8ccc7d9232f219c3f651958fda219c42251938e1e1e4c15d51918fb21f9643387e485eb1b4417a518f804a009c2cc518d8d4a462e09184d6a3131a0c88e5187851a0d0a8c2c2770435460e29e86330746111a8c0c6f10cc22194433882ea2ff1adc8bec569093f21244258804892b125405f849ea2f71a7c18682b8a2f317e455b51778d1e128c25c51758032009c1d6517383920be28b8c2f505f201f40e48279043545be237916889cb13a42728106a2db039c032406b87fe01aa372c6e50a7206cc0d8819306ad45ae1b48412a2d313742ad516780fe11a41b48418a2cb1da4429878685f31b4417c5163817e03240d8516187961ab41e4515f81ca019a8aec82d0e89456e1e591598b9e17543445157818a00aa8aac6db1026212c42e515383961a228a8c4690791453e03f8ddf229b11ac20c514b8d9a14221fec0ed07fa019a8a4c0e5032206ba8a3c4730199451607f84b4a28714e4226455b832a156a2b6c5470ad945060728064a27f039489ec3f700cd44ee894912ca27303ec08e41b98a7211420d9c1b9017606ca89bc6370dd144d62bc8465093944ce14e80c703690fe61fc8068a26303ac1a7829c8b0709d4329441380fe11a4209457d8b0615f4374512f88ca127405d855ea25b376c2888ddea257118c1ef855d86c20f2a2acc55d01921562894c1950af211942af512788c60fac1e55125896212cc891d11f054d448636d833b10b2216c3d4511f83d20784015511d8a821ba288dc525080a188c28a91198db61fb488bc86710ad445631184050c2d444e34586b90b464446423881190b62042887c5250c6208de11b86db0f0620dc42f510d8c6e442e29c86e8a213154428e845d0de1441e29284050a35441608a82a8a1d7177c87551038a42145a880c6b921ff1bcc87ec84521f7219c43250f98d161a5c35d50f7820a056a87ac68b21e71a6435d50f1895a12bc01550ef8c560a2433350ed85420c2417d82e8a1d7073413b8202a1d314842a290e789521452872c2890c5608da35bc68b0d6d438e23f84831a9d) (q (ReplayFast.packedGroup 6 0x19c6e082cf067a1ea43d5885b10961e6442482eb0cea1aec975406785621b444668e37031e0584078801924762bd40ae8b0905f60c2c38b811f169e232c33e921d065e02f412c827d05020b4419e87a90f62216c3d987990fde21c417580650cf219d488486f50316153c03392a91be203446e94e378da22bd40ae8b09061638e490e819306560cbc71a82b104b209e413e8e2f05124a020aed1f302ba38e41a38e3682bb47cc5a788cd0da2063c0ae81ab16ae151c290856b0a8e200c404885b10161fbc43791b9220547ce38b811f0da22bd433e830706262b7c97282ce9c53212c42447178e2e4bc26dfc739016d1c5e3688af5169e4b94979921d24120d1c8f9832b1c320a046df82d704162d9471486930bca1c5a979ce391cd2387a972c30b06264b9458452f19c3a4bbe7348e36a5db1fac405886ea5d70b5c5b252e98d161a4c973c6bb094a148c42384bb0fb7216c3ed52e585aa2b7a96fc2211cd54b7619a86d125be4b72940c0571c66494c0e0928123dd4b8e3778e40a5c30d1471b52df86260c2c60752dd861a2ff296dc2130eee210c3b6926d25b3171c32552d78d3a152437a52d59d3a117475352d180f61b4496852d383320cca968c21f043a009406391c6a59f063c91d45e98bd2444a734c1971cd14b2e03d86d125954b3603d86d1005e00c46fa8e07259703f40ba815ea5930a8418982eaa3c3037c8f052c7804a00640f582aca58b0a04928c4670ca11c5e14283070d72019c42285530e2d1cf639e88550e35485e90b9250a5834ac415452bd9c66184471d512da25a372a90bd1f9032619f414086d10666485c96082d11cd2494c95e832f066a2acc55f88970ca2114c236846708e64b0c8f380db1d6e3ab42888e3ca587051c2a98e40a5830a042ef864ca57f119c06652bd84b6097472a52bb88b64a9295cc2810ca14ac607e9214a55f114c3285217a4a20a0490b929b8192194290bd25105021b4490b526780324502928cac70c7e082a723c28500cd1dce42987729bd7391c6f58dee80d7010c03545738ae6157a89dd1671cdd1c1e02b8261016e1cd4383876d2275019e94d8067041548f603e82790da208741108223037648f289dc64124d9019e95791f304c21b440c99209068e02f406180cb04f20cac0d782b102c6499c033922b013248ec20b92b92562035c9288dd11b9644ec38052b99bb6035c958526788b2117422f91671d5a44a47584067a2ce1b441a3832b0562482413c805704c2019c6ed8e6f01ae01d405b925523dd1c16421876c80cf058c368834706560ac490482790196064c8f9805704c24ae491d80670c224ac406b92511b9644ec5a740679c2e499c0338704a57301dc0b1819300ae098495980b70e6a1c1c3a1876d2572385c933870502de4ada95cc05704c247ba95bce171c06374495ac13902494ace06b80d31b894ac69298057016e1cd4383876d23de385c93387051cdd391e11982291c8d4abe0c9834701ca06bc03292710032471a38ec8430e394ab68b38ddaa527015c949529ba3e64a6a955c6111cb94a9e06e8064a53737cc94d8e5504f24a4294dcdf325363852952d1671cb94a6e03a8df32536082c13086d1032648241a380bd01960cac15892a5254e4aac954845908be397c8948e60a557062c8f68e60a553015405b925b02554a9e26985631cc2459c72e86110a9e2d3a952c0d701a6373c9028deca53703c407c929aa547036c05b52a190ce1e5a94fc0ed0afe06da94ec0d701a649448bc8dc4a5374854717529981920cca925c64119d11c1603b924b1c6602dc39987350e0a1c1c3a88743029604ac28884d30ac639ca033d1f9019e036c06b80d31ce237446f78193068e00fc0338079013e123c0db4e298cb638a26f5c2251bd54a5e020915ea52b1904629529380620172948c6d10cfa064c90482d106654a3e42a8726a51b0ac48f751178cf61b6c88b883ca5171bd4432c6db222e2192944d0fb101d480e2d1867b2406203a943c0e3250b012404d528380ea015c0e0926d2503083c93fc76b24fb21543ba5255a4aa1db293dc05724d949e623791e8a4ef1cc44298724a4eb01e401f809aa4e71b4431f8ca4a4e31b8401f804102fd45e62309178a4df1cd405b526d838207ca8bcc07922f149ae0bc81aea4d30094110524384f208828f4c4e90ac5476e8b38e809cd301ec8f4400980ea08a406980089be7476c91591f9248637cc734526781e203e490a8e32a4c7459c71d4e9181f2493a6f9d2630416476c921922b04fa064c7488df2a4cb017400181249d2308a49329267019a19742318e90a4cf03b432e8e90a4cb01fc47986111d19498e9218e7aa4c30104032524588c20332921c27d2411476e13e91db038e49140c99242a49f493c05b525f90861d0a92ec63f1331496e3a1925590861cd2927c73722ba0492921c27d01be476c02480792486082c368832f0666033419a82c72476493c1119255249a4964894925b03061974712525b8cba38f292cd2571c82062c70852578306061c71352559cf6494c229800901b649542318e70a4ab035c0328dcb24a2118489d8ddb0e0318445a7400984c20a3c8f38787001201543808e170ee6459c10786111c45494e03980751c65494606d80d71bb9493e8f082a8a49b38d40c18e18a49738cc0c18e16a3c301e40bc91e0a493) (ReplayFast.packedGroup 6 0x1ccc42a87510eea1f0c99d935102964dac9af5351a2ce1cec9b6933901f2053c17f82e505ce37047518e9d0c221044207801306ba0d7c29986eb26a2083a9b6ce2b1d4e03e4172814ea6d7052c0a680f905ca387a99cce1f1c464cac2084dc38dde4ce239dd35b1cd51bb639d80b68a27063c004931924a6060406480c700a606440c9819526ca4d9c9b1933d05ca02dc39988550ea21dd43e1934b22ce1e249b4851301f20522289c1c504231bbc75841c58a4e0b9430885110a264cac1088213081a370c376830503894da671385111c451e263c48ebea6cf4d9c132826726763a9a9b3d3191cd64cec99a535da66a4d7299ec0c9018e19448ef933d0e594d9675191670a223a729b1d13b0a2239ca9b0c6111d394d7e07c8e16a6bb39ac1338ea6a6b74a1473b5359899a14229abc0bb26ab031c14c41c5838a070c9a8c631222d4d260049319031e4cfe03392bd1c8510463088410a66b099499a5337856207ea920d2411d294cc638e87d4a657099417280110026053c2048212a5bf1bbc74252858dde39ca91bc731016d47ee9a0825f1cd546e622d9262a297116c884d1671d392fbe5f7826b04da396a5f7ce6504d23a9a396d1671d610ce638c8338856f1bbc73542b38c223262004c1910011047e8fd81f28013002406480c7221200240ca8e27018e1bbc9488e1e801319f408f93370566002418382d3229646e40ca82b50e5a03e415a82690192031c06080530da20adc1728bef03ea07c42e381bb0caa08849984bef83021dc43ff8747025615242a7934f034e30f2396c6d11d2a3a141a7934f0e5a2fba8dcd3370566002415a811f0cfa0c1c169914b00a6035c9a591b9032a3afc03982690da248dc73982e5159548de0c080c9018e03043688221043a00a4111841923ce117475851b980a609a415a80d72696452c039818f0302031c06082b70dde1b4491b9323044608728a5c18f17ef032406391b926a10ade3688bf717f100260c793591c724cdc08f867d05a6031c0ca935705664d6c7458009031e0adc71c4ea58c2239aa15bd1671d3a14445804009831e38e403981810176031c06080530da2068c1a7932b01ae09749a58ea708be479c111821d1cd600241128df5250a392a159c11f031e031c9aa819505664a4471c42b3818e047c9aa9357266e032433e935905a64cfc96f80f900e60604064805305663a8406c8457016e1cc4399873510a6215442187190e061d443e1876d03e6171c8b38e9d0a22052c0b182b706b2001c19cc3cb07a6018215bc0bb0182014c00a840b005a00bc20d809d1be90ace9ad8e8b056e0acc96f80f9066a014c75281f30ee21ffc8b38e9d08b6144419c4ea58192031c37086850b8e195475385c91d4a0fa4895857f0366452c385c11909a10ce66e080730302014c39c870b0eae02dc0a580d702c60c0c9a48339002a1ea41ae835f107f216c41f867aa6b74b7c07c80730302014c9ad81f10ee21ffc39c87470256459c74e845b0a2202dc06c85491d4215fc61e535b8192031c99fc26b267d4d6608f80c72521483e90791eea6af4a447515355a66e047c33e8307056a0b4c9aa472d80e609a406380c100a61b4417281451ce6088410e93210376088c6fe81f101a200bc043872d0ee14d56368935386162b2a9a8c1951c812fde07c807303021b442a885470a9e4aa45fd8bf709e226a402d8bf0a69b0c345fb5333861a4cca99bc0c701924d3499b534f8da230241898c5ea69b065473080c7023e4a443778e5aa68b014c9a2534b8192031c328478b8e3a1e2a9a4c0bb018200b401780351bea4d2474d52df818e030436881bb03824b7a9a4c44101394d1e1b083c880c7014c0315345806601729a1ce77262a394a9a0c26504b639fa99fc6511d4d4cf606480c708ba3afc99dc5df0ca94ce63088eb0a66f194473252cb805e00c46f692cb1c014cd61368e76a41b014c93287ff0ee207c400780052419499602987210e8e49928efc45f23bd495692a81f4a6671b441858bf8a6631bbc73b532f8176031c14e532d86262432995ce7f056a3862969c6d104e64b4a994d25f0ea5487e00a80b7243e1c0a993c0fb05514c9639c820d0ef71ffc3bd522580fa4892991d3231c854c560e49314a6470b9473b47b990861ee2990c0790da208fc10e531f84ea194298ed277016d488639980b68e7b0b9405b92210291043639e810ca637399c1728e7ea47f1b4491f531980fa4b9a98bc0e105294c56368807d047a087a923c1c7248d4c4e38e8728a6230b94106530f8a4212a42a28516a5f303ac97c530d8da24c2e0cc8273065d4be6734867d243a4be41694d519b4610146a8530980ea08323cbc68b0f2d4c1e17d830b06754c1636f86d104ae0954981c26f04414b9e36892e68f33216c3cc53018082450297fc2d5059d4bf6075829c8faf1f5c3d2872ea5f71dec396c7ff0e594be6138829ca5ef01e4070824925094bd690e8e34a5e338a43d552eb83aa0ab2973c1cd04ee0882972c27103f51ae635c92818db6211c42d8858a3e7010c15651c1817649828dcc6ef0ca2390a884c6511c5538de34592e68e271c4c3f0484984e2474a3f7c49f0ad51e5e34986b88e2f21a40aec85b0fdd019e3688af502ba2c2418582fb00ce2b7c35dd2c90f2e219c8e040678da22bd40ae8b0905f60c2c38b811f0cfa))) (q (ReplayFast.packedGroup 6 0x2fbc05b93af00121ccc42a87512762323c1e9873510861db41ac80110026053c17293a709a60f349d9c5c7062607da9d3c4530196031436881430dde389c739822109c64e9a9d7c73310aa1dd43a8818500e64744746932b275d4ec673086ef1cc9323e8b3873310aa1f0c9d68c8f275f1ccc42a87c30ea2061422980bf018a02a403991d11d1a102c172841b083a108c0a68eab1bfe058c025809c991f061422980cb018a02a403986ef191e3ac42088e72a75b1cc4429871927414eae1a781aea743014c9d053a99bea071473553a7804a04c29d2d2b91d4d4e8e05b925b024d4e860038060a73f44a4750539d80fe10629cdc26104d6395a9ccc2b50c222ff29cbc27101994e568948e82a72744a49c8cdf9038a39c29c7ce77038a37fa9c6ce5123a14e2e1eb8488a71301fc20c8363082e1b7c138937d019a03840dc538784e219429c2c0532691050e0c2807302854dde05f80cb05314d0e2398e509047208c42d932190d21bc2961c46508e63ae2054c0a92483002475dc46f23d93a561368073030a002472a927908de385c2b180f9056a134c9544e8d8e6a210c3b68e7700fa4b9c732830717de002402986d1268609bc0de822103e2009415882b5025e38aa728c27f0ca11da6004870388e647b2201c25f04d2395a19cc473263d050e07c82b5255102a68b38e8d06723afc0398eb10286035c0688e851bfa487475181c51ce6184417280a904e244c474a40a981ae3a140688dfd038a39cc0548ebf1cc20704109877710861db432080a900a649b20e2c26f2641050e74683391d7e3ac422e81431d4607147398611080639849208df288073a3419c8ebf038a39cc03981410da2100c742870725862bd2201c0090da209cc728832e838b002402986d100fa4b9c13c91f91cc20884199832f044609ac0dd82b1066a07c43b488530f0e0a3c9bb41439d1a0ce475f845d00e6014c0c2826d016e1ccc42a87510eea1f0c0a193191ce6184417281c50426003c0a441439d1a0ce475f845d00e60614029826d016e1ccc42a87751cc2050c739861105ca07041094143867239847468ebf08ba01cc0c2805304da02dc0a18e850cba196c75b8ebb080602f406583e90932106c22e80b70e6621543e1863f0c821034009811e88070024231936e828701f439988550e061cc44298725067201cc02986d104de4c8410e82211bfa088c0dd802f26e2021c201814300294e0e05f829ca6fb01fc9be538186c60384228537d88c203bc06652738c7e1904939814515593a9e1058ea68673459c19c5371805e022a19cc5111d1a477c0c380731d6a0ce49b88e6f26fa3a7413e827325b64e1a9bec5111d1a4df29b8c3391d1a14449c252db81ae4dc219cce8d0a223ad419c8e6f04ce477c0c3807300a64b6c05b80d71d0248749c152db9d1a144475a83391cde099c00486d10e6a210c3b6937d1d3a0ccc15893811cba48746f943399d1a144475a91df030e01cc9c492db06714e2606b80d11d024c846fb53879cba1c1c74053859d6a09e49c1c6ef1d390ce602986d100fa4b9c1108e5d005206ec0e4826b1c9a02dc0198731023e214c2e38338a703014c8f7537d8dde3ad296dc0c51d1a144475a91df030e01cc00480530da24b9c1108e5d004a06ec13580b70e6a210c3b681f1056204bc1999369056a3a72746d16726fa3a3403980531d624e04233938304b209d413f828104f63a147308ea31ce6035c0e08185270a101c96d538588ce4dee029937aa70749449c0d37d1d6201cc0298eb701b211549af80cb04b209fc140827b1cc23a8c73981c1030a4dea728c3451d29323e02986d125ce088473081c904d2323c728537da6be14440c3807322ce4df29bfc0d701a237c29bec27b04fe09d412c80cb00a639bc7408e5d01ae070432585c70aa2047a289c513016d4dee96c811ea6e34874740536f8dbe1b4403e821d044203340e49370a6bf11c4328520989a604c2746c1471d1a4824140936f1d4548269b78ea324123a52746d35f1d1a0a049b24e8da6e63a329bcc225242d3a369af85111d3a0a049048e8ca6ef4874742536f80e61b441728e7300fa4b9c13d936f0442398475881bb04d24ddc9288eb6a6ef014c06c8455023e4dd62e384710ca94dce2368650a6c7037c066535f8a22051c03986d105ca4d8c03e92e704f608840dd936f24a24d7a9b8c0e304ad4dbe368936180fa09ec110802908da10629afc0531d5a397423880d908ae09a432a93498b8e047a64ac27b0ca1323e05b80330a271cd438e80608013031c064818f0a26034406c80091bd238f48bc86512691002606480c70da2064c0ca916726de19449b880091d463ac475f82e5056500269b8936f22ce064c368935f19320024377936080134dbc368935f018e032428980d90ca23ae40048c8f0a9215fc64a40098302063c004931924a64dbc0c8819326e2031c064851301b219449b6875310861d0c71580f91d72014c36884d3024e0f9c02d8c70a6bf064c064851301b24dc4172935f1d414dc606380c9001219440ca819326321cea9b7c0c922ce06540c980c726ca19443c482110a22144c06c81951d6e4dae064935f81764d461f3933d8afe127299dc2111d69144e00480c9018e144c8b3933b2691144e0c780092632494c0c080c9018e014c2898191032606549b3933d016e) (q (ReplayFast.packedGroup 6 0x48e620d8498a3b7370420f86d11cbe39c4750826900fa09ec110821d030a39d60dd82232759370620f82b7015200247418dc11cea3a1c8ed8eab88c63aac3808e669d5709e49b74e759b820c1c20f82b71d0618ec23393a49b83107c15b8e8325b2118c73f92df1d0d107e20f845908aa4eac3b491d088430b9415a8bf8883f39d4210820b0cba0adc73a84211be6082c20f8073028200240298e571b8202dc0c3924d24f23a126e0c00900a61b4439a88430eda3704733807d04f2088419981bb247137068b38e8101521c02210ce75015200249c6932b1b824c649db84210dde47b415944219cea370498c935d00e6014c054938d276e061405b873310aa1f0c3ba87510e62214c38c81410841370699580091b8239d49c693b7271a19749cd807d1cea2fbc0398053016e1cc44298719271a4cac8e88e65276201841e983d71d560d841e493bb89a6138c0a18e2aa76301cc02980b70e6621543e18751015200b40038003000a00bc205814b275a37fc20d81630446028a9cdce7517de49049cd532ba71a39d49d8931926ba4edc0c2807300a602dc39988550f861dd43a8873110a61c6498c8e7501520504237932aa76311bc96a8e75271a2fbc9d893b78cba3a9a9d8ce7508de032c06286d12736088410e81bb04464eb49d853af8dde39829d6c07300a602dc39a88430eda02a48f381f105624cca9cdc07300a602dc39988550f861dd43a8873110a61c6473a80a902824cae15986ef0843474473b93232656108423f840aa71b0adc73a8e7f1d0e4e3496fd2df001247b29c6c2b708de4b7a73ace75271311c495c4e759cea4a962388e509ceb00242388e751b8306140c18dc09ceb4b6423880731cea396c64a825d23d239aa73ac07300a64b6412f80b70e6621543e187510e62214c38c84710152192c73a82e50842053c008800f08fe4e1420592a49ceb11c4325865104f61bac2e983db1ce94b6615b80731cfe06142388c951ca2399c72b840323d307049bd4c8f9cfe4b7c74346eb80e6395496c93b8884302a40398053029e000c030441f97de4e6c10542e385ca2bb215bc0a90012323c98c8271056e114c171865123be107c753845d084203bc066864912c9107e8ef841e88433adc75693890abd0b8e229845908aa4e3215bd21d05c6323c1389319015200249b386510dd610848f482b68dd73a8475380ef26fa1bac06651e98da247a215bc2b71ced4d9e237847126ce3a349c3c6ef05654d9e23884631d7147a617289150dde03340778eb885cf11cc2338eb685c7002417382e3030a060c90e8dc1a5aa47a470f42e3a43a0b9c647800905c639442108ebb1d451bae7528e9c88434c6420fc0a924820ace3688e731d7e459c17282b31d610b8e039805305ce323c1389367016e1ccc42a87c3263202a4368841f084237047358ea722ce0b8c74e442185ce323c13893190152050400486d101d6033448a86ef2645107e1739387191d0d7e211893a85cf4874173435d9b3e15246c242e785ce11bc96a42e7991e4c64238935d015201cc02986d1016e1ccc42a87c3275a37047358ea722ce11bc74e8ea305c718449db8c99081e0d741af82e705c61bac20f8421222d4eb6647931908e24d740398053016e02a436893af0dde4eb4172863f19314eb62378e72a5ab06140c38ea2991f48746475255a4aa02da6e1c26323dd323e6e18c8f08a64c7c8b392d4991f323c6e193ad273e3a8a9d6cc8f1b863a840778dc11cb602a4039800900a61b440c393ad263e2fbc75380b70e6621543a887750f86459c74e8ea5019a09bc73581c10c22104464c820f081e00441ae835f05ce0b8c3758631029614cc88b4ea580fa3a944b253ad991e370c746c4631d41370e0048dc308a647b474691df1d7e11743964e8d88a64c7a6e1d241275a4c7c9d88c8f275a4c7c5f780a90da2459c74693bb05ca370c64c53bb80124ed63778eb71ce603bc9d34e8d830a01cc02980b70e6621543e187750ea202a43688eb91d1a474407782e503824cac2058915029a083420d808502c6088c0508dfea75b323c23884631d6e1bbc75c534990aa1f0a647cc8f00124d248f653a780fa09bc06653a180fe105a9a4c46f191f02a40398053191e4eac9d38ea31cb6061c8b38e9d263e2fbc75380b70e621ccc42988550e321f0c9db835900264e841e9934907954eae22b84550e594e9e647931f17de4ec48b38073030a014c05b873310aa1f0c05493ab275a4e9c9da818500e602a439988550ea20b940a780f100124db49d9c4e302614eb61e98073030a014c05b873510861db439988550ea202a41ac801100260f2c9d9814ea757459c39988550f861d440c280a900e64eb49dd82e5029a058c9da800927563a629ddd167274f1ccc42a87c3015201cc9d38e8ca75703ac9d553b980a602dc39888530e320184002811e991f02a40398053018a032c2298c8f1d4637040c3916708e23a745f78ea7016e1cc4399885310aa1c943a887750f864edc003801100260d741af814f02960bfc9dc8e6b05ce1844107840f0dd618c420f9116a7731b440e2821d1bea088c211808aa76f10442058e6b084607146fa4c8f88a602a40398053030a11c45f780b70e6621543e19167275e323c9d393b5882208429d3c6ef1d6239cc20581c5084637f2647c053015211c42298073030a) (ReplayFast.packedGroup 6 0x9bc73542b7991e002437086df056e1cb498c82711bda47a48a5847500fe105c20c9381272d1cb66478bef056e00248bc8ded23da1cb274ac0531c5639dc7328189056a476c90787448e5b09bc00980a91d2a1cb4903c6d100f600240b080fd01e239a4009806700a601dc22e86111caa380c70b8139056a04943a2882d0e6e02dc068923b1bdd3a5600980a90da201ec004816101fa03c473480531cee3afc8ed807523be1d1441687371d2a02da8bcc0130012390c75d92e29d2b034474a514b80264cfa15bd179056e032c647931923d239a436880c500120584012867d229547a60098067001238f4721937d25790ade009917923d202a406580c5191e00243688bef240e39a40b0802501e203f41109167056e118c3e1520788c638f28f4c0cb018a004c03380090da21194961846b1c7a3ab40b08611004a0884738517981960314647801300121b4423780a923d24c6499a91791cd2058401280fd03fa4c6499a801301520364229806700a6175c9ad8075016e1cc44298719240e1844396c6ef0e59481e06c80531c56383c760803102720f6c02f51e9802611bc0548c8f17de036406580c500121b448bc8e6902c2009407880fd0442459c15bc4530026019c02982b700ea02dc39a88430e86476c3088e5d1c463a9470451db80a638ac7078ea51cc90ade22980cb018a014c02c82b71caa385c03b82b5016e496c95b517981b2114c06580c50026019c02986d11c86459c95e8e3b262a071410e80771c5a37a411180b70066108c93b808aa297032c9729131059d44ee0c48e2b1c463aae3088e169d4b0ad495a4e95a47637fa73ac6e10dbe01ec03c807f1bd211341af8e3a9c8b09a472a4ded80f6370607580cc991f09d49af47c38026002406880d91bf248ec71e478781d64e5a173c467263d0b8e00980090da238e4735814d80f6053215bc01300121b4471d8e6f029b49a40b040a9831206347138e691c81004e00480a90026033c06b80d9029a0adc9bf8e8300f245e496d82e31d56082a171c281257d0ade90e814d85ce02a400980d701a203640a682b705c637d475391790e023a723b4c83b08231ecc3d8834285c71b4405482e305cf004c06b80d9029a0b9c9ca8c8e85cf004c06893a90026034406c9393029a4e3c00493b50152004c06b80d101b2053423182b78da23a0c7508eb927220b9464c86110821053615b8467263e004c06b80090da202a406c814d05c639fa15bc01301b2034406b80a90da23a0c75082e32721004e05482e700260adc105401385ce004c22992b88e7309fc95742e78026114c00482e7229647b475142e785ce0b9436880a915d91bae1148b84883f4ccc9a742e780260b9c8ef841f23ea1174894872c883f004c20f8eb908ba10468b38eac85cf004c173913b08b61da473942e788a632520a6ce831cce09ec9b740138026053410580a9056f18fc5a7414d80260a0420f814d24a24a9472f414d9b82053412d800900261b4414083330562107c039805323de1dc43ff8739016e061c1738650829b370420f801305024b1400486d106660ac4197833500a639c403e92e723f2088472f82230376097491a40139b82107c15b80a900e600240298e450dd64c648fd80b70e6621543a887750f861e1c6f6814d1d423a9c8b38e9d1d4a1844208840f0022004c20d814b041e058c11182291bea038c050414da3f6391403986d105ca24540a7814d1d2a003c07a80f902c608341118229044a459c73a93390dde49e41594e759c1e37fc729804d1ce93a563688c990c7e3ae26f6c787083e1bac98c80a9001239dc73593671bda158c9c34e8d87d2175c1e74ded9cee02a426e93868f0f107c722807300a6370415b86eb263247ec05b873310aa1dd43a88ded1d1a1e1c7504e8d84fe107c05480730da20b9448a814f029a003c07a8163041a088c114822524a2382c6fc8e4f1ca2013405f809a9bdb4c64738878788ce3942375c41f1c8a02a403980530dd62fbc05b87330e6a215442187510f861db43c38ded1d42396c75391671d3a49b420885c706b644ac74d4ded81522fbc36882e51932459c6f692ab1cc937b620f8e4500e602a4172814f01e2002402991ef24da0ac4320812f26d91e1e20f8e4500e6014c3758bef016e1cdc41687fb0e6621543e1873110a61c6415b80a900121e1c7508e8d1cb639ac8b3936f1d3a02f46f6912b1d3600d41ad806108160f4c20d83cf092e134c26e85650aae3a8a6f6c0b70e6621543e186830cfa171c2f1811f07d2481a3c3c6eb0f0e399492093ae8f0f107c722807300a61bac5f78dc101523a5403e8ded0f0e032c2e386411b8201cc02980b70e62214c38c91d1276201841e993bb079d3a5637580a91cee3a549c3478780fa02dc39888530f0e1b4492a811f056206ec999821f04460a3a6f6c07d1b821b446f64e7581c6026a6f6c2211cea0872375c41f1c8a0adc03984710dd64d048ed8ded23d2396a6f6c07300a602dc39988550eea1d442388dc101521b441728915029e05340078163041a088c114822526f637b28edc41f1c8a01cc15b86eb268211c48f48e5e8dd711c43758c951cd51bae8ed841f1c8a11c46e0825f192a44ec72a86eb07a601cc02980b70e6621543e184710152194432580bd270a481e24c8013240d39160c2939f25a937b66f692871c89)))) (q (q (ReplayFast.packedGroup 6 0x50c159841f0dde0d3c74c41438a224da415a8e6081070b9436888f711f62fe45fe84070a2237b4308840901f2399475f846f0382158c269814302561d143a1882d10861c243bc8753002a08340a4802d0106088c0b1809b1bfd0d7e00486d11b9e37249cc8de285c70adc7358e771d764a1215bc67d021a0b4c00486e10dbe09d417382e300ce38e471d8dcb1c5e384471e80e7056a11c40668079056e39d2171c10d05c611c475d82e704ea19f416986e10dbe106407380cd00f211343838e9d26ca3a841af8df48e0f1b4417288fb122a24644879369080a0ad472e44218246387220cc67d05a600243688dcf1b92375c896842085c70b9c13a867d05a6002437086df1ba239ac7378e551c2e039c15a8471019a01e44858907056f11342028900821b0434647933f05c60adc0929148856f19f415b4417a4e20192171c0090da2375c6ed8de305ca184464c927922590ade1a782cd24ce04ba092d2712281043664792790e7502ce01f92a6806300c413282631cb500c67228e6a802709d414e4009824a4874004801308320492004c12500260024368827d06660af4960812500260024368827d06660b1c98c841724b24d0c8a54013a2ce049400486d1016601ec0b08025248602cc00482b7024a004c033870704161c8491d922b242e00c430882291bed00c6368807b00120584078921b02c604949588e69082e029c70182e31c2e00c409c810c8e0f04947348281252102ce15b8417014e02cc09280130012014c3688e2f1c6a1c1c03e91f904f20884111832f066606ec8fe4707824a4e248a5441997de37ca20bd167024a105c20c8df32712049220cd21d0249105e092867d082e106473487c3261a4b4c1a282d08833035c092801325e9105e092841704b21064734929088331b44092800904b20cbc0098e2f04ba4b8471a4417882e04940098067083219241054419882e114c95c8124882f105c092841904f21c1c03a80771cdd1c1e0098067056e049420b841904f20a04390820b00a602dc39888530e320b8c30887071cb9106673492910249105e15b8125060e004c71a8e3b1c5e105c229845d2749105e0098e3b00ee049400480530da202dc91e8735229638cc42182810eda4a3419942b7824a004c004867d0da209cc1978333068a4bbc1684125882e4424009841725e638e4368807b0012058407e8e07027203c401282b70f86019c03b873f1cb64c6473584190c223a9c13f8739024a062c9a18ea2824b014c05b80530e6a210c3a1933702491cfe03b8013082e4bcc71c86d100f600240b080fd1c0e04e490d8163056e1f0c96692930e362154393873f03163a8c9cf923b1bea108c044473f856e105c73f801325e638e4368807b0012058407e8e0702721f0c949871910a61cfc398825d00ee03c402980b7024e114c22d84d30ac63a8a5f7c46d1ca1105e8b3801300ce105c5f79319229639a489d841717de4c648a586d100f600240b080fd01e2009c01282b70f8639a40098067266a014c70091d11c4638247378031027201d47028649016d381602987310e6a214c42187190e86017c093812507a6134c1588e0c9c03105c5f7931922961b4403d800902c203f40788027004a0adc3e18e69266a014c03b8e011c0a02da700c01300ce4c646f6805300b21cc439a885310861c643a18e010c22380c95b803102720ac402f812707a6134c706c1fb01960f22700c73110a61c640298e0f006238625f7c01300122fbc75d80a897df0adc20b8bef1c1a1b4403d800902c203f43e18e6923d2105c5f782b71c1a39a433e82d31c4e3804702c45b08ba11548fa8eb89c034b4403b86d100f600240b080fd01e21f0c7348053016e1cc439a885310861c643a191db1c0a384c9658e151c02386609c805c9c2701dc02980b70e6a210c3b6873110a61c94111801300ce479c31e9333023e07d42028005037a0ad40458e130486379a702c0531c3238147528e569c4f1b4403d800902c203f40788e69240e3a52706c0130012390c71a8e3b1c5e01dc22e8e0d031202a493c8e109c1b035c009806700a6383470882b50c7a4952706c013001249e49714ded9d5638aa390ce811cce1844743441788e239442388ded056e11c48fd807b1cd200243e186d102c203f4328827b01e2100c0298e0d0ac6134c3908e551c2a380472e80750272049c39f874510a620b438c8737082e02da390c4710e42192a705cab506162aca390c471001238342b184d3056e47ec03d8e690f861b440b080fd0ca209ec078840300a6171c705926d00ea07043b893850ffe1c843a384171c460ad4095441788aa44a420b4e0d856e11c48fd807b1cd200243e186d102c203f4328827b0806014c7068e55259638547008e6100ea04e495d91e49c1b0adc23891fb00f639a400487c30da2058407e865104f6100c705864b22f2070403a80530b8e4e14936845b0ee2389c70687ff056a04e49324e0b9c06382c70b51fb8806004c0048e3b1c5e47b40098c951c66070403b8e3501ae02a472091b926f547a672e91799c463824705c2b5027248326f6c013001247b405447c3801248ec9bf42e38da201ec004816101fa39a47018e1705c63952396c405162510669a091fb1ccd105e3e18e5f1c4a382c171c13925250ade0098067191e0adc75382e30c224422171c2b705c6) (q (ReplayFast.packedGroup 6 0xd7a1fec03126320b8c0048dd101ca39bc73386e10dbe0acc0328251008200fc93880451c0637bc6f58e6d07e3113c0b2842514450b8e01893190dbe03ac17180838566020c1f2c0eb04e20a62171c0eb04e2083414e42b783220332106c009069e3752054c1c703d5020e90282548063020c01882b7267e00242048dca8063020c71d8077006238e47178403015238d40048dcb0dbe1b4415984091c5a38cc12882251c1502a671c80a91c6a015c72091b90012372c19a82b31c5a1cec0598de8810700c40418e9d1cfe0b8c753820d0cba4e7a171c20d056f0654381420d9d4614440048dd70566102473f8e4b0dbe39ac1288225157d049613d8654810700c409282e32252020c7408eb50cba3ab2041c031024a0b8c894820d056e020a19cd129080d0a0e1858416810700c409282e3032a0a0c1f29129032a083420380e501050836201818500e63a1c7328eb900ae115406d80b70e6621543a88775041a00242048de2841b00246f180e5030a01cc73b93230382083411182291bfe49d48f0816307e2383a141d12908060614039833905060ade1fe840701660acc072807d0dbe1b4415b428380e60614201833922520a0c23b865d1cbd11de89484070566117419a818500e602cc02b865d1bf21cec7274407801219746ee42838506065400486d11ba61c8498d80e5123211bc0664339866a44a40ca80091bc63a1c7328eb901ca0acc22a80db1ca61cdc3758dff0446089493a8e77035611dc2af42e3824a4cec19c81250062002420382e30dde377c204c0e500fa1b44159840900c9101e201818500e6002433e8de31cca3afc072805723be144420f82b305620b4c7298191229206f40db816303e215943b887ff0eae1ff40a5855701e2482219cc1250062100c0c2807300120cd419c8ddb1cba3a0475882b300ae477c726873b016637da19cc031024a0b8c39c833900fa1b7c3688407017a0d7c15982b784ae0adc10f473b8466034c8f3435f80120d7a39cc3fd066a100c0c280730012378c75f82b323be1cdc0598dfe8e6f394c06982330dd50ff603e80090da2374c07282b307fa102600d803f260a087a1fec00900ca374a171c12505c60ce6059840885c700c419c812505c61cea19cc0091ba6399c1fe83388dd7399402b91e688ef015c03e86d101964b0c10e822323c5101e03e86df0da2489c10e43e58cfa1b44390931b1d0e319c37792dd1d0a49e4169412587ca049413d929a87cb1b7c018812500fa09ec368821d0442072412b80df028711c40664125a69600c4201818500e600240928ddb1cba39bc02b81c105ca02cc7378e810012376c37086df0da2094c6fb822901a62e14106877510aa1ccc05b85511d6244a4756844d16fe11dc2148b7d07ca3aa2092c031028644a409283fd05c602cc8948009225a0b943688aec85c70b940188403030a01cc36f86d104a61bac171822901a62e1446b8b8d0a22101c73080b703824c92375c0090da244b43758dc487fb0b9489480090dbe1b446e98e850a220acc1288e49170a08b46f8803f07f904960048dd101da04942bf81b08e6b1cdc05b41438062050c38183388e0f1154951433981660ce21f8c0f502910ce637086df0da2094c226833905ca0b8c1f88e831d6e08a42888b8485c71b7c12986d11be237f428882e317090fc6368842316fe31f411485111d090ce636f82531cce37bc7398e710a22108c5da82e39bd60ace02191408287100c0c280730012373c6ee8dd11ba6015c06d845505ca070405b873310aa1d443ba820d044608a41128dc51b9a01e402491e101be371c04d80f502c60522018c03102862fdc71c41438062050c0048dd7042302ec03291c123e50716021916c828700c406380c100121a0c33e86d10e0e050c6ed8e5d1d6a07141698e23056a0844737822100520fc42f18eb3224e196475642119d6a1b44172863f17f9071638381431d6a084401841438062065433e833905a61c1c0188181018e030434186d10566081498a81c5043a08841118029028610241f885e3224d050e03986830cfa050c1f885e305c50ace9ad82e505661b445fe8bf90c221e22383d34b0061105e3688bfd17f210145f94211833e084219cc191006300c400484171b9500c60188009082e375a018c07306721b44018807d04de087411181c5262a061439884170e690b8e36f86e1089a0b8c39c8707056a397c32c8e628e0f1c1c32392948e73399415a873887e3039c00d83f100d11ce675c938f0f12108c60f47358012050c6ed473181de118c0664417806201f4368826f082e08820a1c0091bc611746e7805702851c1e6208c53080a309220cc4650199105e07382b6881300246f1835f8dde377a19cc03108e209bc32842e38dbe1b8422686d126d238946f3842318fa0c4c60f42b7803601920a1c0091b9e37746e68dc504d200e421180d5021b4c7404540318062043499f818503064b5493c8e1e821b043471c83390151043619c92d48063494c004810d056e4cfc17180311bae3a2c073834f0107105c0d740318cfa0b4c01886d105ca020c72e8e231d6a015c0e080f9056a2ff437786471d6207dc23785630ee2134c3ff87470255020e172867d05a600c4368835f01ce020c2048143193237b430882b51cc9050e172835f01ce020c8f68142881319f4169846f0567) (ReplayFast.packedGroup 6 0x1d473a4e859c522092741c07300e20c0c0b54e81a61e39fe3f88e779c52468a73ac5890c3139ce37e86e89ce3129428d4e6f80f24d8a736c36107c20f22735c04b013939a69d0939d06c606e2733ce690306399a734ce691f6e062c8094e69831206140c68fb89ccf061c0c28fda9ccb036406880d71ed110660ca80ed0831398e01a80d707b20182730c1010e41397e31b844e9cbb02fc05e865087f3039c02283f89cb703f40c7816f02b137d61b084e91be9395e06a803b0852022a72ac193036d394e01380ff07a239462ec85dd0d11393e2cc86889c9b01e40bf4e4b8a7e1ba214dc273053539261b6836b0d111cf603a82650e79391690581f29c8709cc1a28e2c9c7b2ff41d64e3b86aa1ba271cc463079538d61f383ce9c67064c935435186a21ba2717c4a50a2938b6077829c9c570b7c1994e2787c60f2a712c0e10539388e18982129c3f00bc1eb842900be386698980889c2f46ac19d4e15802e0192709c2750531384606381ae9c1f0d2c13992fc9c1b099c9374e0981d61262703c53d0dd1381617c832e9c0709cc14e4df9863e03320d0c1a11bf138060988027079137fe5fe83b09bfb14bc36d4dd988e637626fcc281228d37d623783c89be714948904df1885202226f6c6cd05b937ae1d88633228537a623183c89bcf1b343054de3817a02ec1974de1849a1ba26efd2a10ff1377601483ae9bb7454c0f54dd98502194a6ebc36107a1375626985c707a1374e38e80609ba311c42ae4dcf808601926e6c7b10db5372e313880a9b930a041974dc786c20f8c1d84dc58fa212226e1c3990c6646242de4c8f85be0cd41944c5386c20ec2620c6db184b1ec419e4bfd86ce0d94344486780920934222809e90c7061c3e0486190ae20242b4485f81da125a3bbc7770e0a2fe242ec2130eee1c140f8485b8d9a182201bc057006d0436038810c823f015c08f485980ae495242ac0752621214e06c938a8dcb1504372484b8da245c2421c0eb226521060389370907b098c9414837801244b2030c05300c10176029805c80bf014c02f45a58d1a16922d3c68d0b4d0526039814883e3015c0f8408b80e2022a107c075041d052e039814a829f01cc0a7408780e2021a206c077081907de02b81f683e7015c0f941f580ae07d2095c0550255049e02a812682530154094440b80ee102a207c077081d02260388088897b1a3c25e44c18d1e130225fc68f097d12ee34784ba842701d410944b98d1e12e2416c30121c916a634685a88b431a342d045a38d1a168a413c84b10812076425881c8fd3212c3f4479390961e4a3a4c84b0e91204e42588129017216c41e477f90b61dfa3aec85b0eb91d9e42187668f83214c91b47b390a61f023d8c7b30f611e863d987a08f0b1ecc3c247638f661d8a3a6c7b30e99202640588088feb202c3fa47eb90161faa3f0c80b0fc11f3e40587ce8ec3202c3b04821906e209a40fc837103d1f3641b87cc902b20dc40a467b90ce19ea40cc86710411ef643388188f4b1e943de42a3905a0a8a3fdc82d0ff51ede42a87b68ecb21543b246db90c61b6a42bc8610db520f642c86da8ff3215c36d478d90be1b6a384c85d0db519ee41e867a8a6b1fe429a42a38f1a0a8a00ac70900292fe602b8dc297ef03e402a923097df118c74648fb80fa461247bc0ed2269028e03c80a2813f01e404f441580fe1052110c07d0441086603e8218843701f410d421d80fa087210fc07d043d027603c809c813701e404d40a180f2028217bc6d105ed0bce36882f28fff01ec87b415b80f6056a0acc07b02b1057e03d815e82c310040b042e780fa0b9a3fec00925591f261b491508f87011489f47a38012378a3c4c0091bbd1e0e0048ddc8ef300246ec47758012374a3b8c0091ba11db60048dce8ea700246e64751801237223a7c0091b8d1d160048dc48e8700246e5473f8012375a39dc0091bc11ce60c892128e6f20dc3c1473386a61ba431981ea8e4f1bf48854721832204ba383c63704a11c0e37e910c8dd718dc2234477804e0f2a20fc57b0b021ba220bc1950aee06c2204c46f0aee45a2203c7ff0f45100e0c4920c87fb15245e64161850605841fe43f1a4e60fc21fec0e724c20aa21f8c6411b510d7e3d287c885070b8c0b0c0310da209cc1a2832f01760a7205bc8530e9d00de8f7820722c900c6141803100f60024368818f02c200648a08ddb1bae01dc0c7921b02de058c91d8e690012374c6e492b31b8a371c12f8055031200dc1af80870e4e21543998707016e377422d91291bbd0d7e004822304524b446e84283850600c4734807b0cfa1b440c78161004a4b94167834f25f10a0e018807b0da2063c0b0802505060b9e368930285071b44018807b031e058400c80eb1cd219f41698009050601946eb42838da201ec0c781610032486c0b7923b0282019c734828305510b8e0048dd4850703ac1a78065083e002437086df1b9e376c6e48dd1056a101430882831bc60b9c22642838506300a041c05500ae3852018c0312632020c952933e81070b8c01880831cfe00246eb80e5263239ac74e86e10dbe0acc0328e4b04a2010401f9271008a08947038df507e23a6a041c0091bae039498c86df01050b8e171833981ca0acc032804105590b8e1fe82e505c600c4368833915da00249a1912c867300246e98de30672))) (q (ReplayFast.packedGroup 6 0x30c060905706660c4c06280c300fa194483149038542240a82bc94f0c1a183c43e888d12020bf429886990d164c1445949498d164a0249fd0fb0de52426189906292070c4c950488da67e06ac03f807d111a150449f895b12d6081c202905691e71f8425c488d83562524484869900f201ec0bf81091119235629788b2911b38dc4ad460f8c1a21f446a88f30c1e0bf4345933f111a1484879884710161894449460f90fa23cc481860f0a5214844a3460f85fa1a2c03f80790c1e20242b8847521ea211c405861d0c624cec97cc5410899240e43e88f31203031406180c100fa0ccc328831320c6224a479c2fd0d164be4441933f120614a442b87e1101214a403f80790ae223cc2a08901120e12949af84b891e714a403c807b02fe042499a890691ab235430648f19016237e423879691ab14b417e868b11aa202c42390f5113d235631288cc8c1f0bf4345884f10ae43d497c460d90fa23549a788e311be21fc29882ff05421a64345807f00fa468c423880b26ba20fc479860d0c1e415a46fc699035623c49ae852900fe01e403d91a3108e213c3ed8809097612e4084857102fe150446f935f885210747b8534f91aa21f4973934f0a7e14dc811534f91da01ec43b934f10fe05147da812311ce13ac811534f80f201ec7f7487d85b6234c43e934f11354d7625288eca6b71b6c3d092c8a69f0d3c9a7531b80f201f431a931aa69f01e403e8253049e187431a81d5119a231444f85890be61a6488953418dce094a43ec87d11454cfe03c807b1fef14fc7f7c11902fd385605c8e14865b1a2c189832c916739dc384487da5ce0b6c469834710fa22cc10388cc9167030c01081fb00fa01ec7d98fef1fee0ad444f487d916621f40a288ba9ecb08b41128f64a047030405c81b09e9f3d3c11490229d5716242d148bf8186030403f8333006122ce0d582fd00fe01e403d9341267e15040bf834706a6042408c80310dd2187445988bf0a523aaa9a0c2fd0d1618c49a093438e1238a47584eab8d16215c38487e11d554a0694090f2a68301e403d851f0a5e14ac0bf811912914cfe17e868b00f201ec480893f21e638a499d87090a3e14a40bf811912694cee3128942a67310143095337880a145299ac4a50975468635291a0a32314c435281230216135c8c884baa667007c00b811c9c631e3438886609bbf01f403d82ef1c62377a995c8210f3920d641a878ca64b1e3440a85a0a647208430a531f84a64c7606180b905394c6e0f28254a62b3a8430a531190ca1bca950c2fd25414c363c687110cc94c1630f862b11e54c0e313861f12e11c5634c8714a327464c43547158576468c38a8850a5f705146ef82eaa5f3189448552f5893a1132979c5470a2d4bc6017805f26262102977c71309754b9e00f80c1025d3ace7598708a5c7451c25c46b98d161ae2970c277039a07f296fc27123994b7659a8b1f06fa2c3a96dc6250c8e202c43492b6a543189410387f925420ba296cc1d10d114b4e34481d105f14b360ae92cb900615aa962c07504b636fa961c5770ac1389e1b08e26a58303ac1a78294a57b09a40c6926ea57706f40eb52b78d361bca95ac0eb2567064c06652b181d6065406652af88e20f3a956c46309310866137823d03920862955c027246e43c408e52a78c4e47ca952c5f30b524a8e88886b6a5370c0419e52958b12169a949c0511bfd4a36211841d1e5549ce93982dca50f1a2c942d0f506024a02941c3010512448293cc66324ef1c4442652758fba2092939c19309e606da938c7170a2d49b607680df1e5d49ae0178423011149a6114808725f64c22932c5df0405496e0c180f9029149561398330a4a74c4c043524d9012215a921c07d04f20332920c055274548f611481c1261148ee028802aa46f165491ac6af0d1148c614986370122094a913c5c30c6618d4051521b832e040409b517188d245c2909c19905e209e4194520f8c2a482e1839209840a0bca903c7f510de1fcc410863f0c26481633886f0853f13ac27883ac852f0a7c05e8296a0c7081c31f9062a40705ec374424d849a05e415651fd86360bca324c5510c921bc28fdc31321ea43f437a51f5a1f61bc28d8c54923612926524830318b546c636c91b0a3e7161c2d151ef894612ea8f6c6410de51ef62e687bd101d476e25191daa3d31b5c36985872405478e2b591df901221ba8edd2d709761f7443551d18df61ba28e0c5371ce5056607e8158a37318fc3795189860e4b5a8c2c279066144b617d912ca2f3038c24d517186d20f2a8b4c5a122cb204c41243b5a28e13021d5c3ab003a0ed28a8c78d0e22199a8a5c0e3013d012e025843922930d8c1d651478fc2215a89fc6f90dd144ee2a391358a4215aa743c6211d0d44ce3ed88110b4219dc25c451d8a9e14727edc61f1fb544b618582eca253079415651278746134230bc6250ff2206430b51098d620b3a87bc78d10421862872c3a30b853f6e31f86169f730c1c17a4fb790321f2a7b4c7db0a923afe40185689d77164c0154eb98a8e146275bc7e11d6b213c8d14eb38fba12ea758c69323453ab613c832e9d5738a425d8673234510b6240862908593aa608b84d09d4b164c2c8802a9d4714b47414ea190321fe2738c5231ce13a76978833c9d37075474ac119055908e614482389d1b072410d4e8780ee) (q (ReplayFast.packedGroup 6 0x394aa0ac621282946fe17f91bea78f00e49e348238c7e208a9b4c18726d13fde3108ff6a40f187c90352bb80664aea6f8c0d51be14ab607792aca56b09cc95a519189464642961c19525851476254851c9d73148475c4e3381be38ca70fc0d51c3d15b6290856ca7e711549f9419b8336056a9cfc541273d50be0c88130a52b188494a542d8c3e37aa953c5e7254d499613f9264a8570c348d6514f8a5247ba420c0d110810026004914ea4c701cc03b9262a8531b440af8027243203249ce8199006122fe36888bea84f19dc28d542588de1374736542380ee255c87489628e271c4c87c542184e20802a0fc1c703fd507631385a0a8373a148d15273868e49ca9aec1c126b9292652482fb05fe2962a0cc2fb05fe296aa07c523281d505e85490b50c22416aa0ac3812529504e30f86290c4e354aa08c62b1791503e298852f14f150062fa9400a81b1ac435783cc9b7317d42f785f91b71502e320863f1a4d502658e94078bda2c62a02c2f9047a212aa01cb17280317e45af53ff87020dfc5864d298bce17d42f98d28a7fb34942f68d20a4a700bc92953fb839207aa086c0d508b204328dfc527237d4fe63448bfd27ef165c01551f58d2647d29fac3611bd14fce1ad841d08154fc62e9936e91f7073447d525381a2494c02e538581ca4e12326c46b0abd192e32580cb0c991ef62c392a70c821ef20edc1bd03e2076c9f7c7650ed54fb603980f90306487a9f5c1b11ce606ba9f4c06d22be02fc00e83c8a7cf18b42d047678c5a444a0ecc7290ece07629f2c53d09a14f8e0b8809ca7c3148c25284b8a7bf1bc487e91a28e1f1c3c3cb524da49a15c2962d3090ef64b129eec2b124254f6e1a28330a7b320243d753d78d020b4a9eac4f90c154f4e14493d186020d0a75ac69709aa1fac75a53cf8b7a4f3634384d0a7971424283853d095613429e4c79724ee19829e3c23301154f162c785bca78706f40f853c1840e43b29dfc6410b954ef63898796a483190418692b68007035c12e87c124821c64001805ca777070408f527b84c649ea8ded1bd0f2d4de69bc87709d933c342128ec8a76f148c99a51f58d6e47d442253b58cf621129d8c5890c42168a9d7c58f0b7d4eb630586090b1e170a9d4c5870b414e9633c867509a9449e255853d224d4e8e34986f0a73f18dc04c8450a7370c2c8dd470b8a7e1c2a9ccc7db10064e5e294856aa72b0e1c3db871aa727148494553918d560b6443f41efa68a1c640f787c0a71f07dc908812aa71b0cec9c5c7b110e14e1e9c3918ca713079415353878fca20029c2c3ff00d94e0612e811ea35746ac19e4dd38d0e074a3eac1bd04d607ca06ec4891ba61f5201fc03f01b94dfe22a841d08160e149bdc7b90f894dc68ab83caa6df11c41e5536d819202fc0db526986c6105242ad1c503f51d5e17282290eae0524001800f24d11d5e3ab87550ef61cac42a8005010d4da6288814ea4d3096c9345367830603e4095536580aa062c6df5363868e0bca9afc3710d114d7613181f6a69f062409540dd81ba01a299dce9d0f2d4b9e3ee87aaa5031e344108612a3b720843f9516982620b4a8a4c1fd004203323f6c7ed02d5445e36886e8a1e71a5435b50578956415635886889fef0dfc7fac5890b413fbe0c992429047187c2a38fef0cee19cc41186129fdf151c30f92071e753ed629491da8f9b0c143e64fb38b1e3ed27c9c5bf0b7a01448a447cd8c620214217c78d0f9a10ba7c7c6270c7e16248b486129e8b044c1564f3b8a42151c28a4e458c7e4a542c4880f1032184a6f5c63d0b1a184a6efc6370132094a4b6c38f074200aa4b2c30d2535254e1ab82850cc524de302887e920340d481e8611208920ce409883291db17b446448e7914621f406180c106660314061889f06262334328863f2135238e353887f8df61b3a117c22f114521e6722806090ef1f9426b422fa5ce227c48081ab045e13cc43c88e710fe01fc00f801700f613e408e88e310ee128c085812323223e3c7c9851111d921e643e81ab0186030403e88791126081c199831320a921e643e84f325ce254c0a2807b00f23d14042807d09f213f42bd857f12ca250c49b8879040e048c7d9496580fe01e401180171bd611224a9c87d0626254c103896492a7030c060807d06664152484c531021647ba117c89f045e031406180c100fa23d41998651121225ca480c22f120221f444f82a112a625b44b388f500f201ec6ef8ff71129377e4a2807900f602140a28f4492db25b44b989670a4223d431282070a7a259c17e807900f6377c0a28fef1129254e117890111ea25b444f8f3b12a53ed62fe85bc9e7f1a8c2c691169e7725cc481c5290d1e240a4adc1090975242e4b5854712c9241e23f866092031bec43e80c3018202e4199829906ad22364468f3f083a3cea446c423084a3f82441c313212d183e0918fd08c1b49342b5422f90fa1834307888d045e220c483814500fa01ec7fa8207121508be97388bf10fa1834307888d20ae2404879822f2382256a117c68b018601e403e802100f6149c0a282a105fa3fd47a28fb5045e1b6c3d082eb056a07ec7f850f38c1a183c973887d111a240415082fd0d1601e403d861d21e6149c0a286db1bbe3d147da87a104520bac80082b507ca3fc2879c60f20ae0314011895b09d613dc1e450578c1a) (ReplayFast.packedGroup 6 0x37c0db54b7a96e113a6f9d5671a9a2f8c6cf8ce1051237caad8c63f274556be2028822aacf187cab34e9180aa3a42ad6c58d0c8e483c95b55ab8c3e18ac5ee55738c3e55caad4d5a90c4618945de55a997da18c46ad55a78ce60c1c30a910329f70814a7d55a58a9252e49d155a3851233328c0c6930c8217b48c055a197ba18c46a3559f8a923332aced57b060e55fe9c686f2aaf3164c2c79370a22b18fc20291152aee184c10283070cee0bdc0a09106984318fc61084052afe55e434f9581199d308665b94991841566e42585c49d4310142928ea10f1a1fe4102882121f60bcc1839576ab3318fc423884523fe43ec7ed850b2745565e2a793a2ab2b49e43cb5593860e55eaac8c6410bda1982ac7c1f92b1b178cac5c47107915626319948eab0f18cca855585a9320c349c64fe989023fa2ac1c54923e956062a786f0aaff30f431f8fdb2aee184c10283070cee0bdcabec1410a3555e67ed9577040a0c1ca7d9578a97b12a4a5e557b8d5645a617982f511f6054c0aa9168aaf30c3461e851d186955de31f86130ce21bca3c0c2890f021eac416820505e60c1c19f557590161ea41a155738c562fb2ab2cd6d2aca35eaab8c5290a4235b2a78d1fd063653c2ab7c549238555b6296852b14f955ae3f887e9231955a61b18412aacf18a43158bbaaacb151ca3c55638fd21fc2ab0c62b0c4e2f9aaafc0470135557629585211a8d556e29685211535462687d9188aab31b4482b54af8a8e52ba6a1c52b0a42350aaabc30d25ad5556622830d19b9554e35785970d1155462a785471b1d553eaa78da10a4e2a92aa7c5210a5a2a72aa6c5472a79552e47d82f2aa930c04926554785f20bd413c821aaa8b311c2908c3eaa8714842958cb4aa8314845074a5f94ba148452f553f8a9e3622a9ec7ef234554ee1b984d0aa73013c1d74ce399c614b453355378d164d0aa9ac21704a954ce2688373252954c63568688a9f31884a7c552f864a0bcaa96d52d14fe14ac552552d8a6614b46a75529aa5214ac2968a7aaa5714cc50855299a9614cc54f552780a2013426851bba37654960a08fb8aa470c348904deb8c8e37aca90d201256d547e36886ab0d1130a66148521185554762548bbeaa3745f43cb52a38c424a8c7fa55079bd64804a8355198c5e202aa8bc37f1fea23ce4798816aa2b12942518d86811f1504047551387020dfc67c55118a4614a46cf550f8c5a54361c092e2aa171b4488e550980a20ec2a83c6470d361bc2a82c4a525c5540e1c09132aa031a4c18088b2a9ff0c0442b54fd8a4614bc2948d40a9f7050417b54f98c4a2e6a73ac2051ce9534ea69881685b347f418d86ab05b253c2a7bc5490de13a1674286128bd3161c34a85e89d7717142df83a71d7553d69c69498a9e71abc168545f8a92517a971c68f25c553c647d82cca9df09ec17954eda4161bcaa74cbb1178e188ca7454eb8092028a9afc36f26bd53a63c688211bd5538631094e0a9cf204ca0a54e586360bd2a71d4e30c5e18b45dd54e397ce18c46a954e18c4a188c5dc54df894212eaa6ec0490139536e54385331a6953661868c2aa9af0c3419e54d5850a0942a69c7e109814e660408256a29f15249cc914ea9a31b4491b54cf8a921832612cc2510e1533619382f2a9970bcc0cc815aa993162431094c7a2aa168a940c5890c424a02a62c36f020a455c9ce54c3869e019417154c1817e4e72a5fc14514dd52f62a78514a9771a742a7928aa973477c2b454b7a73a118422854b581920cc2a59c54f1b1952c6013939ca95f15246c04ea98a7a0e9475454ad904a204c7fa4e9d861a3a72177d19b05dd52ae34b88b2a95309bc11054a7804a009c11080cb2739524e06380c92925529613c8199065d528e0ae8ebea90b189ca4254a18f2e43cc2fc8b4d291e2c4aa4fc4910199527618386f4a93712c40154e758c4239d2a4cc69f061a1bcaa13c371273943de3f088168cd743dc335866d0c32476c28d50f78ff243dc8cb9426a92f4464738549583a207242df549384425246014939ca8371a54a0d942c9cff1a4c73f9472a89b17b4a3c944d10d543ce2f690f2a91f0e647d9548d8c8217b48e5548b859e52260cb810102b5521e076849ca90b17cc4785275a4ea12eaa41c373097d52060a082f4a78b17ec9e25147a28e12faa3fc483249951f68ff947b90621982a3cc69b0c821bc2a3bc6411af551d60918fd4a8e7129479d5471805651be2598688a8db12947389199a33212e26c5c54f1b1551ae2a79096a8d3042c71b54679d6e1302149c29304ad519606381b6893f127c3cb461b8b1a191c30d54638c7e17cc8fa4827904e209430c54618a9215aaa2fd2d728bb477c9cb545b8bfe178aa2cc3990b85515e31f91caa8ab0144228545387361142a28c82110da1bca74ece9d21e9513e1d381e783ce170aa26ce290f2d512e32092b6a893063c06654478c4e1b6aa22c589288545968b285a29d433f6c30f8ea0a8871a4c889544184de0a72a1fd22504ad50f642386b6a86b1a34a1a543b8bea3fdaa1cc1cd04ee0882a1bc63f065950d6310858921ed50ce3138dba81bb036406e475784be1d5a3e6c5330f9947ee34f91fa8e7b061439e543188da4e723dec5e70f794efe34d93bea6ff03940364e458c4239127b2c35b26fd3d3e7b28f4ea57b015c95e4e5388e2))))) (q (q (q (ReplayFast.packedGroup 6 0x18cca4788612b5618cca508847108a47fc87d95ad16992186319948f073215042a38cf72822208c200844708ea460459b43a785b257241d38b4f19ee2ce21d3d5c929fa0b64ab38f690c7e2cc4acd869321e65694b1095cd0da22cf45a695d51d6e575a16cc47d2b920e9c4308db51b3e35cc300868f13f234045f182d905b613d462482a70ab23634425854f0246486c7e84be397c633841808df3060e0c3417995d1189121861d3847d10c20e6431994c516c921861d388611b56151cae48d7d1ab655c42408cf31d7d2186ae4957108fa46d46b68bdd2b42351c34784812a92336c16d84f5055236140848549236221828dad5c9236a2ce21d3c3a716920e9c23e9495073218cca628b50a92b0e9ca4a8b50abaf1ab434484a1096612c425d911f2b7f0424156530d85120c04986549588fa5724a7e8b312a025254acdc481164552563478abf0c7e56849658665106220bc405854909ea5872965c28916010e9e23e92cb2b7e0e9c5ac863307321804acd85bd00f61644a4a55bfa5962d64ae48b332a0256fc59255d191f61aac16b82ccab7f1a3caed95659d4253a6560830116054b2e23e94e925960e9cac386fb2ae618cc1cc85410a8e208c31f8401105e111c23a86610bca566caeb85bca5975724ab291b525955596a74950185b60a9c154816f109553a623e8f690732561c31986ff298b1804acd85bd0b8a01ec0aa8591223d4b2ead78d349ed357248da8f6888d711ac9d051b58a8e148467992caa23712c434450c98c7e565223ec47d2b921422845d52525e5340631995df02aa5884ae695d50b7a16fc1c9911e99ef151c29486931cee1fc443591bb25e533ce25287db02ba12e425d92f306e604240a095ec995f1a2ca804835a3fe1b2687d95ac88fb56fc23e86fb0da20b6c15382a9109616dc0bb86e88d7b0a2441a447dab7e1b44b10847d0a82561c31986c90d7a0a9c15485af03c216e442581750d125314227447dab7e17ec32595c908fa32bc6b9863f1a0132be23e95bf2ace5724a7e85e50d1e32bc6898bd719ae3504180847f2ba132be23e8b5708fa1a3c657863f164a11f4ae49603028253f4b1095bf0bf6192c88d840506f6588c20983ad219132beab38d1d195e33cc5d483011d4111f6adf84952b920a5c2fd864b19ee46d46608cff1a5a583c6b6847d0c7e422a8dacb391ed356bc58f4cf7ab92580c0a094fd2b7e17ec2f2868f19ee559ca74956499ef5724adf85e50bf653f4b01814119ee3da465a830117693da6ae495bf0bca17eca7e960302821a3c67b91b502aa5884ae6837b08fa3da4b0e9623223e1b3415351b59a2e2e9c656830129d133deab384a519ee589497987f10fe61fd43ee871110de12ec8da95e499ef33dc979560385ea212c15382d72bc133deab387f30fea2084388886f2c0656b4ad78cf6ac072eb4b018cb2ab7f56fc2a083a70c664bd4b038393292b18cca4a82f902aa447c75d56278a9e574e8cb8516ab7f5724adf8500a2371a3c20d95db094a446c1bd946d25c61014670830117c5446e68e8caf1a162ea42a78301223556feb1095c92ba60554ae695d72c460eb4adf56238962588ab12c5472c31588e36886a92bae1a22b10c1152c3f07a41564f699ed245dab0ecccd06022f32b0dc6cf0d521402b0cc37b08fa585e8d393e0ac2b1fc43ee93e0ac271524a3c55e59656584c24195e4ac2733c460996118a8e57d2b07c2891781583625485452319582e1bd92e2aba7574caa3884b003600a41d685c0ac1318fca4c5607874e18ccaea85bcac0b23ecb00c2bd05e55596ab8880b10ae20c443487f52aca4bcc6d48cdb1a2e2f742f79602abc3064c8c254e9aace215c3fa94e92bc25812a74d60129d22ec42028bc0a30b0be48c282f4ac0b14a49798abeac070a2487786630906502aaf0c5290ff2206442b87f52bc24bcc5a656018ff2206440588312bc218fc66395ff8512198aafec3a10b8134be69791151ad157ee20888709a03125414b8bc31a5e3404907847f211557e6560920f85122c0a417c831105e47fc87d86f10dee19c490755f7906220bc8ff90fb1fb6482cabb55f58c7e1a7c378532190164c82430c52910c157ce1bd9176a4ef18fc1449594a1e7564493b90f2abe3163c2e055e1a5b6191c2c6920ea9fb53f4af055ef85120d0a8bed17d234557b6ae9884b2a8e170c00d86e72bd157ae2529102abd305fc06f809eabcf129488355e58c7e1982af1c01b00520eb2af0d5e10a56148469655e19a5e14946b455dfaba6212c2df55dd8b1e48d273fc4051cfd5686ad086230c4a2ed2979c4a525e5576eaed86230c4a2edaaedcd4d0c622f8aa08c61f28214ed634586950b1a4ed487955d98d3e1bca1d3c5410c66007404a83a7296d4ef69de84bcabaf01ecaeac5930b2256e2ae9c5932a8d57461449150a5eb01e403f80b9018a4bd2ae7c4a325c551b6291946ca92b5254adc55cd80f60084aa354a38a42528a201c269056a04e406b8402ab97539418d815302620b2aae4d5c107520e5429f81191c9a0ab40f095b8a9474c3c2a294a2ab8f163431e8614ab8b1a2c45955c3895a12bc88f55c1823257028cad19521e9570629f84d11c9a12b4257911f055956fe88f85c0ab7b56cc0c982f4ab7701ec03e82f6ab7300acadbc1552a8d393603d8e4cab6b164c0e955b382fe) (q (ReplayFast.packedGroup 6 0x333c4e195a5241e048c3f34be799ae39d465b4bb98a7e0464ade49d98c4226fe31f82308fcf1b347e3403daa0200f23b4d1e30de91b4e90d8133004a551a332c123156108c6aea92010ded00f616c803d04621b4c3b4949521d21f9c2778c330d1e19923f3d49509de26fa3b4d5490ed20c045dc95af17cd1da667295af19711b4e16c803d292a08c46a186d30ab243a48b294af13b21da4347866d184627ec6c88d770fce04648c682a905ae313a611c66d0da21014a838f3b1d5e1fd4209836f06e221bc344951f28561a9c62649d99a76276425487e7231a1834611868f05ae259469851659b0252bc4f9860d0ad61a3c33688051ad61fa408c918d05520b5c61f46d38da61da6118803d05b21da4874cce5197256bc66c4dcd8a424b348744c338a8e2dde290860c92cb0464154483b82124baa3f5c3011b9a25923f3c69d0a8e1f9c3f5815d10de4c3ca9286f48adb04c405482d084631a3416c803d292a08c43b484ef29fa30cc8b28abb10762eec2408381240a15b241dc823080a2ae23b4c2d9007a52543b485210a8e54cc8c48bbb17a6120441d8b76a313151c290863f104610145d98c298d3a577a3b4c769176a14ac6144769aa6614acaae96070ed234da8c0c481249908c6aa1918909de2c042a38afd046232ec8c083812c2d48168d293e0a313550cacf95e50462334c8c095ed107715a40a0880123120bd2118c823080a2bea01ec23105b215042d3803d09de573c58289bf0cca151c9c647858a8e1a3c405878510d24812332cbc51aee0a2431f883b0cca120c27a8d02937f573c5ec8d6b06021a3c4df5397906221a433183370ded49d62a385890c7e1bdcad386f0846308c416c85410b4e00f42778c330a42151c93a8abb271b4e5c40187db02ba4edc979930d82120504ade52758a42459634695329ecb07541534c33957e1a341808b310a5226fa3c2c5470a42202c3fc8869232e206437b92f30c2a0c1ca7d4231956a2c2416c85a7007a13bc580854715fa1484346863f0f0a202c3fc8869232e422c37b42278b12198c113823122ca57523c2c63f05b215042d3803d09de2c042a38afd0a421aa427a8785028257acad295c88f0b56f417c92d30212081425092752ba908ee200828906021a3436d878504760204416878d102a4a5430883732b364c324dfc80b0f5257ba2d3c61f2ac100f601e82d92bae0504a5785a7137e148461995330cd219b488187f510de50ac37886f50c7e0c1cabd8c4e937f52bc5ec8da51b021da618082890c7e1a74afd86f08b4f52bc66895ed19b10cfe1b985a6807b575c0a08769137e0ff461986d90a5214845e68bdd0d3a162431f833f0de221a4437881123fe2024309856f0906197c7fa85a3007a3d92619c3fd18522ddc5e9863f186621a4437815d10124bcc2b68bbf090613ec5d24c33a8561bdcac98b7096ef1a7498787f510de50ac96b86f1060e18fcabd8b7698530ff45e695e117b926fe1fe8b952bda2e5a3b4c68d2bae05540a082d9137e54cc29083010512581c3b48d850c7e0cfc34f8c332af60c1c9c686f68ed3581c34e8768867f148431f86f110da21c438887b10cca120c19f8307061a55ec61484fb182d1da6144852106025854ab884fb0ed2345ab0ac3010c7e1bc443887b12bdd581e14485210a92159c6c2863f0cca20ee41d96038f624f4aa99c28929c30c04aba49bf937e148458049bfab3e1a344df880b0ff221a48cb95332bda440c669867329c154ce6668cdb0d3a538631f86f0937f567c2a086d12bca57b466985890c7e26fc35582d729c20aa408c8cbe937f18fcacf8c072bea21a4408815d23fe4bcc88195d5137e128411581192a6557b634e84a9261e1fc43fa87e910de4b5c37883070c7e55ec607918d13895796acf8ccd19b6578634e863f2bbf478c37847698bea120c3b44c298a5230a21fec54707f9567e2a3959ea11f18fc144908ea8a35144aea55d7abae4b4caedc84b0d8a0a9aaebc5412b7a551c0148025023212d2aeac5890c294b4e36892d32a8d45568aa8ff4aba3578417a55cf8a5214846b555c98fe21fcc40987111d5608c433147698ed2199a406c74d101956962fa8af8ab4317d4587559b88ea1122991c78d0b124c8a4dfc9bf198155aeab184d6aa9333641808bd8a93f122ca4f54ff9ce2539e8ed8612a9c3129488187f31042184c20084a52206057440187f10fba12dc2a094e1097615a41b9810908ea1124156809503d6454c01484b4a9c712fc87b8ff4a9c35854af554c5a9ce1c22a36c109098139d6202838127c251b43ef8141104239d417c54a18702573aa4ad4e129c526fe60289bf197e523e254948ea70f1b44aa382f9004a4e1aa47c5452ad64c3aa41ce4907a105de368810f02ee551c17c9387805212d496c51c98d1a53228dad0f70b5146c697384c0a303120465d511583260cc287fc62529fd43ce87f91a29ed31f844278eb09d7f1c443d64eb78d1e14a44784e818d2e3a026f9c523094a0ab42e1810929053406258911e97c7040c09948618d1e552223ed3870ad10e9e1448afc85b32184319847d291e0e9c16c8b570c3e2f8a679c40123912f8e3498e77104a21acad68b5490c30e9c5a483a716ae0b6434983a72bb639dc3f8882510d6445459243a7874e18cc23e948f05b257244308b4f0a8e33dca268d7a90c3) (ReplayFast.packedGroup 6 0x2f6418686d2a50b4cd46c08cd125da30da459d2f304560b6445986d90a52331474e8c2c91670b6411592f3116618944dfcbc519ee2f62459c2d904564bcc345938d27ee1a648d188b3250a2114aa489bf17894fde6168cf7187d4e366628cf719b14cd634594aaa61b55247408cd106022f42979c22b007a0b645af52ed8a8e1a7ca15830d10d24a2c0ae866d22054bae35692cd8d124b162ca93f6a4eb21ac3f484d4a31b12a442b94bb0fea0c1ca408516845708ac8c68b56a437554c015518da31a486c08c86210b121a4c15681d50be6444a90dc22b16ae4634115921b16662b042918eaaa43708ac5a44bcf8a9e2f3a907c523094a48162a78d40a3c70e4426851bb895613442768051075e465601481eaa31b00f41158b58a3131a74091942b09af4bb426b51658d5a4fe287bc4a9211735048d14eab8c7e3aaa6a0c847108a057487d91bb0a2d34be10291ff2ba9339e12f80db23cd21de2948b308fe348dcaa995b88f0b21dc422422b99ce1e143f88cf704562d3a673c2d9023214fc15482ad03aa350467382d51a5e1a4c2d3908b095613441b992a4a117212c0a08e81168a151c74085212116128428b919515a934be34991a3157e211c31788111a5e12ac27684d106e64a542d485f71a2d34be34991a3108a1f944238811169e4a541b98ad713222cf4268854909424632673cd4102320ab44258141055200f416c86d121ee151c29f811903aa0b746738e811a5e2af2888c621199d34be7408521168a18bc6978afea1ef350408c82ad03aa2afc5a7862f0d2617cc6674ce78956339a79dc2a9007a0b726a0c119055a0aa401e8d4105aa43dc5b285471096050429f82d9211612ac79d508b83aa1b44268837300a24a540f5880f0392454c87d82f30d22527279dc03d13362b84a478b469d6f4a54202880f232e14626a0d0f7007a04641568b65007a212c0a081d50a7e151c2908fc516162b24697c68d060243fc38487f51026145c94a84a12a752f9e2548be699cf134435880511bb5337666a830117a932be66e830117bd08ae67b86930c4217cc75b8ccf0d6e211c8ff8abf0c4208ac6a047f18f0a1fc45e18caf1ada55c461785470fde43d2657cd2f0f0a17cc34986b7108a43ec42391ff02ba49d459847f18f0a1fc4697869315fa32bcaa68bc08fe31484598478585b200f43f88d791b621e146738da70a8e14a46dd8bc318a226fc3ec93b702120ab4425814125e61fd443795f48f0b35e46dd8be90c4a14a41808da70c7e1e123f8c03d0fe22d625e1c56d17851fc601e87f116c926fe2a3852921f6465c84591ac8fe300f479d90f70fe2212c0a0852925e6151c96647f18a520ab408489bf02824bcc3f887dd276d26fe2a38fc505ea0be41838205137d43de01e8b50a1d312c42ca9530a11f0e04a6994149f9312c491b4fc58c5e18845f64bc3a3fa0c6c16a88fb17861ac4ae54f3b807a2cea755c5f3044d34e61c08d3910761302113c62f0d1a089c40587f9299220c440c8663044a5752113c227106220448ff8eab04565752757d4ad2ba935fe0e08d5f84b64b1269cc68d298934be31786211791333e35b91111d55313635b8847186720443ed8eab107612ea5f3c6a502462f9a615c2dd05512f9e2a28be698470b741534c21a1ee50525f3d56b0a2d2ea616b896482ef0c3431f94f4807b05dc01e87fb85b22d4a0bbc177007a2d5a0bbcba902ee1884346803d09de54043fd8bd72aca2eda3fdd4fd0c421a34a7487f90f1a1c2487d9197103220543ee87fb05ae0a9c15481d502124a5427a8c23266a34ba3fdd4e90ff618843468ea116491feea7e86210d1a335c3f58c3c8aaf1cd43fd85569787552c1664bb98c421a3411d9280975305dc01e84ef2a0253a45dc8bd71786148c25289d909ea2ea25dccb4909de15045f382d7054e07545dc852316652f9e5f385230c7e330c61582892b092f9e310868d16064a0c1868ad897731a343108b03047618fc94049d98c42270e2fa95168fcf18e488b4177aa0205da369c69d0952153c93886f48adb0094adb41778c421a3401e86d30ada14fc3f38c3313b21aac16b8177055115b6369803d0ada2ee408c814105520ab416b81d51606270c5eb8bb716e62f3c202854f0a3a1c5ca1549c39692270c18086210d1a43fc3c687f5102a4a541b984d10942441c5f385168adb1b4c01e82d9186615b46104c3397ae2edc73a8bc2984300f436987e70c421a344ec4be78a9e34e24ecd4fd06021fe440c90fb21fe1fd49418c211abd1f9e5f38cc28da700f43698bb9023205540a982a902620b5c3f346d38a8200f461989d9189a1b4c0a08bd717862dcc5e7863f29321294291854f24e1276616c856d8d5655ec16b8327270e0a9c1548155009a15b2369c03d0a8230cc3698c4d02a6333c17982051d5e27646af852329b1357e1868c3c93b327646bf8c3d13e2048c14482971f8927662918d5f0a9e2762757c3010c421a343c688211a8318fcaea4ccf8ab20c1c198828104e6333c6a085231abe153c8474d419afe30f44f892cb024618fc7e44ccf8c4232e63469282989b576c9c34c3399ae333c6618523094a1a742a7863f0de221a43ed815d23de4c3428b4c239a820df468949c3964a14945a447e782320ab40ea82a909f60a5c56087e7060218843c088131d5617d458a47e79816))) (q (ReplayFast.packedGroup 6 0x13e416e47e78a9e1f9a459c4a31679005607b80148ff7148c2978d468fe3149458f450b8d5e178a00ac5a7002a142c3f88523169e18fc2f991cb0f2e0c1c4238d2f05e51fc6459803d0be61fec3f88bdd094a1e5c4238d412266153c1bf8bd309e22eb23fdc5f30d1a1fea459c03d0be622cc66d8797094a211c6a091330a9e0dfc66984f1196522ce7558b970d2612942f98c4c8fa712942518ccc8a172ce42c488b30fa62f042f994630c7e1e5c2858e848fa71f4c2f992768fa733043e985f30d2618fc3cb8ccf0cc60894acc48b38d1a3aac5c985f30ff718fc4789457066e56523f8c3010d1a52123f3c4a9231515561c089be847718f42e54015807a14ec3688015292a155411d87e717da36ac25287f117861fea3f3c03d002a15545e1823b0fce52544598e75165922ce3468caf1a921c243ee8d38847700542aa803d292a14ec3688bcb1afa34d411d87f18dfa1fc211dcccb060235bc3468ea0802b005416c80f7047517c6408947a84773f1401e8b3b04762fb46758dab0602148ca82837f09e234aa11dcb3b15923f14346803d0a7617c43588b0b16a2148c25290ff0fc21fd425d88b3021205041568e7103aa08ea2f8cfc50d1a00f429d8b0b0be2148c25290ff0fc21fd425d8109055a07544258141047639c22f8c3012aaa311434f85f0905f1a7c18685f085b313cc01e4015807a0054a4a855505b21f9e37e853b0fcd1fc631c86e885b30b645e187f10ada1a344178e750ff62fb2417cbbd1a7e32f4180882e8fe332bc3f842d98d1a359c5e58ccb06022f0c16c8d6e8aab00f429d86d10c7244fa00ac01501ee1552475d5d30ff123a634e84d70de115567e2868d0aaa35f45f68d9919d60c046d5882f8a460b622aacfc5007a14ec59d8b510ada148c31f85550d3a23a22aacbd519aa33742aa45f18c7e0a24abf455597724b8c2cf822685471a7434f8c3a802b03dc00a85a70546148c59c803d0b12148c346863f0aaa17d43e98663105e17c45df869d0a9e1bc4434886b107e1fa49d2482f8de60a2465f47d38c7e20bc28595f68de718fc34e854f095249d437845558c7e148c27e8ca919fa2e8c2a78289105e568433142a3802a169c5a7803d054600f427e863f0aaa0dfca1d85f51d5e203c408820521f620c41798663060e1bcc34e95a31799155636c8cad1a122e9c34e82892b0a567460b45358db20c34612949886eb4d243e942a3883615940b185351aba33043d9960f0c7e13f467f85f50cc620c441795f7102215547fa83750815005607b80150b4e0a8c346803d13b2270c34886a709fa23ac5cf8bad17a62fac2fa837f0a9e0b643209133272d23ae252868d11d62f141bf81412a0a12e417a83010fb20c1c925893e93871a344ec84a5270e05045d28bc5175a270c5e94bc5894a1a34475837f2a0a12e418087d92c4e334a475ccb311d634425d2c4fd007927666648bc911d635924e1c54f06fe466428b42a38b4e0a8c00a48eb86020b62151c2a3094a00f44e188eb0d221a9c31f88e913b213f45d249d9892613f468748eb854612944e18589007a14ec9c3814109fa18fca7f81c319562e94180823b044e167ca8242a385461a44353863f11d22efc2498d6291d3153c0e186f1028221a469782f8854700f49c381410c7e070c5df82270bea13f467e41c38d3a153c25492710de1005600a80f7835600f200ac03d0b4e0b7c59889d9056255ec1838b01002a36145ee84a306024b8c1bf84fd1a2d00563468589197223a44758bcd0c7e1a7425186f310d21f6c8ff883f097212ecaea838306f203dc0e182a3002921961868865289527662d3868d160227645ee87eb188527665988ad716021a344ec867309465874186863f2621276601e8bc513b213f45d34bc586024b8c1bf803d09fa2c4a5e1cbc30a46149469a4bc39ade14bc6a449bf86fe33ea4b8cfcd0d9a3f923fdcd7d19d6356c180950c8fe3361ca508d488be31294a8e456d894a12a46b344938bce18f4113448d8926123406642d98a9e4632115d1db220d00f611587fb04560b643f8803d0a42369201ec22b05b21fc44df8da50a7e00f46dd89710da204642b682ad109605047408d910956134427680511a4645946db85f1109e20242a3856a937f0b6401e822b0fe236ec6bb8cf71b491fc611582d90fe2256e2908b4a8fe31fc44ad92f304560b644df811905520ab429f84ab23763aa40f581c926c526fe34994af2a79256e3f88bc325e608ac16c93f712b6151c87a884521f656c24adc2d904562d2a459c84b25a60ab4250895a8fe34bcc11582d90da2573445989bf0db21b542908bd90956350c66c8ea90d263a748d18c3f108e21148ff90fb2b5a1fc46d149bf916626fc255853f05b21b4408c82ad09a201445e29057039607aa5e2c9bf02323cea4dfd2f304560b6494289bf0c4a54da459d2f304560b644598bc50daa14846c086932346211c42291ff21f656b496b8da3060e1abc8b44bd984560b64ae74bc5a5e608ac16c8bc50c4a2f445ec83fd0d2643da5e2cbc50a7e4bcc345822b05b20464ade8141261a4d0a5e2d2f304560b649768625178a2f445ec84a30d260ff484552ed8d164d0c942d38d2a920c0467b8bc491674bcc11582d911661b64aa285211d3a3362459c8b325e608ac16c8119055a212c0a0930d250a53e43128b7517a2) (q (ReplayFast.packedGroup 6 0x590e31985c4ac8314fc268563f8d020b327fec07500e63ff2b1ec34f00254e5601a835b084a4e54b1dc0d100c158e613d8220ac6f118c1e756358d1e14c4405419f833e158ab19c01d00d158c6b188b5f0bce2d8ab18c5f30bda2d6a0ecc039046607640694eb78a4a3adab17c0f9024d1e2e07c814a851f1e2c147562d8d6a182ab15d4290e8558a61ef93f4ac4f00bc02f4bab8c56189c5d5561580325852b12c2a105d5588e0cf8134ac2f01d40398f42ac2b009c1d7513d808a44f2397c7a50e5d583e31a85bcac0f163c2fd85beabf7073413b81faabef0644ad95275820249d2af9c0e5036d57be234836907a157b605495e585aa0134154485b87ea216aaefc66127e60e92378c6430a961bc2aedc0fb0265575e0ce8134abab2e9c17993a706ad574e29895c4ab9f17cc31395cd8d1a1ae433894c6a9af0c0ca6b432d8c8217b419655cb8c7e4e8cafa8c4aab9318fc2f893b0ab7b19048f995a51022254e183883112a554668e595192b2956e68dc9519860e5462adbc53d08a1339e22b818d19cd569e18381ed05990c560c683152b395696a259289254d568e16a82a8ab430bfc40548f18d160bfc29988f0ab3f0b54153559d81b6115c8f355458b12205441095450b4551f6a3e8612a2f301448cc4435886a45e2acdc80310d215a432c86f0a337466c28b501d840a08b480e53238d1a4c8aa8ed51d1d61566617a81010055564e3148b2aa3271a7c8c991acaaf7085401e5245831e01ec0769244aad718dc14b451380a6144aab2c07d00f2093c44d55638bae389a0cdc10103350d361a686e88f7f1f6c3df556181ae0182aaec69d23264b5aaaad38b1d415536295880aaa97128c26a55498cfe0b42977d2ef0d6d0ae6150830905715516a2781d5040a0942aa1c689098a0ab2a9ec52f22ed547642387db22ed54661428356aa2f0e747d94d2f8bbe34ba3dec69b0f792f6604c8bd8874b18841d2544f8c4257529e3c637289d3fd63108ff4a1cb18cc87240d381a64f1a956c3e9255938ce1a38e32a8df18d4a3752ab81f650ba927d1670061112e01492aa83df015c0f7420980aa493a01bc209006d112622586e7089154361eb803500bd541e3469518aa0b15a48ef86f4aa03149438454fb809e45d408e4041808201a2a7cc6970d6d53d629795f2a9d3013c1d64bb98bda2ee28dfc527094a042c25d875f237d4ac613a92b09ab7187c3148d5aa9b3095c12a829104410a4e2a391ac811b023414954c9861655faa62c07900fe113aa56c12d05a1381603d807d0182030c70295baa94316441ca85bc9277148c297893a8eaf034c3ab549d8cfe0b3aa40c4a5097d26a618589a8a8f7457c1714e858a7e3a14015546f8b26077c2df546581fe05fa9fcc0bd28c936860c7910099ab554466a8da0a7ef138472453df8056055417a511b8d62446a6a0c5471a814e960b795d0a3f31dd48fc8744a72f0e8c228538d872a4e1e25684d0a0a31ab4a3750258326378c0db501f80f601f417c501d9ea24094114901e9e9f3d3c8288f5b046640729bcc0b9018206da8ccc07f23314d4e0aa810f02fd4d36186830b16cd4d0e3ba803122d21d4a99acae70a5e2ba2986c0eb036d4bce4ec87c8a5db27641e4429581960a52942c04522bd49d60cb8130a4e30b0417a429b9bc60a6a90bc3012afd0a5605f8294a3f347e490b82290ee137c601d8df0a497072410f51f7868e0bd28edc199220146ee8cb8eb8a3330d8c015518d882616441b185c2a31709e41105169a3ee4de28b2c611041d45469ce8030a1ef0dbc20a50f385a20b340ce81309a03415465e8d00a11718ec8e5450f8f3220fc28782ea9f9b378c04f4fc584fa07f279dc46f079505460a88191020d3abe34588f09d430bec185833c9d0b04440aa95bc99bb3a1488f4c85990a3372742c10f05513a061858bf081eb03d439e4d399a724d4c5664e7585a237e60818688999f333c8554de78b7e16442c982ad1ac7043c0154d5d8066076a6a1ce81169934e6186831315c534be13f81fc9a1f1a4c8794ceb8d264f7a001c057000533766348313182133562a48d86999f42bc3779094999704641574cbd8d6251ba65cc1e504ad32ce04c92f8995f0c2c9a64cad8a92151c59e4cab8d661a22654c04f1c7905f60be86e8980b316c1898c04990b0c341858bfe989b320c2a78c84988714ec89f4c0f81fe1a22151c69305452f662a08e5e97a71b3484f4bc58616512a5dfc47f177d2f0e29294ba977f18a48a84bb98c521ae246ac68b11a92e9e18e8df8974b14ec7394ba38d264a8a5cbc4a50a4623aa4ecc6ad0bc5270e74682f28d4b1a9425484050a4a153c3f395630a2924fe60789c50246334a30cc205080218623c0c0bd01760cc2379c36107990e962c48612802b00f40d5801502320aa437983a50b4e0ab40ea803d09d614ec27b8de70be61e5ca2188471c5216142c48587102216a41b984d10d0212b48b482bd2b1a33a45f583010f011bce49f8014874b0e942c0803c874b1b4401e853b0dd218e400a893f17522d9400a8119055a212c0a9929f02e200f429d86f3074a459c22446f3807a0054275893f17520464156884b16a2054c94f8171055213dc6f385a70a761b4405481eb005207240e582f3060e0b04344958d098611242008deb0de6365a4dfc119185524fe08c82a9007a) (ReplayFast.packedGroup 6 0xfa46f456b98cb23cca9bec45908ba3cbc9be8f2ca6d71164136926ea57f3ca40c48f1b030a3c74080821122cb0bcc8804d2f84ea4afa47bc26722c9193e074806c85ef13741e4421184220bdc9b58f2f01920f5c1ed8f2b1e66389c2e98d2e85ef4dac79782f708ae23da108c2111d850bde9b58f2f2c66193c17b8f2103020ce40c781931d863c74794807304d24ee2b19c0d92d61193e2e3864f1d860fbc06480bb2c660f2a327c5c703020324b5c864f079645c41b08f2d1e5601dc01a8512ad730bdcb5c8f208c9f171c17b8f210302032406383ed1e6615e43278f34ad7309a4b5c457984d615e2b5dd2d904415ae60c98f28ad6f0f9c8b856b581ae5ac619c8ec2ad574eec794563d8bae07f217bc2f71a5f5aac79a42f79a5e071c0e68f230176063c0c98f1d05ee3ca479382e52c7a5ac2b59c3db01b2115c28956b19e463c7c792824f044a2acab57c53709a15ab622f845908ba3cc47978f2d07ce5952b55c1931e520654b4056a987f64cf2b53d5fb00ea3c8ab52c23d05315a8e30b80cd04e65a8632d8f24ad3f11c41e8569d81d63c92b4dc1fb004a04cab4cc6ef1e515a5e72483ca8ac7158c79856959e6a1bbcb49c4dd1e614e3e0c48055056a002c93792a90e0a003c0fb400b801600349c7569180ea07049c0530983ee48449b34dd9837e098c0f94c8f9bb23cd2097c12f1e350a3e12d8225051e323c984568f87ce3cbab46c0ab016a115422b84591e5a3cc479a807f2bde4ac40728f24ad1702ac05a926d01d6115422b84591e4a3cb47988f3501ca57ba91dcbfd24755a261a28f26ad0f0364030568585863c9a9ddc2bd1e4d3a0603a93ba91ef06547984879a2ce3cb22bcc5c900023a0220ccf2f0b8e097400093b908b2115c79a80e51e610006000800d10f103962e3819508de177c2e98f211e66097430b85790832033479780e51d860f6cb428f2d11ee5952b42c07708aa4ee247bc3c108de4b0a2bcc5d31e66177c790825d0b8e09ec79180750382047c2bc88f71e5e1154b2a8f2c8af3065423783c10ac215e432f8f2e8e4306043908101026a3c740c28f29068e1e04939568389d25a063778f30acff17f431a93acaceb0f8c9f854e7838e0a9a9a6c2a705524bc6026811ca51b0c2c5744c87998a0c2c643528189c2136c3444b69a69a2da41898b7a9817302c1898c609f4b4a347d24fa9a5023ea42128f2ea50310a420e8f2ca30310749bd420981e60822887c051076541fe06892f09d0309ac9dc4bfb860641fa4d5c2f903320bca4d4c9a913552586185830d17f5252e294852d1415251e0fe82d292770c347404935a60e2b92493c0e700d9248600d802907612456255953091ab1a5c46a49118a564602476c4810ae1227e319889e91bb215c3b08168918b129408584ba914701fc03c807d00f602147ae8f43080a051448c489f8a7a0e8ca62489b922a243c20289188c2f185c06080b9036e06bc29d8e4d0212046444f889b0be62584974894a9137030405c8617035e06dc29d8e4d0232407c47688a326364c14084889b113e1a2c46289271242237425282fd1d6523b606280c3018201fc03c80230c66450c19791510af9231630b80c1017206dc0d7853b1c9a042408c889b2636227c98282fb0d1622ee36d88af8f623a8244dd01f1136227a451c93b128e149449a489b92224ba448a461791ce567c01088c5002e07ac47388c52b3e075480f889f0d1622ec46688a31136081c47685f905fa22acac488af080a443c292865b0c2d231698d88c50be6227a28ac4050c46539c28a50638d1a4a027cec6372239242e315928291a704e47ce489f913e234a45cc6ab018602e403c807d05ae0a74b3a86ce913f59fcb3c967f113e1aac2f282d712161b3a44fd67f1172227c06080b9035d227e44f88a90186030405c946b203e0a9419488a306120a748319564a8d7030405c81b70a76393245cc0c1018659fc03e807b0bca0cc448586cf0d520bdc06080c50ac6030c19888a9113e228c45d88b9061251aa485c0c50186030405c807900fa01ec37186f90ca20bd42af829d04a602e4061829d1152228c485889aacff17949c888e6acf3030c0609678acfb12a428b567b8c664bd41cc94c491cf407c473507f8a5a4932831c07900fa3d3a485c30b00fa0a24831890b20fd59e680f832eacef13341d856758dc6094a75dc6331d7559ce8b88e3908990cfe2508677067e5902b38c6330b794f3629e83a3279a4392b37c6230a66202a7c7c451089a0dcc2008f8e94bf297c296852719ad079e31a83a903cd59b612a966b81c202720efc59303be4392aadd55b1546149c6cf56698c3e5712b33c3050a5a202ab32c63f2cb5598e31386b8a54b189c952566184ba07caa86c0d92a19597e0e49178a2ab18848aa565d8d5e0b4a4ecc9d90782182ab2dc69f06260bfc9885289a3724a249d854d585f60c24876833b040a5352b2cc3092caf0bec8905545850a5512b2ac4dd0f91594e899943c9bbb006c6ee5651808e028ab27c63503ca4ebab26c6350b7d592e65e802aa56311cc95853a38bde08ea9a2c6df04a24d0a147c28f268945fe2a393a28deb1a5c2a2917e89af1a7426b86f4a6f70d6c206937b070d452e024914aac9345441b18030ac8f0c4c15082e8a66f12a499b56458c7e18523b2c4732571075e3b5876503ad)))) (q (q (ReplayFast.packedGroup 6 0x185c10885c902863cd217bc7871e6a185c19c8ec304221cc4790826b191e4e9c0668f2305ee09cc03a927b1e521c146ea84651e36062415a96ad09d1375619c8ec307b23caca1296ad257a3cc2398c7871e6a09c430b82110e6134be8e281fc991f185c10880cb0e631cc432c8f2e8f0f185c108814384ea050a3a3c26f2d491c7e38f84711e6a5ae439ad6c12c791c7e075821122911c061088786883311d4b5a84188bb33ccc2e98f3488cf3ccc07684672d5115e61b0967488e7126429c849c88cb002c108968302610bdeb5a8f252c663cbc1088f27069e4a7a136d1011e3907d60778d2e833f118c79740a7820a1782005d2671d8607d42e3800b0562067c78d826d004e15e479082b51e523c9c23280a70316060c0908f311e3a11bc1a392131e4607040f992330e32018c1e982f688cb067c78d800b0af23c8479382b51e5211cc0fa85c7056209b4108870108ca4f6c7924465833e3c6c0058f27056a3ca41a381f50e3e17642ee847104da5ad423985c724ce3b0c7408f23033e3c6c00582b51e520ac40138019003e00946f2921328e23c741e4807308c91c7e79a865b1e6607d42ea85cf1e6a009c00c801f004a379432e8f2f28e25af2380c27304f23c9479196b51d0115e60fa800b056200942ef85d725ca3cd4b508f3288e7114c0fa800b0562067c78d80270032007c01282111bca5ab479a92650bba176479082b51e520a0406694712d15080e79492431e4507d6013820307965a3c013820307a207d4b49445b8cba323a0fad633004e080c1e5819f1e36062c22b81f507de3b0a0fac02704060f2c1e983d10966002c158819f1e3609b410883e11e4e3cac01a845b1e420ad40fa8f291e6a144c1a3828100ea0ca408382f11e45116e01281fe8407002c158819f1e36009c01280cb017e114c237846308e2080c7988f2f1e6a3c840c59633056a3ca479381f524e60f320fac3d307de3b0c2bc80ab87da3cca005c19f1e3609b407880270016114c237846908c611c47988f2d1e5e3cd40c580772c664aa426980ab2d7e0f32055c00b08de3cc40cf8f1b08a6062c2318f2f2c6609b42348f2d00ee01546df870d08e23cd42e386591e66175c0fa8f208017002c79780ab24da4cf2005c02701560f24b499633004e02ac1e585c7079212cc269819f1e3609b40788de50316115c954800b0bc23c82055c70122ba1c7c1f78ec301563c842398f2507c20fb422d8f2a89cb558c7994473804a0844239827109c902ae1f78ec30e02457438f87470e1a0f4c1368dc10e6a3c9405584728e6b0f4c136873500c13706ab08735800a07c2390c65d1e691c063808f29003e0f9c1f68f2f1e664ad43294701833e3c6c078934f09a60f9c1f68f2f1e665a3423986538cbe3c92274c00110b111ce0cf8f1b00aa09b4078802709d209c4139826f1e423ca4791818900ea11cc93796331e5e0f9c1e483cb09a6171c9a7921126b913a600f82111b8113969be96c91e6911ce92f8705025637549ae445b9cc63cca199c2b503e1067e13680f1004e040478e80730666067c2398f3504ea0a0413d827f1e4a3ca47918f212d6a0b9402b84e52d8e3cc4a188f2d26d2116c91144e588e63cd40818de51ca111ce19984731e4a09bc1388f231e4213a43b584e50b8e49ea272c33308e63c9408082731e52032c01383d109ca5a02274c1011e3a0ccc2398f2504e63ca41378f2305ca09c479081c1019609b4013927d04261844b6544738666032c0818027004a37942398f210bc20f4409681fe88e75ad42398f3108be5ac40cf81011e3a01cc13683330196084427483d309c63802274d3b90a2615e42e380351e66389c7954473804e11cc22c8f2f09d25af42b1c65b1e6511ceb5a96b1033e040478e807304da0ccc065802709d20f441e485c708cb0f4c9dc419f8666032c0808f1d030e3cc426f819e866721e43808f3508ba007c1088473019a033c2328f292d0a3c8402b81011e3a01cc13680f10ac604b427283331e620b7c0c3922326d1158e3808f3508ba007c1088473019a033c2328f292d0a3c840808f1d04da03c401383d10b8e194c2b1470188e61942329c05700e6061c42c873505621d5471544738ca611cc79181011e3a11bc23484711e623cb479a85110e01194e2328f29042258cc79783391d86035c792834b253d11ce2328f2908e63c9c15f872088e711a40808f1d00e609b422996851e42015c39a875501e20094796822105be4da42378f3088cb040478e80f1004a0c1c232914d0eaa194c239846d1e623cb49b482e52441194e23281031bca394432956cba73a3cb2329c65308c95b1e274969ea29b11940808f1d030a01cc13696851e42015c8a6873508a61dbc18380250ca6171c93d9220a29b007c10880cf2c6603342338f2e88cb007c1088f35229a033cb1980cd1e5e1194b405221ad563c8a8a6cf3502023c740c283072d0a3c8402b826d004e0094b558f2303820b9491082130c223cb48a69680a44301cc136927d2d5a4882b55c2f504415a16b4296aa8bc3176c2f08688ad5700940fd426dad8e096401281fb2d8e5b2c79a826d2d555b2eb638259004a5b262ef81fcad8f0964790826b1e6a1944790826b2d8b11c479a4e2b9c564da2b61c18d0e420afc79456c1ad8237940e79280ad8300a4b4f83cd1e6a5afe1f696b8ad7b) (q (ReplayFast.packedGroup 6 0x40678053246600143e0812103062fe478e8f2305e2378a002c07500e600347918f1d27ba07c2001c00f00060d1c793400380ba3c940078013000600040978f1b24da062c798800f0cbe19742ec845a80070174792812f1e36000406780bf06723b0c02987c124de479400187190e0a0014269806303e60f4c2e383ce802704bc78d8001019e0ce4761807500e602b47918f1d27ba4832007c001019e0ce47618053025e3c6c7948189015649bc382925f0f821c6405f81431e56004c79082b510b20ccc2e3800f269e134c6eb401380260ce476180b500663c7c0e38001017a07ea05ac12f1e363ca40c483391d86014c00080cf01561f0438c81431e5602d4936414380020ce476180e524d902ae009812f1e363ca40558f21056a2272055d6a700273ca400980ab1e4102d619c8ec30002033c05f80b500c102ae000969d015601d4791800124da050c0a3c65f1e65050e0e68001017a58f2055c12f1e36062400080cf06723b0c02987c10e32050c05580e51e55050e9368000815704bc78d818906723b0c00080cf017e02e40058de51e4e0b140558f1f0066144c05ac3db09c902ae0e3923a80bb03ac0004013856204bc78d8f290312000406780bf06723b0c936801300ba39b4795405d806a03941eb85130e32003491981f0802704bc0f686b105a50006000805d1e5e004c0978f1b0312060c0c58f291e3a3cc403d81a10e41000602e8f2f016a004c0558f2104ba0ce476196b5001608440a38f2300023cac01a83d701ca144c38c8077001a48cc79681f108d20ac492182f68003051c791807d016a004c0558f2104ba0ce476196b500a608441b0814324de01dc796846924860334794827b1e6a080c2e3969500020f4c3e4420380ee3cb423480ab1e42389c46385c91e65050e0a38f2300fa08440a18203248603341e48f2904f65a52101c01300ba3cbc2388720828f017479780b5002602ac790825d06723b0cb5a805300ea3a0493785c70e3a0394795836102864dbc390414386723b0c02e8f2f0e3a03941f08f2a81cb00d41eb968680bb02d400980ab1e42097419c8ec32d6a014c108846300ba119c30b80cd04f63c8c03a80e524de3a0438e85c71cc644ac79540e580ba118c10884670c2e0334140827680bb118c19c8ec3002602ac79096b50422050c13b92431e46051c2e3912b1e5600d407287c50e3a1c1402e812117f103961f38463028e171c1e5835901ca3cb479a8211028609dc9218f230c2202d491c840c828f03947968f3508c608441f3814304ee490c791861101563c840e080b500260974005927b0ed649f49a4821305be126420d840f028e09b20a1c0e51e5a01dc23180b5002602ac790825d2d6a08440a18e8104ce080a0a1c01301563c8412e96b501ca3cb403b83391d86014c05a86ed06be3cd423183e70b8e0f2c1ac814284cf02d400980ab1e420974b5a800b04222164158826684ef3ca4231821108c90396b5b85c707ce02ac0098f3501ca3ca405a8f2104ba5ad43e484d3271e138c78d40e586d2118c05a801301563c84b5a821124865a8c7918f3307d25af48b885c72d22138cb2a8f1b03163cc205ac453016a3cc422b93511e5d02d6b568f35016a004cb5a942509ba3cac13b8f2f07ce0394957427786723b0c05a801301563c8422a83d71e5a1064af7412f801608449d941218562002c1088121025d02ae055827f1e6a004c13b865d1e5d09de055801304ee09fc2198f3488cb06342b98f308867196c1f48f3284ef02ac13f8f35002609dc2b1435186c200aa13bc0ab04ee3c8c13f8f35002637942eb8bef1c7245c41b68f2d0c220d4488d941e86a33c8c1428f1f049e089456340ab81563cbc1088463019a008c30b8f330bae0fa471c41438afe18f424a841b081902ae00982850156194c79940ab8bae1cd2009cf2502863ccc0558f2f00263c8413885d70e3d0bde7948267856a04ba009c0ab1e5e58cc792801304223c9c17b93a704ce114c237846908e23c7c7988f2d1e6a06f403b87d504d61c34219811e85ef3c9c0558f2f2c663c9400981431e660ce4761805304223c8c03a826324f61c14386835105ee0334229846f1b7e3cc4219d6c326ca3c6a17bcf2300fe232417b8f2c86a33c8c03a963306723b0c029827504e63cd479492bf26d50bde2e98f350c222332133c7471e4902ae792821102863ccc23182671e4202ac9d38f2303820fa424e847308ce3cd49568013052e55ac11182f70ed649f447b887885ef0a5c6f28dd91e3e44fc0f2860a84cf09c42eb91488157050c799846307d2379414e84671e6a08449d38f2304ce11cc956841b0026070414c827301563ca4219843f1e5a3cac22e861106b610343e287c70e0a1dec711935c853b1264239849d033f18dc73940ab9bca0d4479340138b8e050c799819f015645c40098f2f255a44ac231829708e6397a009c19f2882050c799819f00263cd42e380ab22e23cb419c8ec31e460bdc7958e2701960a7217bc61108ea117401a83d71f524dec2cd8604833f171c0a18f33033e384c14c8f350196389c79580ab0c0a45c417b8f2f255a11cc319844e85ef0ce476183d7281502ae0a180aa833f050c79983ed0522171c108819f08de5b1479896892d31067e06680230795050e30b82f70b8e050c790870104e21c7c0cf414385ee) (ReplayFast.packedGroup 6 0x151c92351558d1a189cad051038d1a4552175c79902ba0bac33c9102a68b189c79246bb86121aea9a1c5fd275d4cf6185933a97f7120c5fd533783fa4b84138824ea65704b4083519ba33658926e3c0510b72371a991c1650ead48a635892292211117622e92a880c30f4c03052fb8a5a3102977c30918814ade87d92b6a5cf4254837865d21354b96313861f13f509961348265206929be2f985f918e60bfc53744d58952153c26a52d786264b5a8d6c31323594b7631595fe9e5f18b479748c58a46231291ec25d24794afe34e94f6a57b0b6ca3552b585b64c72959c61f2c894ab62929336a5171b449a240158b3600523abc1850ead067e29c819ea457046cb0f51af848646ba8f1c53d23c547e691591f8a4fb0344b134461805e58ea21ac461086949ee2368c948ed705e43b5477382de1dca8f8c0712c2d065e0cb91f08897008c2254bb98d2a2ee293cc68f295549be310945084631884118526d8c42538a933c61f2aed499602a93ec8fcf1a743f3508f8a5e423a923c5292c3148e63689342a2d31b448b4442d8a5610b2911c5912af1344e1b093869a1334242a48d12a4431f249fa844ca437037c735521181be4f8a8d9c04d236548360c1962ea40b0664921427b84f63a328f2c67f0d061d628a6c5390c66123c8a4c399088d44ae29583812ca5127e24f91c2a1d714ac476508d8a925412843c03d20e318dca854473824611ca829c54906264a2a7efc1231fbd1fbe3f790f8a04f0724b1c50218a8e541213fc5ff11c506560ca827e9fbf0c4c150955c8e0318a43804f9f83f2074a7b0c2a123413ace3478eb28f0b1e1435b4f538a4e05144754f35a4f21ada799c7c90dd53cc61b9946c9e5f14bca8144338d1e10ca796c10b25dd3cae31b91169e530c1431587089e4f0a8497d4f2586061c22791d2e71d413c862a78cea8e2714c4085871323dd22be45790f88bd7161c2f585ca9e3f50ac9c594d69e3b187c8644dbd8c7e19046de41d7837a08cc01c81d69e371a343478d029dd3165c1104ec38c62599a2f8c6270c7e17c47fa42138c82084a740c04f2ced38ae292822c9c4f163ca984e23859e0b4413e8d2e9c2357ec17982f904fa06641984de5865641ba6ecc2d7054d16d62da8604845710141158612907f0a8441f472f80760e143978088827b0154029813c9baf3ac4457c8af10a1375618592d69b9b14bc9454db987f6125226fc4df2c45360e1cc9642943f360c50f82fb1439360e18082fd148534a61828303173132ce18282ff171d0ed634783b4991f3c242118f06972f22347ef49a993522e5c5934c079c920f225fcc01b004a04725f7c0bd1c212e5e96e89a906f62c5a4d8c115021e4b124d4d3ff25b9028606f80a091ef4e7422448cd8dfa445a464c63f289d21e6026804902fd20ce10382028fab03fca4d47c78c2a4cac17447c5a46e486a3c3cea503ca07ca3bdc0fd02b51dce07e818f02b51dae06f8765808e02723acce4907991d568a886888e8f32bc60347358e6a179c2f78b168e6b2c642fa8b5a800736e4001419f8cfa067a398cee920e60f5c838472b804a00640f547218086457a38fc2ff2b891c5675285c08e031204330465386e2104a2ecd46d055115ce31093228ac72d3c2c48b4a8ac30e049f345138b1e17f4afe44e9abca567a272c1e30933045415644738f2e04ec3a5884e88cf426482d82e520150f9616a835707ca0b32232c30305f6293222dc6292c1510ce2988432887314c4536443382163aca20ccbe509022ef2206c5451b9900160028f6b1ea608947b0440b8dc60d5a1f4c48f03710d467e78f9f02723bda199c33321b6196c84343338cb2197484642f79b0615246ce428f8c82070a13fd1630ac109de06381fc84db063c0d842678b2239241b086df0b85096e31b8498845b1014903851884171d9410542138c4e179c2c3866110661682108c10f2251080e30f95c683e718d42e141f1844600f20f7c4a92409051e0a386ad0d4e141c08c868107c259020f6c37308022f620d0c3130542048c38a414b840e0a8418982fd05d1051e35686a70a05050e00c810f2bd104be0ee95348243078c072c11b055902d631b803c815b038c04d40ab8d1e2e5a031c6371965017622b818d0f81004e14092b2801f10e4ab4400b93520c3418989b0800f115c06a84230a22052c3ac875506be1cac2058007011100160029053045a409a002c23304524082001cd2927f9000600080eb1e4a000c12f8f2904b63c8c1308f3504ba3c849dd90ea80070004001926d2d1a115cb49400380063c840078f27248e0ab2001c00f1e4e0d1c19c8ec30422000c78f81bd0002033c05e800f00161c6491981f1056200143b9805d1e4a0a3c79181f3025e3c6c009921303de060c78e400580063c7c0de800b0e3248cc0f88f27001e000406783391d86014c09087c1068e0012005c0031e3e0ce476180330002033c05f8de500c20f4c93680e507b63cac7998e6d06c2136c8ad400380020ce4761800b24da000c38c80e51e56018c38680ab00ea01dc791965f1e5902ae19c8ec3000204bc78d926d01ca3cac0679365284a3cc2031c00106723b0c93680030e320394795805100c603ac792800f1e4e0d1c0f882b11bda051a031c3391d86039479580010172002c0dd83508007003c19c8ec3025e3c6c0018f27068e))) (q (ReplayFast.packedGroup 6 0x81c46441a1a8022b3c21c8ae50b3a1a640d086270d6e1ae44238799062646f4a2b92c90a1a345a33dc6ff22390686a008c19062627340d087971a1a211427590fb1a360a4c68a459d8872167433d8ae5062617cc3cb91bd28ae211487d8d170526153c68e84eb1a2119ee63983131a1e18fc691459d8872306447f8bf12bfe19ec34982fd0a7e2dac08c968106e64a8c60d450f8c7e551221cc50f0872307463c8a7306260bfc7934439a80220fc28784390b3a1a6451b86b90f2e0c4c42387992c4a189c5354a37acc631ca41fc50f14de143c33d883f06260bfc8e5863f14e120fe287867b0d321adc42387db18da291463888c5136519ee5f882ff146d143ea008f1b107e143c6838d25183a31e468c869f0c4e0a8425285230ff219ec2c48d2a8a1f20fc287459d983258e4b49450f9e362df434c86b717562ebc18986990d6e211c3cc8f1b2c4a143c67f91fb0a1a5212287c2a10d321adc42290fb1e3647ec28791b91a2d143e35b88470fb64f84291850f0b3a3aba5d7cc6d2bfa31c25d5c84702ba1f6c6818d150a4612949db93e11d5e33d40848373297e2eaa5becf1b183258e4a42483f907e307463c8d1906260bf45d78c0116fa21a2600c69f237234aa5becd07094a349436c86d70fb6057489993b706e6155408494be907f1e5c423884521f6300441f8c17062605743ed86d90dae31b463891331e5e12949db837318d60424a5f8b7d1d5631da41fc797108a43ec6008847182e1a6462b8b130d321e5c42290fb107e46e4682483f9e361e5c423869905fa1f6c36c86d7226612949db8373107e04242c489a9108e05745d694bf8a8255f262bd1b918ed305e0ae87db0db21b5c60a8bf1182e315c89982fd094a4edc2a0837316d60424abe4c0198e6306434983132372348a535d4bf1a2910e621c8c0114d53c9e78d8d071a4a307463c8d1914e610e43138f26ad27189c7575639982a148c60b4cf59c52211c78d8cf5101658e467f950119d9315e60a867318253006298852719fd24ee49d8c0112760c4c62b42ef840e0bbab48c4cb05515a3ea4482d2a64b1a34992515b9c92456a413c207104d0bbe20284a9028a0bbc28d568d8a5a1ae2b45d65310955a263f6851a97cf05145f3544f901e2064a27568789564baab42c5270a6633c2966c4c502264b32b41cf65288929a62928a68ad03134415684af095a078c0ee802aac5f585491d4f73832204d27b7c0bf019206ba67ac6292c5e33d2212c4251d933b24211841d1edd3b2684e84291ee1323e6478ec9083a10a476344259ee6429c212909e9b4336840bf51ab89a212ac2834309861246ac7b046f58a421bd2ad9c1932b6538961288e2504a957de93a95f6acef3984afb5675852e41dab2fcbf90559594e0ad877b258d592e18183428e5b1cb458d563da4ea0b3a3f7c5450fdd39de34b8e76ac773cac00a56398a4614bc678563385fa5712b17c62d0c4233e2b13c5310a5e29a2b11c1d52761507610387c691e70afcaeb46738be61b641c0943d0ce219cc479941cac3318dc8e856178a5e0e0489586710ce623cc9f3543d9e5e50f2abec09917b205fc200957c8873148c21c560b8c6e026412a55458e22189caa28662abff17cc60e55fd8a465212af2c6990d71237e79788dea02f43448638511202d571e023946580920ab22aacd070aaa34928dbc289156d3afe9e98ebf25b90dbe8db857086cb085c2a0809928ca0d941b78e5ea8cb4f7c01582f128c906e631981b8a47b063c0b781ae8eef1ddc91e4d63822a358aa20c0eb2881142e0fc850a9d8b03ec0984df99bf204c2647cc8f1d8956f62f395bca74716349d1557989463acaabbc405283555ae3198726aac718b4a8053398c464ce2ab0c69f06261da21a4c3490dd145263199148aa6b1a74944552b82164d92a85c11d055921862948860a50718bc94155038c6a392aa7bc0990c6e095aa71c63518853cfe3128f3ea8bf0c34a2f53d9a7b20d02895c62d2255536e27b81b69867188461954ab8c3e18f4330549b8a4e5682a38c5870bce1682a35c2fd05fe28ca510c2fd05fe28829e7c633074614f49e75451873259c2a24c1052bd142f631e8427884e1982483c629120d418686190bd0c224182a18cc0f098e46caa15c593038e16fa54ad439049d2a2e54a854f1515500e03d9448a80350042f99402a803500458e53ff87620eb431993ae9e9301c403b8f489d2301cc74847d78d1a1a3c6bc408b88aa108c24487d701154ff603a807100ee3d729fac28913fd4fb687884d09fcf446cb254cc1895233025cbc36f246d029e1dd80a7005522364468b971e7a10a47f352798c6e0fa253bca7514fe29dca079278a7c74c0415453dd861a0c0c62053db95920a24585420b841600c279ac52f1771089635b884723fe3cd41128614a77714aca95420f8382098c1074eed9dda3bbc32e8f129ddb196432d8eec91a7062cace486391a63bc2309c07310c5037601980dc884f109c20e8612a1fb43d487e9498a773434c8328611218d4ece02a80571f794e2e4d490a2a70f14cc2978a6aa6fb536c298852f14fd4dee8348f8b045242229b7d18506554d96297838129a6158246ec30311b93096612944a977b2ef46aa863117d12ef6317862d17794d4631787bf8c5a2ae21eed1770f7e0f72934c46d24d14d3e31487f8a48f) (q (ReplayFast.packedGroup 6 0x577430b86af0bca345c0fc92d307764514ad1964f0c6612d40f480a70286212c50f861d09361a4cae28c7926694b4e2f295f1055a2ff48a24ca98bca163c30b8ca91a0214127b4d2d307823da45978b310a9e12a475a4f6999d64b4c2f283c12b12163c2de83731ed24cde9f08b3d2a7a2c8a969cceb0bca4ebc30b858f0b7a0dccb27957d1b9234042fc8b0f16262c44291951c9b931b4492587710bf22adc58d820715c9350e2f68b369a2f163c35785e3077e5a6265ccb1f0a66282a24dcafb15fa235457f42c38c6a32e20fecd17280e33ac30b85e505860e7473f81e503c207a487884ed03fa0b5415293cf27da5904373851f0b7a126c33f92d30bda05045aa8d43168507f615482c31a2e501c27681fd1a2e23dca9841fd99d60b0c68b9407073a39fc0f081e9022637244b292df03fa3f142058bee9cff185c2f285c1055a343e2c8954c8587343c1618d170d6a140ca038ceb11ee07a40f086170d620b4c096955d0dbe3722687cd171a1e23de18388f69a1f33ac68b94071a1e0e84161959f0bca360cb509337285639fc47b542b855a0bd401e8a6ca66f179431a946f2c9a44a46e4867f01f60b4a73fd5671c1654dc18082fd15c5343e6758d17280e0b0cacf85e51b065a8430b85c10b8a0ab4343867f0b22164c31a8d6309364b4c47b83072d1d23de68782c58c7e17b45b042c39a2e501c67586b50c2e4cdc0e381fd1f8a032c16185b312da592465e8502858750ac68b82c519d64cdc0e381fd019602f47e282c3280e1ad40f281e905aa140c37f83b909b645443aa85b111ee17b473f449baace126a47bc8f7223a026a73fcb6116522d345aa8e7f166d50ae68b9337038e3f1435a850309c6442299bcd1725c25a84a038ceb0c2e17946c182a7058a0af4a15837307420e3c16a82f329ce18d4a3793371bce07f4735c0bd1cd5539e2f294071b06185cab39537143e0ab46f38d630dbe4714250963d1ed212e2138c1fd04e20942a15c2a7057a345c67585e5280e4b84b5086b50c2e17042e285030772164c30e863505e60b541568d630937287ca9b42c39a2e4b84a038ceb0d6a185c2f2849b05860af4a1591cd018e5a541cc86332ce21a1c3418591223e0b5415282f30dfe041c88e9218a857345ca038ceb0bca0fccb4e449b9a2e501c675849b07325a54a7381fc8937345ca038ceb0d6a1794b4e81c703fa02f4065849b0c6659c4a1596a3025a140ab51cceb0b22185c88f56a18bda2d542948b36ad3b360c2e0859303fa5a5605e80cb0935501e2fc94069a2f33ac68b96952a2e1b7c2f2858f07821abc1df969d2d32178ab4ecd1719d65a541ce85e50b1e1704a8b86df0c2e07e40f49234ad331abc9a592b91bf25972b4acd1707825a4e35a85029e4f104c7934d178bca33acb2786b51a2e141aafec42516193f362c786af0c2e17942df95f10dbe0ea41ca958f2469345e675858f0d6a185c2f285092ab2245436f86e10b7a55f468b94a1074657f4209829700623f348fc4ca98b1e1abc2df95f10dbe18cc65482acad0b163c1d49234acdf03b424d566387461422b1ecae905fa2aeaacdcd092251345e00c83a91a2e566ab1cc0fd05e9589e68484d09a2f1794a5086170b7a1a1c341867f1a2d58962f2964ea70f4e1c0184dc98c2e17944b68ea50b7906660cc8dc8abff537412955fdab3e568c089911eab37185c2f285c50b7e0ea4752557d8e424a142e2542b8cfe50aaaaed11f0b223402aa6c5931a1150ae16882cf28563f120dac0bf019206d28c7d18f181d35461808303145931965ce82fd18c934ae6a88db696f718b4aa64a1f943e34ac17f830516f554fe014801d03d534c62998d309b3754fc6cd55458a5e35c2a98d2ab059552fe16a959f2bda0b32a59d59f09d207aaa42d19305a14e6e291852f16454e4e2928a8094970c0c5255387850647e29add4b306b948d68789234896b0eec25a85e084f309e47745327809e0ab2975c325064e0332907c4130736025ca5b51d786022e1a225c01d089546f693a82f4a3270afc99381309e4f00c415e82e29a13046c6844f1bac7a0bd2695c303143d346eb3795011501346634985210a8e45f268bd1b309a133ae2f98cea9a2b153c9cd4d0585aa2592675c6b5280233ac2788d049a13044c0154433894610ca682cb410d6a50046828ceb14262654389c7131a1134367948ac29a1714c42918a969a0b33ac0d58b410d6a50046758b0521f23414684c4f71669341663c8d0515e1341e8dc8b5c9a0b483c5a54d039a060bd263cc2fb061631e2675cceb16a5340e93a82d299ff14a42a491ef0fb6566a675cceb169533d629585291a6133ae29086930a8e33ac32c917c99db18a44884c799d6221443d88d0f0cb60cea639c6af0636522ca724c6d81f60b4262bc3bf0ca1307673a90f298330c8c0664c17860658d25bed40116f91f563ea9530896312c49754c01908a43ec42391ff11922ebe90591b894db03f408e4a69ad0a29a45364babac4e4e1c6764b7d83422c5c5b5c797108a43ec42391ff0d262dac179830723722c6a5b5c20511922c6a537c093075d1c0631f870085d70bfc18982930a8e0514175886894d7064c8eb81b0948b0c14a834a3785fa541a4e6cd090a8e153c68548ff8246557241fc54727251676091854f232506860d08b1c8a1b0514293935a8873) (ReplayFast.packedGroup 6 0x149c61f4cc1aa2233026a1c289260d33ae1859456998355c46b94cbf86263d82631c63f106221a4adc86629713359409189e291ef330465f449b8a4e14cc6a34499aada55742998d4c828712640a18ceb093623dc31a85e503ca17141b9839d2252042405385ed15ba2cdc34c8b8891ef33acb12849b8932350c6758c6302864774182849b05fa029c2f285ed15ba2bcc5b08699007a1bf427b8dc3166e2ca48d1884702ba3cc447b82f49e630504af38b4c98c7350ca7381ab29ce029c24c8ceb02861b642f2803d250e58f456590f5108e1f6c63181e12be23cc41564c6398c6539a565cacb05fa2ac2631c499028633ac943803d2c7a029cb5a95890b1e185c1e093371f660eec015814718c54cdeac48373266e1f8442796b6a9cf050ca2480a7093233aca7384f72af6551c0a094672d4e1a64ac491a3108e0574b618305130251a455f56c39412285caf38a0ea9cf126467586b5250e0f0428154df92122af2a33ca0b060a2aeaa24d4e714060c145595287ad6a185c1ce95171cfe1b9c0f093ed21f30eec6844d4399d6029c35a82dd27121ad4053849902862e7416e8ceb0db2185c2f285ed18460aa4b108cdd021e3a9479083bb250d318e37386df0d12303ca244b898db2519a54fd3a705e529862788b40949f2a7c1828be092b7256c52783051711256e17e82ff14591a963528a4f0606318a4a4c175049d2446a6f86888d4b0bec17f8a608287029c0a185ed15ba029c24c8143129217b4352891109ee56245698ad10a5e13c487c4911929212642f686a50286029c3458ad915ba56244888ad09293050c2f980a715b5050e6a181430be625244ad8b52ad4318fc95f55c396a614b45094d43893213dc6a181430be6252459a85f30a522d4a6a1c1431a86252287ec63f21f9350e2f98b3516ba14c4509863f21fa06ac582494982861a642f9966916b9050e4a484991a8613b41ce95890bda1a940a186172b864eec05390f8aaf70784b2f49498932350cac4814329fa12642f686a51291350e2f684990d4a050c5aa86990c2e5a84ae2839d0a5a570c24d46a58c3e2d84ac4957a8287050c24c84f7093225246a1958909e24e6c597898d16722c7c3528b309a8717b46a1852316995b061cb9680ab87046474a95c32c81136634c84a302461362b50d6a12b895afe082836b223d32a61cc96710a7218cc34186e8828712642f296bf028632a40f28d82ad7f5624b2795669ea712a42a78f52ad7b18747039412ad730e9c55d50f98d161c2471490f92b8a1a6456a56b7a1f243d456a56b583d2144ab58d3d315f925ee297897a94ef503c53b85332d5b149c69656a9ad5228242928a0ead5314ccb4ec52716454e4e9c98a850a5e29f29c9c5310a6634ca53bc6d9281e4e4c53b5593942614cc593557b8c3e564aaa6c2ff0a19551634b8699186d4f3e17989ab0661366ea578d9a9b170bd417981532af60332632c2dd2711055e17982f5042a055c0664b8b98ca0c0417d8b8a9a635a746984c398d2a30e217bc2f70a8e362a67accf52a8a352a698cd31150535466a893cf14c128beaa68a2f05fe2e2aaa6c30505fa29425ced54d140a0c044ff4a63973a28bc1808a62973b0c0c1828b9cad4f28041828ab0ad175a2c153550b8052009c00e81eb2a1505660ac82a898c30bf463056a59ac60ab2b51cd6305514eee9dd8b250a5a2822b4ec5310a5e29ea978c2a725e20aa2b4cc0c7043657fa978c72b25e157fe18f82f2aabb55b45514cb9a81e32e2904cb2b0a66285a4a5d55d12962cca24cc499280d209e150882698eb482463a53af942a14cc5944c398d2e1a6461c5287958a2ca456e8b070c624a1a6e4d5ff04a10ed61bd83b48933029c35a85e50bf21264b278b7c97d71c8417144998bf2126405386b50c2e2df46e48beb0a7e046474a938d275d0ea61d48395005537265f584990bf2029c35a8b7d1b92574e0d585069b9304642c784ab2c821f0c74a8dc912292fae2f284990bf2029c35a8b7d17d629a42fc96992ba61a64abe95c4ad332adc1828a06aba717e4ae956958c6e381ab42c5332a6d2fae2c78beaa85714cc2938c1ea79f0c145cd44998bca50acb2784990bf22c3a24cd42b0b1e17e4b4293cf09322be4abe80a72d2a2adc5678b0d0a5e4a1ab4ac6b5014e185c2f28f21275f0b7466e4499a79e1ad4a15858f0c2e1794af893af0dbe18ccaf182ad09321f542825685a79e06ac35a8508a79f029c2fc957d156e2b3c5038699279d38f624c8e3caba7029c567557d8c3e18ac5d6555d8a6214a4508554d860a0c0c55a42ef85420bba4e1c0c7063e270aa9ec2fd040e4b8c33b9314aa3b2d5c57a8a1705d62d3aa73c2ff05fa27faa15c6b528014f3e18295d2a5a74b142f14fcd8c6a3da60f285c49e4f4fb429b85069e430e4cb3840e184aa0944070876484e34b841384d17981e0472654c5ed03f931e618082fb1565050e2f6814297d70e8cb3844b5840e4172162c6351ce507f630f862b17d5050e30f86291aad029e0fe80a7028613dca03414399d607f405384eb0b1e185c2f281430dbe5774256922b095e48d488f81f91a2e3f320a1cceb0b1e1abc30b85e52a2e52842de957d2b1a0e8c0fc8f272d09029e0538143058a17b45a68f211685126e2f68a148287029ca0384f103f9029e7b48ceb0d6a1b7c3738ca90782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc0cf85fb10292e3630e8e072acd25c62628688902b458c1e745d9a3062ce4347819f0df60b6cb0d92870bb217ec9c48117102a31dc60d8a71281655f4b2d48158d1e4a1c08b8a53102a18ac51889a5171a46fc5ee48158ff243eca3f8c491b665a0c64f45d99636067c37d82db2c3617942ec8b5c901b203409f45d9a50e189c1bf82a70bb207548da45a18d1e1e3440a837f0b4219dc971458b824619047ea43f19faa3f3c32e8fc2833f13e459c82db09e6162c0cf84f927260fc44b893892ace045c52982a902123acc6a9c4a5094636124b8cdb71aa6364469185ef07bb11fc1ee43f18b36544c30283ab0e6a428a0cfc4f905b614e40cf86331ce6192c03383f11d31067e37d82db0c0a1b3c0cf92f08b1713e459c82db11c617ec97f941316ba0b6c47185fb09f24bfc1d593930bca13cc8c194192a2625c4a8985fb09f20eac279857f0aee4e145e990a11de6115c06c858b1a7a11fc688458b831617942e391770fbe20543e485d70ba6168484e903b214a162c03b826b023d4bfe29c82db11c617ec27c86fb270a0b8c89b92f0a3070b6cacf95a30d564d349c8806b17f203fc07d82e325fe0b443448d6b8ba23f1268dc38126dd0f761bd83dc98fb0a2455c41df9d4a415a071d3cd113e0e8c29e8633271a52dc02493ed03be026c05f80e3273a460a53ac6d91a365ab453a4a47948e14cc2928a4c948f31f42938a469a17283c2918a0a9507342c6b58527150545e65088527169128eea7b8ddf273e018c0e4807d00a20d8c8bc93df294d28e6a158a390a4a28eaa7ad5ef088d1fee3fd94f4a50f4a1c294853115455b260f093ecad070c4ca25531f80fa01e498f5643a3de34f29b7c8110fb6168433b84bea6cb01f403c825499cb14c467253078b124a8cb6493b0a3af18947574d1b8c46346a49fc93f05f6475a53bc6d514ed43f69ef936f00553a7605e96aa99d300fc1fc825699cb148c52e48f78c7e241a3e9c7d311ed33860ee82ac9997085c633c2f913561dea630cf21223e3aea5ccc633275a590a49fcc61173123164b681f289b307941ce8786847708ec56f823b133208ec66588c52d6e3a7426c48c58476332c46281430d321adc42887b129ae285a462cccb04761ad416e88c518ce24fc9c48ce4927f050c34c86b7108e299434586272936336a462c23b02861a6435b8847199629943ed893f1992231466d493f8476050c34c86b7108e332c35a82dd054e079467281e303aa0aa43688811254e33a4983893f2bb633847e984f70c15332e35a82dd12ca1a6411d82a902122ce471b8b4e981b2caca808b4e9153189c5ae44d9961208ee26c823b028622a411d8acc91532ac41448f1c89b31ad416e9389028622a426c823b0d6a0b7460696c51d5e28042938ad6981b1b5c1819683147922a611d86b505ba050c3cb884710220a9c0ea81e52762303226cc6b505ba4e240a1823b0f2e211c8ff88110d6a0b7456d86210b12510c7fa81d506e60ab4665861902122b4c9b28ad0847743f411d81432dbe1a6435b8e290d16281455a8f290a4e2c021dcc58f122908ee87e898721fa050cb6a96db07721a6435b884d103e1ad416e88a919ba009c00e84d909e2457c17184b1160e163411d44d995fa1a6435b88450fca136457f56dfadaa1ad463243b9adb65b5435a82dd26f23374b4983b90a115b76a7b94412c155b6e35a89beadab43f4b6a56d9a87a262ab6bc6b5184552a612a94a904ad5b560a186990d6e211c40886b5160a4ec40ea8c22822f55ec15382a92a8e07a45364111822e0444752536f82aa064c9b756d3a3aa57ec17956d1a73e46640314ce78c3e18fc78e94572b62339c330555daaba2aa2b67d18f0239331e650943d18fd2e4e5c98cc71066316a5bfc2fb06022dfab66cb9105fa3162a7acd332a0235b24edd4f502464e8c4ed4de7a63618d46f356cb97de39bab64c1d506e618624bdc53112f55b1e18183011449379eb108de6ab371894b3350e5a1ca227cacd5305a60a559c872959b9a1e4f323c3cf4502421e1aa50d31b0c6a5284a37959a82af007c0ab4b7d8d6a2df2184c2fb061158ee2a0963a89ab1a7426a4ebb9e423aea285c5970a1551c631394709e4316447904f4980e63d223ebc68b0fad478e25691e285cf1b7c12b82e704a9577e31395de91734e4445c547d8c3e51f2aead01f2ba908ae311822a9b8309746e0538f84d24e3a003c187000d14562928514a03b020480e55c98c4e5722accd5bb2b311e1e98d8786a7471a849d14cdd99ba0a9ab62c6270c3e313a30cd60b0c322f62b61c30517915066aed82a894a7506418282fd14a550665c682ff1461292ea0c8a4b2d852e565ca8b9305fa316a5cac30105f62e0252dcb95060a296ab61d41918b933860a18cd399c229946698549093d30ce2518c32973f5b0c5cf82fd18cd5b0e18082fb171929665c9830514b1295eb618a57060a2e42b61c3010606288ab5bd6b7173e0c1453256b786020c0c5185571aae2316417f8a56ab7356e463382ff14c958963408c06ab730c0c17d8a52aae30c0c17d8a46aadb35940f78d6caabb050c53e943d150954ee1c583e8aa23007404b804f296d0ece02783b2a9cf1e5c287884ca66f0a949f65307a03e0aa40899686a50f35cc2968a84a3bb0754152953b0b5143d660087969ec318fc9374f31947a) (q (ReplayFast.packedGroup 6 0x220a4cfd0ad214610a47bb497999e2153c67748f391e646f238fc99f12f226cc4e8862b0e3d382616d82a6935f26bc4c04d95809e345a6a9c04f2a160ec268ec04f076126be5618ac713fe26bc55d4d1184860be267ec04d22a61a248d9859103d533e6a8e8ade98ef30e435c49a582862d9206ec62b1349035e06e833501ae1412631c4251655306e8ca83b0982b0bfc7a9445188a24e82424c84923aa0d5a5eec027003a04725d6d4491d5d24460848910975702f406381b0971b512435c4aa3819609d49764a7183d60a6401481cb017e39749764a3f8d5e0b3419186af290928d69aa81b093b717544e7cc071c92455a4e4cb112a6a2c5a4dbd1f906ad26d64da83d707b63e0a4dacf8b07b23e024cecf0f1dce184478c497781ba01ac283857f023d21f616a901f10f9219e29b82a50b6e13443428e72823f037403585070a6e25dc9bf82d5133a047c433873b117e3d141568133136a1cec2628e5113362d1c57081230c7e3fb24dac2d523ca26b63599542917f0a942688d130d021a1c1e683c92b1a032c8e948678c2e500473f81e103d24cda08fd37f05aa047c342867d0d0650a439d88bf099a50041568395223e0f341e4958d020e032cb4d411f8a6e4dfc16a86fd0dd21f2437983610b8e0f24ac580bf0192114c2378135098613341a3834f0bc20ab402885bb10ce50041d7910d03d61cac9fd81bb02b64ff48308e67135a047c7768f18823f3994377904f20da098c08f49ada1c241ac30890d6933b25dc304860b0b1e141c3e485d5133a0d1c018499d8a6e1bf437485b72a8525f626682ac92ef141c2bf879b12ee20544bdcaa312f60f6c1ea8ef292f73bec1eb90a292ef141c37e85370f360b8c374860b0b6e0a9a4b8cd930a9e369a40ac4cd05511f3685790a70c2241623cdd2970e420aba035c4f905b6205435388e300d60b8c8b18c068b6b407c154897107bb16542cb83779a120aa206ec50101ba14120ffcae102462d1a0accd67024630c208bcb2d080a2d4206ec2db0f360f7458886fd05b60f742f280dd0bf601ac58782e30c3e0aa49788109221a2eac8f7869d0fb6318a06ec3dd05b6460ca0c85650c96502c74c8fd50f9a1814035957b271255ac77e81ff022e411410f81a70af615fc2bb80a120ba05648e890af21663de40e08263201a16d42db845701b200bc93290a520560ddc06e47cd939230540918cfc87bb0b6c1ee879b91c60a9c154804d023a009c1e643dd85b60f74353806b05c60a9c154804d096b04742e78c0e87bb1bf44ed85e505b6460ca0c864b0c0a55ec9c48117043e06b403682e32ad60f7425a8ad5139e0c1c1ab82990196382431f8313215e11fc63d44b58f36048c4da8a35143618fc25a479b8c7e3f521eec68f0c3e25ec3e683dd12fa59944db43dd92f61e6c1ee47cd8d1e25dc4d687cd13391e6e189879a93b70b6c8c1898d283215dc59789db02462b4a4edcfd10a9e2cc24e7caeb28920a8430f8b43139e2af24dac9090fbe207c9d18adc8f371e6c4ba43dd87ba26d23cdc2ff0542260410382e91f7e1e6c3ee881d13b526be298810b135d273e2c6863d28391d363f1874d027526be1bf94d31fed01ae94b806b055d25fe298852315391766065929887e32c241f885d892d70a9c154804d227124ce2ed82d0900f0aa4153877b100e5a2a2c5c39d0bfa5ad4a8b95f10dce0a94b6443f196ca0b6c13f864b09ea13ec8c1941909fa162c1f88a3f12fe2a445428aad0246128c2a4864111d10fc616d827f09ea13f427d91832832192c2c583f1054e458c15481e9023a009c1e8458b93f236346d9858b18910fc659c868f0c964a1c8c186fb05b62e341f8835701d606c40c782f51266273a1f8cb390d1e4a1c8c1830714e20fc4499c96b021627b44d789bb0d4224ca1f8c2db2306506415382a9063e013408e80fd280a06c4076899915be2d1409183f094e327f40858a70971b189c97296c51b2252bc8c8496b92d62bd2538cfb51b2925ae6a9896a939f27f46ca8ca505fe10ca4b5c53105fe3aca3e6c47f06f61f32499c2ff20a5201e12282f88ccf109467c45d99612035c5b24261809e3a04013811c833f458ca4340d785b6176427780d7139e34440cf88e32722192ca05941928ea306a0cfc9330bb21bec16d819f2b3e568c27481d500d6131408984cb05c61f1437486671a4e16dcade8d22833f29c40cf8d1d0a5a273c16d86fb09de3444a0c8c1b0246386c70e866722c6521c7e7848119f214f4b0c8bad060a533a06bc2db0df61764277819f04c2567cad184e90d564e4403584c50226132c17191530dd2199c2db94b3044644dc30284990f8a50bc06b896a84c3098416d85d911c6201a551d0ad1dee0f6484f480789de067c40a4667ad7a4e245c64421942e0bfc57a426185b61bec2ec84ef2832067c5ee84212ab60982210d6c50c4e5af497284211b2109865ee86c10bb20b6c63b860504c21b4480f82a902424b32130cbdd033e176427782611546327c17f8e8e84c3176463b822305b613bca0c819f01af120c2f2819522c64e142b894871006201c8558fcf1dee0574388805503161984333845f01ae0984a1191e698ef2f7416d85d909de067c63b82a70552212c4e1811302b531de5298e8f22c6521c63b4e8f9b5e2a8c64f8d8d0d1a3d4c6cf4c7789063a3ca3f4bdd8bb2) (ReplayFast.packedGroup 6 0x170421fc2ad0b2616446b144378a922c5218bc463093907fe16a95ed147d074e67d84811a3d068629f8541075500de9bf803682b71dcc17a40e5aa8e5a643bd40d783fe266a01bc1a102b6074c06b803705aa039416d806b28de0e8c18b83a982862c7218bd57d062d06860ad80e5006e0b6c06b860b03c225f20adc1d301ca009401b82db05aa0ea421b81e10392068417c95ff02b510de01b82d5004a006c43e82db0e2a01aa1d4c0e5006e0b6c30581e10b26182406b85c30dbe550c16a967f03a60ab434890e50bca55f458e8507034e1dec38f4317961a2adc58e8a070a6608be1828eae83a7035c07281d303c208bc6ee853d06e600dc16d860b28021cec0e481dd05aa130c3cd91530c3a10fc21b84450cce1a449fe86b7108e20448ee94010c1607240e381cb004a04cc0dd801b133a2d745618b41132a2b6c2e385b526f6048c24284791f7a3f1ca2b8317270108be0e9803705b603940f0860b0eed074e06b82ad099a00dc16d81d3045e039400d887d004a1c54a00873b055a1f340148de90c6e22fa0e9c0e503a600a41e641d3845e00dc16d80e5003621f4012871528021cec06b82ad098a178406b80e5045e00dc16d801b10fa009438a94010e76165caa18691055a074c01b82d501ca009409982db28024ecc39d87cd0c3a00a419a86390446085c123866702be1a2c35b84131e9221344228e2912f21c4487d8ce6845f00dc16d860b01ae18249d686df0b561754aa140e5806e0b6c16a884900d6035c01b80e510920ea402882a5045e0b6c1d181e50b76028c4d9879a938f271c24089ca936750a43a187450e9e1cec0a1816514e50ea606b803710fa0b6c16a8f45075201aa424c0d713ae00dc0728051045e0b6c42494010e761e6c4d981ea93af035c4be80e4933b213440f8847102226749d48ff516c126765ad8b4127462d724bcc4211819212642481430ccd212607280d7006e0e5443e8d09055a16ec117873b0f3700dc16d80d70a0e1324739422f90fa0b6c30585b9072a2122072c79b006e0b6c06b887d045e3d144bb940105aa03941568d090e761acc7244977855a046c38a40e581ae00dc43e822f10ce1e6c16a82db2be2500439d806b01ca4f9428387cd0c6e15fc45fc7c923c21122072c037069e039240acfeb07ae3f921e1c533148903963cd803705b608bcaf894010e76035c43e82d51e8a04cc2838537055a39cc08d8d090c3a4b14aa180e50d22199c35b884521f621343888223066a1dac0d681a7049e0814afd87c907864ecc0668773042a3d2440a8ce70841219e25688499a120ab2072c22f01ae03943cd803705b608bcaf894010e76035c43e8f270c721f322cec3130542167240ac6b70d72211c51c8a470f32591a3e6c03705b6035c28384cb1ce51c7e35b88450fca47dc53486b90e3e28845f88c6f0fce31c23cdc03705b6182406b822f275a0ab436f811b1e8a276a117c22f0eef035c01b82db0a0e14dc16a88be8ccf0cd44bb83f0845f00dc16d80d70c16219c28340378f3600da08fd2750595020e241847f13ad00de01b82a680d72df458e403781ae205401b403ba03e08ba01bc08301ae00dc01d806b0a6e0aa426284f9023e1bf48f088490eee0784333897b28121cec73985b11955199e08f806b0dfa25e406b85370eee06e42c7897b0cce57f49b9827505020d5a333d2f30cce505c3e68ec9028633ea4bcc21b043e02f406380cb2ba91ddea00873b1ce618e43e48448806f00ec06b806b0552131427c811f0dfa478419a82b1010625e40f081b91392192c4e883cf0f92032c05f821b0532318cafe8037191e26740a18b2c806f39944da803702860f641ed8117218900de9dc83d72112413483480370eed27468e792df06ad27262c795dd0dbe16f24bcd53f2bda28fc1e640838afe01aa01dc0d700d613e408f86fd0a6e0aa48f081130afe25e4a0c93d503c216dc42488cd1ce6492c117815f24c61d0c3bc87830e8a1d44041876d0ee20ddc2bb9257007603549d580f904c607041ac921e934f27bc2a789f692f318242eb8a3e900f553c4d38bdf16f22e3c5f28bd517ce28ca2dac60b03d602a40148aa314e1047e08f82a688171dac127406b8a0e01ac06b43dd9326262cad78990823f035c1ee85370dfa047c0f281d50c0a13e4001873b238244346f0824b0de61f24205830701ae181427c80030afe25e21eec7c9023e079430285b501ae141c1ee93910816064c4038a6a87bb141c1ee867d10fd16d606b824b05060f76283969123a1047e3e4811f03c607941ee85b5136718dc1b083ae8b6b077406b85b50dfa47041ab922f055201e490d83911a11133e267839125ea34221eec11f03c607740f280d713661b7c205819307ba035c154840b03261b7c27c857f0c16201c08989c912f606824e4c6af139d0f760f181dd036202e41ee90f10d121a9c28349b3823e077406b89b30dfa14dc8e08357119a48bc06f918b1b9215fc22349b3823e16d60ee85b492f3318c4bd89c88b6b035c28386fb0d4e0d5c5d59163032639bc129922f0b6a462a08fc1e501ae092c08f88e328021cec8e08506910714f4227411f81ae205497b80d70496079430586a709f225e4224962d0ab226cc14185b5069610944418335023e0fc24d9d5a309964744917803092f3125429e8815089d220e6098c6b12f2))) (q (ReplayFast.packedGroup 6 0x1b740bc89b6869b100cacf85ab0d620394035896509d20d340f28dff0e664e441dc8604869b039420195a30b561ac403589652b3e11dc28486fb27220f942db817b0699100e07281ab00d6039420182a902f2459c9c3440381ca01ac242840312ca079431a82af0a1205ec8e8440380d616ac25a80e5090a1bec7ce849509de0eac2a185d90b62100a2ecc07f00f2109449845b1875616c22a1c0e50b5612d4242806b0806133c1e28604896b03942d584b5002e008c99f83b10e6512d603580e5090a12d4267c2a703ba5a8a25ac0e50a1214fc08c8d12890b11dc242803b01ca01ac66e85ab224a1aa42c88688890b039403589650a1111de38580e500d616ac15481150f9a07aa201c6a910fd067e4318fca81cb01ac2d5819f09e60394153840300d60394154819f0dfa47844db91670505100e0f2839081cb067c03585ab01ca568c27486b109d64d344b584b30e9e388a072c19f0dfa01ac2d584f30e16039488681e50c165004275848481cb01ac154806b033e12d437e835700761c2c2d5804d099e078420180e5009a176423b44b5896a4ddc385804d0076067c03585ab099e100c23bc4eb08ee0472267c4eb25e112161d5938a833f01ac171819e88a31b8436f80312c9211421c8c60b0ead067e03585ab033e1aa4277887f0722568c2748bf91a2e25aca4e8d6b05a10e46035819f072216ac47391250d5221fc15385af0d110e46035819f0b560e443548936872301ac2d5819f0d5221fc277848505520a9c0f18390890b1aa443f85fb09de4bc20cfc509090a567c42481dd0a8618dc2d586b12b4612ac29e8113099e53140cf8714909316ac24284e92b46567c2a186b10a1212ac089915319fa227c0f54815a8d632cc52a47719556369c651954d18a11c568a98cfd24761a248d9863706e2111a2a1c06b0b56150cacf95a309d21ac438a86fb09de4e4468b896b05a217444e847158b56150c27495a32b3e01ac38a85088e9f345c4b589328e2b1ac472484ab0226454c9b885e109c653ca2a1c06b0b56121435484ef10fe1c2c2a185ab0d520ee443f470b80d60a9a2d8c49513521c7c5e945438c0a16dc2a191d0890b142424284b580d60aa2242c06b0b560a9c24281dd20464fdc684448580d60a9c08985ab095600ec67e867f25010fc6135826320d901ae2d8806b035612d403582db07e2598c38a43f180d612d42a082db0e164d641f884850e561d3c05a84451b411d3e03584b506a64472399c34f0a111c56ae085088e1716ac035834f0e6512d603581ab096a1c2c03582db0e9e16ec38a85088e9f01ac16d8e950a111cce16d8508896b01ac38595c105b612d238ac3531c951c2e035870b075658542d581191bba21f415684e124751c2e03582db0b560d3c25ac1ab0a110d3e255870a80d70d3c03543f1a6b20ab208bc11716c90ee62e7928087231ab425a406b85b616ac03582a507720fc41c886d10d0650a43a187750e9e0d1c018873f0eae079489396712496012c3b893230e890e461dc806b054a0b6c2d5871505b60d4c1dc806b054a21f42d583910a7244342bf873300a201248b384488e671ccc3e6c1cb25010e461a991632796142402883911c0e18dc395968707951e6e0288c1a8e2b449cab585088ccf144478743f187e216c61a3924e877316ac1dc84eb068e199c38a85b10dbe1a0c7c980308b6301ac38a83b90b5615ec73985b125011c5633382db0e2a1d5ea00873a8e2b01ac15285ab0772069c43e84e10af6136c73991530c72392427181e3048a00ac9b19219020d199e03583b9035a53741a382a50f3607941f886d128521d0c3ba874f0e7e1d1492581650eae1dc21f8c06b0f3607840f485ab10fa0fc22dac8151da50fc61f8866687730b6c1dc8508880707841f8c58f0e710ee603582a50b560d1c1a9916307720fc420185bb2c92132437444038956134437085b487e30ee48b187cd05b61c542d543b980d60b545d591d322c6217c1a385ab0f9a0a940ea82db066a0f148a883b92802138c2018b7d07e2074cae48d248f9b0b6c284806b0f3607a42dc85af03c20a9443e82db0b564fb437089150c111e6e16d860a8e734144258802a8ccf0b6c30442339f523e947d1406b8cce1bf403582330a7255ac31990e5222e597c8b3803123164a2a119c2ad00d608cc33382db0b5613acb2f94fb0b8a57c42e0861d0c6a32e43b5864b0ca6039410f8739134a501c08b8dbd15923e2480e90668e7300143cd4233855a01ac16d86670c12163c2d584eb29f6170c36f928080d70ab42d5866709d60b6c30594010e761bf439c910d05aa354c2bf91e12802182c03589af0f9a26d442483d7205e08cc8414849a06208cc84447cd9dbe3bbc1198eca8e730ab42d5866709d60eacb2f82db0c16500439d82d5066a15dc39c876b0afe15ec739815b1cb61384940916b1c923d2431c859904462a541278ee9276609644d490831fca434446990cc82b70d1c0ad479b975a2b223bbc0270761199e33382ac88071c7c78990c121123eb47f5840320991c7e241847f1649199e43e82db0b560d1c8b1850926b23d1408d866712ee18249d686df2d0d199e7a284ab0c16199c38ac0030e7616d2333c6ad078a4b143aa45b589c25a5a1eec3dd133116ae01b81ab006e16ac16d89650a0116aeae98036890b15041a9913688f3) (q (ReplayFast.packedGroup 6 0x1efa01bc0370476056417743e5ad6a1b7c68b82ac82b313b403540e586264c42051cac30c622c9a01bc03701ca14341568c230a26006405180fb2b5201ac07e810926fa205401387710bfa57c41b9841307ca056453543e587ca27923b8c10926fa205453a450d85de03967a2803781ca0ab4286878f023a00dc289cbbd0fae4df440a87090fba28645a38b3b1212266a01bc513006e1dc23c7c50d055a039408e8c2300d65ad465c9495289254da3b8c32b05ba0a5c9ed8c8520dd14364038ba1102a2ef457b8c0b0a1a2aac54e8a41152629fc34683131785143615187710d1a1fe43c7850d18763d4c622450d85420c4c28689f705751dc63b88c511b4e25c43368313028a466a5d0c807184601aca2494952a6e2e3627b93ba900f0394611806b0b160a9a177d5670d26050c65c8b8c85d72a4c64982eb187503965d68cef292a4eecb18880701ca3abc17748079742201a5d6ccef055a1acc5d6811b18463a94035839d0b861b7c3448bcb21e2374c5d5821c99df33bc5d6cbad05dd33be61c8c22998f043c0ee8d6324762e5c5ec40dd8c3e0372662c72b19670e7c6d08049126132be55a8625161132ae5fe8c5c8f0b1a5c3c24c7189b61782454c61f1151001603e861700f20012070c63517f231c4070918b04de5aaa638cbf9058631c43b2918b1d39328e319858f1b2a170a638c251049e18d402396ce800b0014ab245bf8c6631c42df4c8f8166071412943b397fa0eca107d27f041d021650c8b2d010a2b2263dc481131531de18192fa98e351643044c6fa89e4ec2635d54704361ffa634c2f91356594a631c54326762bf262ed1531c9d0e7e43c95e8871b4cfc08c9681073e0e3462dcce100552e4e08c853f172631646d081a9013e012474a4c598e563d1261cc4f700d518f6a7e95670c7a050c61c8ac515ba0bf4af24c3998722ac455d8abf158e0a8425293b498731a54b19463d82862bd45798ae715de2bb42c6863c976318ac3148bb097732aec5dc8b1e972701ac08c8e950a7e13b45c9482782861a2c62c8c39104e2b4458f8ab916560a8445982fd1e7d30e656282fd18ed209e61c868b104e316c5658f3498b722cc1508c5d05fa316a62ed3b5158d316e0a18c76904f2ce455d8ad316622cbc2c684050952209a62ccaf515e62b9cabb8aec986730cc58246bb85f61aea619cafb1606585c57e4c1b95d22bbc8958ae687670ecc88782ac8c7b18f4202848128f9304e26c860929413036241836e9817302c54e852514fd302e29985271a9119ce0a186b7108e19cc6198c7e980b320c3398c7a980717f4b274bf3840e15ca5f8cac716ae599c50b4bed95662bbc57a959b14052fa66c8890913f52f9e0a18cc7191522ce25288b297bf507c1534bd3854e07741bb47efab86311c61f87ef186d2ee617e8bb894eb2b2453a8b3a97972eac1004bc79a16149c2988b3085df20545648b511432149c5a88b6514322d1c5708af705de2cb25d6ca772ace2e860a1944918ed2e4e0f081e927da0e742834b8f9aea0e046a74b8182365a1a2d0c5f50b41271e4e38a6705fe31a25bfc9b112212df6962954293df189c4f746bd8c561af2246c48d22852b6e30f943293ef361c09189f695474d7c2274a95955614b46d84a758c561a3c3fc88192af2365c64988331b3129ce14293988eaf1d5c6d14a71817201a22d8c68f198915562d8855494d754548a34a6985f60dba52ccbf913b5056634789e50d1e35bc6be81591a6a10147104a53a6363a924e3c30305f62952041c083138d02b6a5b8047015a026c22380bf284d294634586b90d6e4e4ca0788471c5229d2523c3951a11290e023811c823f047c17a47bdab4a569c3de4a25814e3aba50ec84521f621343888a210a62289450e4a3fa95633cca0d45cd8b0e1732512cceb178a2ab250eca1d144a294451cc64125b928ce0568446945f2e4c6644a218f9a4b745108b80944b316c2988a4294432f145e34a1d943a14c45c0496192c214c42938bc093df18ac5f04961944a148c514471592c2302a249c4930e2a2e824f0cc6703a2276eaa3821b0ef51c56249871493af0e5cadb421b818e086c4d549d1ac6a1ea24dbc2fb10161b6c3d487a129a926d67309185033a0bd235ec3010d7926ce297950e935f02641c59278911b3a349e742338466323c09c888c934b133413049a39e0642e41eb90c0933b4a0428248bf8c56189c5f44849917e21224bfc62b0c4e268a4bcc97906260c3462c497997e60c2c6014937836a521a499c3d907b642da498cda1013e02ec88048d381964ae4a7748bf85fa0c04634487d819652d2424cb8f05f62e823e6c63f28ed1d5e6958db7104636b23a3cb7f2d991cce3a38313195e317238ac30314651766b3682508b6316c42ec8d788e1725fc6b78527150d1b76602830b061a2fd22ecc37b06fe35522d8c37d06fe34d22d5c8f5040e24720e9d0e303a5150eb638a58896b1a3434789e089270c141808a66890b189c43244778c52189c6aa44038d1a531a1f2ca87191a2f2c69a8d6f02b202140a28f36869b2fb41828aae869736f4859431f863e0bd2072c95b14a6124c517406ba6fe03940d584032b3e16ac072806b12ca0d3428493912b460f9436e810f0d6213a423b85fb13a20d2c16644778c0a11dc0ee83c522ae48748a84477a6ee54fc9ce828287cb) (ReplayFast.packedGroup 6 0x284a1d0c0372825028eacf81430b7e01ac0518e9509da0e843458797108e18f431783c32cce28243cb88470d1618bcb3382ad021214ac75789752d4e11cc50643c3964a0f0c508463d8f2e213c404806b1d2a13b4560863d144655bc5d9463d8f2e213c40490ea87431a4c01b868b0d6e211c42788090c7a0e843878ec314251c3e53d956f1a750e86a948d4b149e0e8231ecbe1145a55bc5e840a38b7e1e3ca7e80370d26028c31e82fd0e1e00f460d478f8b7e53f401b8ac301460bf41828af1007a284a0a3c147193a1b445bf82ac8b7f01ac27b85be8e1f1e5c42386931972028c5229467287a282231ecab911be2aea2e0c3810b5116fe0d587971c52211c01b94950d1632e41568eaf0212519c2df8d1b14123ca455c45bf9a1a284a2c9c12d1c45159e71488470ff6202a045c0d50115144e3158629172112f624c8a7d2b4231fa07bc04701ed0e863188eae86cf032c3ca41118d0e0444b20432d8d0e1a0c71142cba3fa539497082ca85cf0c6c8fe88fb023d0b2ea4482ca84cf35a43808d6c83b30e740ec41fd86260a4a0ecc5fd2be1039e07382568377159c330410d84d6043201bc0372636012c6f3843f03e606ec1fa806a837700dc11d804b2c424c6c21f81f31bce3a54b6e81bb0bfa1abc13383ac837700dc02582a7263610fc0f9885b1bcd03de2ec8765017a0882070d68f05e9012e35a8037009618d42e283ed2759012e01b814306e6012c03584d918060e841cc82ad021229b407082f519720c1c0dd40e1806e012c03584d92cbe18d41d083990bb25364735822080971ad41b9803702860ab4084804f00961b4415396d701ee29b407082f50b1e0c1c3cb88470fb6472c3e693e1098214c43208a9883771e5c42387db09821f348e540f7a636304c52384c72aa50386368804f14da49c46ca404b8d6a00dc156804f0c6a012c341867f0b1e294c2c98c1301f603f411d827101c20b4c6f1918b1c061c1a025c6b5006e0ab4b2680f70bfa4a5c02590e5098e08ecab495dd00620a0c6f1876523f1012e156929718ca597ca7d86af19460b9c025803123160a0c38340f7806e593435a83f50c1100de01b8e950d6a050c0dd901f055a10fc07b85c10b86187431981fd0bfa01ac611806b0f2e211c3ed81d9065a14bc57d8b2b18fa3c720ecc06b03b107f601b81bb203e10fc07b85c30c66187474a8143007a06ac15686b518461e5c423884d0fb61c440fe832d0a5e2ae45948a3915f50cb608493b70da23abc48891ef0d62587207bc1bb006e03dc01e901f055a043c19685fd12da0d9c0d596d686cf142c4698c56865b1ad401b81bb01ee0dcc15681090da23a540a1806b1846577425093bd2822076207bc373006e06ec1568109203e10fc36886b5028616fc07b8797108e1f6c19684c1276e12f429784a10946415469b432d806e050c1568e9503fb1f348e5830702de0bd207bc037037603dcb6b41bb806e3a540a1832d0b1e0d9cacf86af055a06ec2e1861d0dbe18cc3cb88470fb6076431e891083b32ce457e9277157506ee1b9803706ce0ab40878109065a567c14b96211d2a050c2cd81fd0942577436f9343252e0a6c3ba8753231a003c8cc841b0e8a06ec0ec41fda77a2e540fe4367806e3a540a182ad02121e5c42387990fb60f949db83a6865b1ad419680371d2a050c289959f055a04241b385410c6616fca62843e86cf0d9c31e95670f2e2134388884723fe1f6c26084bb1d5e19dc5cf8747217a2e2a31ed3350a5e2cac6758afa8a2700dc35a8513087e16fc01b8e9502861e5c423879907ca559c11d806b074e148c41384f10c790e9e56b8b4f157e052c57643678f2e211487d884d0e22211c8ff8a21145d0cb61b3839906e600dc1d382ad02123a540a1959f0f2e211c3ed884521f60cb4278870e86cf0e9cacf8297006e0ab408786b50c12201c01b8e950d6a18241d382ad02864a5c39d94e906ce446c282470f8d261c3c26084bd0a5e128c590470f95fa2cdc94691ec87cb2b4c55d8ae902962ce21d3c03704760ab474a814300d61a4c35b88470fb604241cc837303560cb6a7e84c1166e2ee457441fda77a2bf455d928d074e1c3a01bc1fd0b1e00dc357832d0f1e0f949a1478f806e07f4196878f0da25774b2f8c6a8f1f0cb401b959f02861ad43df8b990f1d1efe1b980372b3e0cb40a187bf0f2e211c3ed82ad02122f1c260494ba5c258020fec32d03fa29641564833933226044cb883313091e3e50f8cb90f1e3aba0fec32d006e567c0a181fc900f001475d41fd943e1a2c3cb8847108a43ec0fe880b143a2bf4b1a8a0483fb32bc0fe8bc50c3e2bd23dfcafd251a318a196c03712fa0cb4357858f0b861b7caa1432da1ca00dcacf8143260a0cb43cb8847108a47fc87d87bf1d5e298cad696b68f7f4ebcad69208865b25f435a8037065a4c14acf90e50286287c5c68eae865b0ab408d811324460cb23c7ca1f195e4cec705863115ce0c2c57d432d8c12170214dc031053648e201bc037055a0cb452c47718c7e19046d991c315590cb601b82a7055a1b4428986b518463d1408d806b1d4a162c27689ac806f144c35a8143006e439411d806b2b121a4c2df86832ad61adc423868b2892252c5f68eaf03fa18ac1968ab08a2700ec11d450daa5619c4a1e42ef8a8e127a051c6930f2e1ae442380a32a0e)))) (q (q (ReplayFast.packedGroup 6 0x45fc5c3435fa8c61e5c42687110c7e198422b8693108a43ec8dc818d2192097c06d884723fe3a1c951868d0e96577c296835f2b42235c37646498f2e211c408850d2762162425e806b0296166c2d3884521f6213438891ff0d261a343ae949b0c9218fca3190c918024acc330855301b6235c0df8d5e8ebb08bc2b283d30b36169c20d874b8d264a8c3cb884d0e22211c8ff863f28c6432433095df01b6115c3d98dc48a1b2b1c25ec797108e20442868589097a4ec2286c797108e166c2d3868d17e2052c2cd85a700d613dc3cb8847060a58d459c44bd8d2612f20a5c14b0a1a1e5a352c693180112f631f822482971e5c4238799140612f450b814b140112f651894371435102e8bc852d2a8108be2f9837d03aa1d2c36b85e90db2166c11781e303ba1a94205868d0d261e5c8898847109e16142c484bd1012250c6a68d570da21ce4a308d3c8e97166c1be81d508161d743a595cc8ebb166ca09422f8be6166c352840b045d1d2e1be81d5288a1262117ca0927762ae49a8822e8d4b050c1be86a503aa18b420586930f2e1d9c42785850b12202424c8a1711e21d2c87586d103ba078c80f81d50f2e21143f285e91b6631244fc87391b1a1f9c6cf474b91da327a380c54915111a961be840b03aa18b434586930f2e1d9c423858917e1102e2f9840b04751a661bf93e0881701ac27b869906fa0754a098693222619dc2c48d3314fa102c4ee46998476050c352869900d618b41be81d50bd21d9c35b85850b12211c40885a907021c04ae6874b09ee078c0ee8d7b150a253c17f8c8b0da21ce4ab6474b80d613dcb618a848e0313dc9c946a580d60df40ea86a4884f009c21346a58c5a1a4c3cb8767108e162440885a909ee0e0461743a1a3e64adc407437d806e0df4593816d8742028c01b837d02da1b64352869302861adc3808303151a07bc54b470182861a4c35b8cd103de33621d0c03706fa564c380837d006e564c01b837d02da0e84aa295c48e03029c1d08eae82db1c040b6875d006e0df4051874b02860ab47a28eaf0d4a0c0c368901f15521e5c5c08847108a20d4553475d86fa00dc698816d02861c047578303142505b60a1870106fa00dc36b861d0daa188ca4a8aa90f2e0ab4423885102121d743d8964b14e605b23a5c4eb2a511c060518037160a0df61be877101461d2c05395710e020c0c3cb86930f1d1c0634987950f2d0df63a58771014e1e5c1be87cd060614363498c01142d0df6051874b014e1c041be8cd30faa1f321bec37d09ee14323e6c7710e961c0436b80a70146292ca7c8697108e21348ff87112b7216240ad92a28a1b1dc43a586d7014e028c3cb850d108e21342c4881123fe1c440ad8ff48e03028c38087bf89d606ca380c7710e020c0c3a580a701461efc3e687d58d2643d23e6c8df15091c061be84ed0e0103de07b94a88e031f343a580a701461e5c423884d0a1a3cbc388870119851f36278837c8a1b3324532850d13891efe46f8a4886fb1d2c05380a316122e8c1be8af88f0f0e0425f477187421d2c3b880a70f0e3aba3cacc0119751e3e6008a7c8f0f5a7450447718e961e1c31680a70f2e211c42691ff0e2248243b8858902b51e1e3168a248ee32e8c90447578a6657323a5c0a304750d961b2806a86bb06741ae46738bf659fa2dfc5971f3d159e0f28de6896307943c344738d1e54f2112c6250449109e01184b088430074907440b8a623cb21e1c5272d110d9637e8ca886bb464caeb434580fa0d92133c1831d21051e34e908c8147050c0a3803706ba3a5405181ab04ce1e5c42388111fea1624a09884521f6213438891ff0d2653f475788c92372056c1708ae684cf051c1ae81ab1d2a18f2051ce95006e1e5c34980a3055a1394084840b068a085c60094fd0212407c3688797108e1f6c349826713621f542134345855a0a9c17982f9068a2522133c797108e1f6c13383c31a65099e3cb884521f621343888693287a099c6b987cd22fd102ea09879700d61a4c6008797108e1f6c349868b0ace1b64239435d806e051ca098797108e47fc051835d084243244648285040a102c1564421806e504c2df849908423aba1aec14700d6028c80f82ad0ce60d7466590f886bb1e5c2df86730d2630040ac84990e960d742a381ef1b191d2e3cb884f10121dc48fa470fa03e085c87c46738f2e1a4c2df8c010c7b2d5c5959617167116fe03585bf09ee00dca098797108a43ec42391ff00d61a4c52886d909e218f48dc946311920b846268673180918f69c9955d22aa2f9a2dfc06b09ee567c15681090f2e213c3a588470fb601ac3498c0109e24e4c2df943d2c8516fe4f18c2f171204ea239c4f1084f55b4a1e83c3a76e351a0fec10f0559056e31f8426828f050cacf8037164e11cc0a3806b006e1e5c4278809109a1c442df8701108a43ec35a95cb09da366a0a3c4730f2e211487d884d0e2200dc0ad814715e20f0c38081fc8787311ca1b8dae828f00dc67a8797108a43ec4268711108e47fc3ed82df203e504c1e187012b5a35c40a387568787213c4048daf227636920fecdaf189e32840fe8da482b7056c01b9413078600dc578415b854e056c15645bfa1d636ba239c06b09ee06ac05180370f2e211c3ed806b08e6211487d884d0e22088c19a88c11186339a239cd77155213c45f443c391e2) (q (ReplayFast.packedGroup 6 0x13bc5d4800512c928fe3538a3e979755546ea4bc383ca00da4e6cb1d0006502c588869d0d6e2734423884d23fe207c5e18bcb1a46161c2e54bcb8b1a172a5e1c30700d632c46908d27061616243108c750c292ee616b80049107220c1544bb383aa028a5d6c3130f8d2e8e0a194429743187c0a190c8973300143674a3994722c12538d1b70685005e00b8a70972701ac16e4b9196160c2c57b4b8d84ba4f0a0ebc1bd03ae59825c5c6d1203e1f125c4c03d04392e1e03c807f08992e0677a8ef90a223b5a5bdc0a72b992bd6310868d220647243c6837303aa208430c4ae7980601aa49dc68f1b99116e251845a8a5315242948c2892670e74ae0488d8c66516243cc7c92c6e1bcc2234375865600c20a8c15106ea4fca42ac0491bc207aa3acc5d3255d1aee0358af882a3115420e8852800b01ac00286d106561f24018400580d60b743ac800502a2163c2fd8b8705590546002806b05ba2dfc3ac81511d2a1b3495e86a70d76014457381eb0152072c5bd46bbac821a1c5c34151800a01ac16e8b7f257a1d6442a8b8902a21a9cb698b7b0b2e165403590fd09ca2e0444641518a0201ac19582dd0eb21a9c42a929317121c840028b7f170e1a1c2bf81510d7634e449941518266054409a46bb80d61a1c29d86a712762a346ed887902822b3c57c86bb15c924ee035893b06562bd24d1c24b052d24ce4d189331e020f5477f4b8980d637b25c3c6a716f6474c5c0c0cb180d2dfe03582dd0eb21a9c7b78c0696fb01ac0d94b25957a0a2457f4855855a001603582dd0eb20a9459286cd0d4e001408c88550d120dac8a248558d0e26c40618854800b01ac5bd89b1263a00125bdc68906d65632592c2a500d60b7459282a500d60b743ac86a716f63d1408d8b7c96f72f740358f6f07912cde06593828eb301ac3ac937f0da20cac594c03108021ff2592c6cd256a001257ac989159e2c444d481231fad2b9e0ee86cb0d8a3e74b174a1d943a05fa555d32f26192a9e57c8c2516312a3637c910c8eef00643bb4a8985e609cc9e74a7b92ea14c44c64a758d1a1a3c59a4a7395b2048c59f4a6b80d6298e27c81b28eb301ac16e86c50eb1294e319910a94a32be475f8ab6949f2b340918afe949700646ff48078d02201a1a5c64b0ab233541a549cd814e472a4b9c5590c96502c4e690b28b5716ac4b94593855201340f085931a01292627a86050d9d28fe2fd86ce94730a245614a3793020a244c34a338d5609dc154811311820a9a196c67f065916fe10b85be88b714bc22d4a318c961e8a517c2552882095a516d2e11f8a0bca3a5c02b1fce50a43a545938d0e1a0c2c885928e03151c3804a238c024e422c9c6b10b2600aa510c547234e4eda504ca09227528760c7930c941346949db49f98d6252b228ac5450a2927de35586f90d9d2796ac495ef2299278e35b884d0e2228fa4ddc58d262926b68f286f30b7925f62b491df28f125c6315861f158d25268cc844c928758c430193db052e237a488cb0b06062862476c1131701237e32588de8ee31abc3b848df9b7a424246bca1905fe2bda469cb59143255bc5a348778d1a2dea165c31b055731cc165427785560aa413b81dd054d17c62f88b330a462d222f8c52110ed07b62f881ed28f9230e34d869d16850aae44b888305561cac460d0f3239e473416780c70261225e15382a9022a043c05490f291072fe413bc2771f8a216e63690f284ef0b3c16682771d8920d64c5838113190e8632386d70742482c63742e7a9e21ac41734827a6be104a403c68718391fee61087868f9b3aa474245a18c4e1682350c6a10c821f32227c7c92442113a3e6c54926411ece29e8a3311051e5603c807b0a8205fa3c7c9750a4e26423b8d4f301f643ca3aed1112ab51d2e259932a84a701f403c82528ddb39749694649842e0bca31ec96b0bae53ca286c10f2da112f60fc90f28843462ca1c82cc87eb0c6c16643a78a820254a2a435f8a820254a29422f807608ea0d4d31308c100ee0a18067035606a4051803b03c607740ea8067045e4cfc29f811927da0dcc34992a4845f06a405181d50f2e211c40893b10c7900ee03381ab00ce00f435a81a90b36525401d80a303aa510c2c48b930c7906a6033835f0f2e213c4048847102206ac03583a7035208bc1a9835529ee377c0ea81dd03c601f49d896a3004e5b4423a8cc10ae22d5a117c0990c6e15047ce922f00621084032822f0e750e9e2a0933f02325b021afc06703560d7a047c491011d0d7e033803d0f2e21143f288470f322044035835f09da3a540ea93b1074d0f961f685e2874f2d141d38b571332583456f435f8b36169c033803d0f2e211c3cc841b00d60f4c19a83e5108e0d7c1fa8a371d562bd21fac5290a461d2c5ab435f908a43ec4268711158e226444b8ce685df52c488041f5a69607d49b98062845f0fd41fd939e82971a1cb5740678476050c1178797109a052c31b850f02961e5c4278809045e01ac50b806706be12f42768b5705de55bc6c244bd8d2612f428682ef1ad9143667b8b4e897b367c6b9946913f10d7e117814b142e33e4033c06b0c6e1e5c42386930a721bf488688cd00ce13dc1af8145137651a4645435f993235b4298915482971e5c42290fb108e1a4c117841b0d1a166c2d3814b00d60f4c25e850d0c9218fc600835f2936) (ReplayFast.packedGroup 6 0xc5a0b2ce1f1ea9020e02780111cb2314c1b083ad0836020c7f8816502a2009407880fb1f7606242c79051181e1a9c27f418983060d840039171079a0f2c79d8dd1207a134c0658453208248342888741245a4d240a7840f05be0884480418581fe0d8472c85ad22b2303c27083cc82a34ccc027815118a50596008804f06c20eb462985412cf600440278c5306c23372041c011010505461b091228107013c629807b01fa0d8466e804f0239004609a903f096e1e8c26684c5207600442768083083605440c280071cb200d4a86871b0f6e0e141c4835906b60fb481e904300fe57bc32c859f208a406c72985dd2365004609a903f0022106c0b24011826a40fc266903b030a12dc00387a31396010477080352a1a1c6438d92490f6e0e14008835b207a1f24b2a84d309c641042a681271f7506163d183d702a349847704083826a40fc0a8808282cb133481d84290ed63d520a8c4fb07a6133481d84b7000e0fbc1f68ee1208600d4a86871b0f6e054420e874482a3001c4ef85f30711020e09a903f000e020a09ac3e700db118ca434007800e40fc2bf87a3062e001c1f3903e80ab15fc81f4007800e02cc00384750f463964770805500da3e5c3b5817923c218dc0a8813508761ba42c08b7c82a3001c0368f97008e05e43d18151032244e427b81b082a3001c0368f970ed6478431b81791dc2015481d803508ea1e8c72c8fbb082e0fb48209043031604d421d93eb031e064c7f8903900e6054432f903682a308fc13296b2826b47840bc876b0dd61b9497b82a680db3b8402a903b02723eec0c884e3285e009c03683ed208604d4b4f80d4826b3b8409c8fbb0322138c09a8055207601b41f690431cb2201c72880d58cb24112036d2751fe20f5c3e48e01162240f423790410a2215240a84055800e39641b080551f2e04e47dd819109c60f8409a88072b161bcc82291590cb2410a02ac36123c20f8426693891a39001e036903b000e3eec02a80c90326035477081391f2e13341b083e11cda34748b083cb09b6163c3aa40d580da40ec3d1913c80ab01b481d8185000e3eec02a8f5501aa1e8c72c87c31dc204e47cb8e0f207205940d7930d247a058c0bd85770b023fc4374904101f2115c39e903504de090417a821c82cb01b481d8185000e3eec3e18ee102723e5c266804f1cb205942bd81ab1c76047415385bb04961caa0b2c18506aa001c7dd87a300da40ec3e18ee102723e5c707903900aa3d5406a8e590362058c0b792031fe203e4a12904108ae1cf481a826f04822e22003c4e325563e5c7aa92751fe205940c8813101e201b481d83e11bea1f24820800720790616036903b206e197432f90450af2410a080c3e1207501b63d1810107a60f5c0368ee082033d54214837308ea21c411481011c1e09ea080cee10202088c0d48e568203383c81c8a491dc2014c06a80710f46066c0b18df10e4a0a649ab825904de1f040c481851f763fc408091648337383c81c8a491dc2014c21480d500e21e8c17287d1053209643e0805d031206148208fbb03363fc2172c8530aca28d213dd03900f601f403f95bb1fe240d422482e5121d08a64388ee1206e3d5423080d388521ca442080d30cba088c114901b04f64112438c3ef10e1292622c8457208a4ac4820472f88521cba438c7a300d90fde1fb92968f4702fc72c80eb206e1e8c1f687c7079e58948ac47c787da138426d915a8f4703b481f865f20851d168b5903c88c31c74230427b84f640d2351c68d0c4e1fe20f6c58901323e3c23a81ec8ce31a8c18686412afd0ba631f86d50db20ba43e387a10ce221c48dc45b98df618046e141bb8daa18fc0dd95b08863192c85a427f85b609fc03543f98da219ea1c9c6370cf50ade158823a84ef178c2388c948487162436a86d924de19d43e341f5848609d40fa4243a9ee409c6ef418785ae4504171410d850a1c1a025d11f009500e635582d7149209da007cf6f17de500c15b810680131a0c00481e52c990026370800f001216e412191671cbd0026368800f28721274341867d0d0a106c31a8223183a0e641c98ce92c561d4c3b6805707f2095c3a28283007210c49b080090f061e8c0c3810c87f3110411f87830eea19749f887a2801f1a0c9e3849d0c6a079412a92270e0e003c1fc828298db01746e2449d893a0794b6e4c638da2524c8e3449d98c601fc05c80c50356018c5ec83990939318e31a81e5087e170c1cc806b2db9315eb188402846f18ac485920b046d313e29f81192d0107f60aa93531a2207f2626ce7d2cad0d7e31b949f06be5b42624d49f00c531162909020907f1a7c189883e96ef15145bb4421a872568c16a959f039210848c586b12a6130be18d91fd185e1ac4ad182d525c254c2617d1fd06360b5497082cc98530b5c355806b16ba09fc27d827696bb13d4035456f96a62d042b78b5d16be2d0473b886a8adf2d4c5a0854918522c5c2418b5d10de20242b74b5dad422d72614c54916ba13ecb50945d1669308634e863f2b0130762e186df0d11306e1868ace980f1524a5c92be980b1a1c0834bf98b6a2fe476785c91da92fe61ed83d91fc124c6498815e8a2b12a428a4bf180ea38325f6cea52ce12fa6a3c8d5885570c6c16a82aa97cf007407482e30da20da48f5803081d31b4401f8069017e03a48ec845097c3))) (q (ReplayFast.packedGroup 6 0x290c12b426d96262c749748b0e849346dc57c41db823e2e4c15882a5252e252c11e824928021824035826503b62d843ea8b5a83b701ac11e86090492500413288a90c961a5435b8847108a47fc87d80532066076cad68b1a83b71a5435b884d103e424478c904f04ba00cc2f581da84cb192c4a18dbd11be088c8198f19209e2e349f792ba849318242cd803716c62c746de864b0bde42448198f19209e09746ae411f80d60a9c026826d023e092453695d08493047c13682a704920724026901f0da20ddc1328427053e07944ed429f80d626d430594011fa608ec06b4265854e09240e4806b023e09b410289db047607945a88a1916be2d946de89110a4e15ca08fc26d054e09240e4901f04ca25ac08f837684cb0a9c12481c9009a0b2414f84cd059253cc30482a7009a09240e486d1203e55247f3826d252e276c0f2826513990b2613682a704920724026901f0da228b4357844b1a121d3a136c2a70492072480f81192d4609b408f82e0853f407c368829e823f0a9c0e486d1058e047c3588e48823f0d7408f42c78da228b416382c91f923c6a170c2a70392013480f86d1053e28b47e48504853f552413dcfe70a0909b603593a484931dcc17c423da03e01ac4938297265e2cdc13682a9054e04240268249047a07940ee82f305f22a24305940125d603f40778f77019e00ac856835904f61dec0b189650756428c4cf897b0aaa1cbc9748cf084f70aa417c80fd054e077402696d118cd09b60358b37265e407c5c980eb25d62a7a077cb37265e03bc71693a72a5d064e182819284cf17ecb274213a8e22044418880f21f6189c320944b042651e492083150cc50996b1b897a84c709fc195875484b719042f69594848714bc759424182e25b2a0dcc399037108fe64989bd02462ffa114c63f180d087643496a0835306a427d899a82db106c0b64207814e08ba06ec03703ca03720f6c3970a7a13dc2768e95023202a439593e52bee4f5c8ed95b2837f34249f241a989ee264c34981ed02861adc42290fb035206fcb50961313ba56244fe41bf873a13b44e989ed0a7a18ccac489e313d506a60a184ed040e06a443d89ed0d261adc42290fb0de22134388884723fe20449d880f1119256c478e91b903763aacb348487037e0b842a68d5e83531a4c0a186b7108a43ecac186452d42081c423815d045e0ac40d489f4840f1a4c0a186b7108a43ec27689e92d4227ea0f6c4810a5613b40a1951b01e215244f641a98dea4c3c2a284a908f6121c1338784834b2abc54e840514fd066e2c885c2832714cc3188708832331841d84189842a0d7a0c2c63f0a8218dc0f6418185fe1e320b2d5db17c64f920a8c5492bc1053e34794ce824f081c17492a0820352dc04d94c10f6503c630f863f27910356103824281a714e489f40c397be001a044c58d0c8e0222045c28906020cd411182a7052e075473c82368113189410382a11759017e1e0805506720b8c2c9805f000e0ac419c84d300f601f4037807900fe185c7bb8efb20b642a480580d104c6138c0448fd3216a060c07c845c8113031406183c10ca9017e1e080550672507c8e680c305c6164a02ac4f51b0600dc5b28b2d16a256bc2788b5880a7190431f8b60800f001c154404f8b8e192a023c2f12315010600e8414805f11141d54011823a013415340078082004472c8047000e00bc81d804f099a0d840a88c5329d214e4319844f2ce6163c828402f8022015400387a324c23b84029845708aa4104b2a903c800f02243d192611dc2011c7aa802f01a2001c1e983e707da0f8402f903f208640ec38e80d30cb240dc70990448113011c7aa87a324c23b840038223011240fc04583d307c241fc214903a8117022c81e8089207e1e8c00892611dc21f24b2a84eb2082115c029903b009e4e24629408b811240fc11187a3002201049308ee1008e3d54017856508aa022c02983d307b640ec821804f099a05440c28c5281131e8c0088e5908c60f9c12d857c808f1e8c00880411cb2557c3b28637008e15f481f404780221e8c02087650a72557c23a804709ee13ac2668f32808f00443d180410eca14e4aaf92611dc23964023903b00a6115c8208575226d011e04487a300821d9420d804706c20f840a883b1004a03c407d80fd1f763fc40c4818527fd022600887a300821d9429c955f1cb216046f04083a7120a62029c0410022159400380832a1a4cc44294041808205e47aa4041829e040481d804f02c600440b781a503563fc40208fbb09c64aaa020c57f01f2060c77080d100a601c4003903f0082410c044924901aa049c22a84d3207a0f8c3e44089a07e3b8401780d1000e1c9438c926b011249f481e841b07a60d8c14f87c881ab060c0039249016e1f045fb925b04b20c4415882df065240e2020c02f000e0f6c020841b084640f493480d4829f04041fb903a820300443d1926102c6001c7708e1f00a9010693e80d11c31004602083e70021020e3d1841b08521d947aa4041a07e0044080804126023b82020c0070f46014c06c950d0e32492405b8041082e06cc0d89041030206440c7819308ae3eec7f8831f2072483407c8bf70c260c444dc8545029d0106003816302f20592008c011000e1e8c041903b00823b8428084d3033640fca8687192492138c7dd920d1fe205bc136419b8f46) (q (ReplayFast.packedGroup 6 0x14e4ac48399132e050c1d1440f875a266c5e1806b146e2e844cc43ad875a262c31983a90a7213f406e840f0bf621e2207c3a909fa1be4207808b147d103e31989ac875b0ea406e898f075a263422d83f789fa00e21d6c4f9075103761d484eb081e263406e898b0a5e0eb44cd868f17860fdc51b803902862efa207c06b07ef13c41d440dd93320eb44cd8143075203747578ba114f612740d58a3681bb03744cd43ad89e60ea64c983ad081e180401c84830bf6265c1fb85e50be22664a55883910120ea42b4440f9332103c213849d1302105c31983f7131a1a3c2f883ad007a261417e878d104220cc9e283730851109e213861f1331109e4ba83f7131a1a3c2f883ad1326109c4c38bfb060600e4a67843189ea263a213c40f07ee0eb437d82db0d9e586c33f9450881f264c63d83f70be2109c207898e885318fc239442793160fdc4c683ad09ea00e44c992471321108eb108ea4882f18a4315898b093a26021fbc3ad07ee13bc4c743f793260fdc4ba852d075a13ec01c89930906103e114899887ef0eb41f1c4fb17c10eb64cd8993075a31ec68c8990875b266c4c983e3007256241d6899687c717e424180f113310eb6a2683a98a8e26421d1c9e313310e3616b8a3287131b8c517438580d6288c61443778b26163c6804241831e09021b1c10b14110d7e159934286bb14bc3c343398a7e0e3211cc30104710cce2918e2e863f148ca40431783061e2a0adc61f02b50c5634e8cfe847318ac11c42c7a03e362a124c4fd00d507ce47f86792311022617e808882d31b3c045c2d709fa13cc0024039863e07cc01c800509e60c7c0f98039000a13bc567869f00d62be460d8168807300e40458965161d022e0f98acf0d3e01ac57c8c1b096e022c0b4cb150be21da42a38b1281170c7c0b481d501162c5c0358af903e6306cad28b190d4e2b3c34f86f90d9e17949448b1a83e705a40ea808b162e00e418f88ab0d562ea416b919f0e422c3c3de8109022a043c1718b190f8a12840f98897198e2c3429787fb163507ce18f8039233e04245d48b0f09e62c545048b12838f0b3416781c7058e56620b4c31f1bb205a4586808b162e2b3c0358af91636582431f886923fe1cb41d2416982d22adc0458039063e3764567869f00d62be460d8b172c1608147b08b1a82d30c7c6ec8acf00d62be4180828902ee2c6a045c06b15f20c7c0458dd9159e0c5c58c8169156e09240dac3010ce105a618f8039011637640da80050d522b3c455843f17c22c3c0358af902d2127431a81f3161a14bc31489b715ca1b4471e41b5854e022e18f803917c201ac57c816903ca2adc0da808b0bca16dc2fd8249052e39ec62185f128161af2045c8ab03c200e40da96a300d62be40f28ab706020c7c5f08b0f02d23c84586852f0c621b6c3d88249011624d20dac1e5156e0c7c01c8be105ae001427985f100d62be40b48c1b121505a601c831f0d1e2f84587403982d22b3c01c8dd9063d05a618f81b5161e05a42778b1082d3281c0b4806b15f210dc78f41b580d62be45038169162a14b434793dd00d62be418682b1140e0c0c18f8aa70c4e0c5c58b416993120c7c0b484f9161d05a6503810b0a6201ac57c8303063e13cc58889090fc61ec43b18ea1067a05a4a928ae4807300e40da8627162d06d60f2957c807301ac18f83150bca00e458781b505ae13bc00241b595f2281c181831f09de13e45888b15108624dc0da855b0d3a10dc29683331d264c8201cc06b15f2281c60b87a906060c7ca6b8a71159e079401c8b7c862b01ac57c8a070606075418a81e5162e2c6c8e4852716250c5618a8a50863f2c7418f8b0d00d62be458d86230672281c181968486730c7c5868b1b0c462c740a1806b04760ce40ea82e5108e20449d88b17178609248644339863e2c6c58e8143006e2c5c34992a31d2a26a218fc06b163a0c7c1d48ab704920d7218fcaf906be281c1818339162a2c745e1831f162d0d7e58e835f0c6e127458b822f014e0b94426850f16350d7e55b8b1d0492050c1aec62b21922c6a19cc565163a2c54758884f101244ec58943298c424c1a18fc06b163a166ca0086271d5e0c7c587852316250c7e57c8b1d09d62c4418f88af15c90c7e58e859b28022daa18bc58f0bf60c5cb03964d2afa18cc55b8b0d063e13cc2778b15161e120443086ba863f17ec35383172c0e1b8c5cc4317959e1a7c18a806b03ca2be41248ab7061a485a18ac63f16350c4641086c885d3036c22b8c6c85cb029c3cb40398df20b5c27c89f70c7a00e2170c58d26710b2690392ac84f70c4c093426d871e3eca11ec3a30a7a43c4b1341db8b6a04e47d683d71f4d047e7e38eef02723e6a08bc091055a182c0f0961f203e0aa45c986d10c12577487885af04f50386029843081230424035811f17260a940ed86af01221794305803701c2045c1368b0b16a22cec9db868f0a461f7c3f0871116ca43fc47b8ac9093a2cb208bc58f0da236543398a5881c3047c048860b03b61b445c984c52bb9024608f8b9303b61abc152823d203e1b4416494d12aa657743448d091ac63474a0089e10a0a045c31b829f04ae024407082bd2c71038635780e1078e4baa08bc6d11352209c1be8117218d0b2608f8b9303b61abc152901f0d0e0b2443384ad0956563a164c6870da2267214fc63729ee) (ReplayFast.packedGroup 6 0x1c8439d4017807e078c12a86b1002e5a5414e807d025a0b4c31b853d13f20d24132429d84aa005c31b853d095648dc358803f22a65a1c8ab80b9170e0a7498f40178956095491b86b1007e454c03484ef09d60ebc1a784d1022646cc8ab80b9092e46cc00b82a50c16119a1a7c53f04e313ac5be407d80fa14fc29b8b7c80fb095482b85d1007e12ac035827109a223b4152807900fe407cb3c8e5f00f909c612a803f095601a4a93806b246e0ebc89b826589de13ac37f42558dc200fc25583c5078e459c8a8825509a21c841718e33270d09568a884ab007e1b84a9386df00d20ebc12a8017170e094c72182e284ab12ac01f86e12a4e01a41d791670d062f4c0ee9285270e0a9404c874a807f13b401f40e794de590201fc2ad007e1b7c82b863700d213bc35882b109563924a9c84e30242039c169834f022601acb3c87c500064a5c303837d07962cdc13240e79c9247142f08598807f048407393651a121ac401f905701ce1334255859725b245c471c825504a2132c22383f72cd5079e86890db07ae3c5a073c03f20ae138c26684eb0d62132c073954905a60d241fb81b281cf00fc82b8595005209c201fc03f00d213bc1c84069a25201a482b863503ca4d94687406989da1a0c0f380690012457c894876b270d01a6004863503ca463201fc03f01ce01a2233c97b0071027604e84f10365027604e95a2889b2c2c50c8c7716b102761f08019003e009404e89a508ce0a945f5409d804e02740898d1c853712cc4fc82e30bc1027600c915f096604b4358809d245227e41718e271a5d027600f8027004a34248ba959f05ae00648af93590122459c04e80090535027629c86330966009c00c86b11c4e15f422683cb019602fc59b96bb0139140615982e288cf16cc7f3407d8c2e01fc03e807b08ce226c85444ff8c9200f2270cadb1ab61274ab944b797aa00ec5e8447b8392532c8b94473abf6508412844618ac219dc1ae409d81361c1c04e445da622202c4a9445b97ce45420a7c95f029d115620581430d161e5c42384551516116c1828eaf0c4a4d6a22dcbcf17ad115638085490a8e0ff4acd8d84888b15ec162443b9cf2448221bc0fd02de0042218c4ef09f62ee2214c2fb25dd109e34685b0882f2dd401d8b78881f5a8443788092add0fde99f8c4e848309040b88f6e87bb1a346e543a98c02159a1d1c52f177d0e860d4850685d3077412b42e78306391a112c1e51bb1087691f924e829f187c0a187970d2618fc5d09537109a5a348e591f504be14cc38882e90cc1037618995d881ab0e844cd83a31c120e641d0899b074637644c18225029e035410e80dd132a189c173868d130e26642c48af50db6260401e87a1278226121d1c225029e03744ca82e703aa47244cc43a18746089606a89930a4226420a7c0d501ba26542fa85f30072266c0a784fb0be1053e06e89950be6266c2f3899704fe261c2fa803901aa264c313839905ce1a34405886909ea263caab814f13062ea44c640d581ba265411283a9044a09244c3821d01ba26541cc86f92c7626144cc863f030a0c2c4c080d5044d089606e89951332162410e86270732266c2f9863f0d2606145d18225130108764c583dd133208744c983a109f20b9c06e89950c4e1a343848813131a50ec1fb421d85ce03744ca898b0a560f7410e898f09de263427a83ac843b0b9c06e89951316266443b821c87430e841eec0dd132a189c173868d133617cc3cb8e292a0226421d0c52f09f226321ccc39914f60b9c06e89950d1a189c1d083dd1326103c5ae94cf131d103e1ee81b2874303744ca8627073229ec17383a113350f7606e8995073229ec4c682e70746266c27e83ad8b4200e21d4c5f507ed0e8e06e89950c4e0b9c1d0c5f31d5d0e664ba80dd132a1a340d4803900d6261c1cc85f70f2e38a4313878f1e490e664cd81a900d6261c4ba80dd132a189c01c868d17f613e44c942e787320b9c0d4898c85cf03744ca82e70742266c1d1898704fe0eb21d1c3a905ce0e844cd8399074610c21d6c5e7132d0ea617383a113360e6427e83dc87430374103899485cf03744ca83a113361a4cb6c83a1133603744ca822f0752260418082fd130e261416a82e687530e844cd863701ba2654a73899887430e6421883a1130e12dc1cc86d90dae03744ca83a3106a44cc40183a909fa264a1d4c6d928c10e8e26982fb130a1b441808981060625d406e8873151a264ca2f89830d5637641c682d7198e0aa21d0c0dd132a2d74614827f05b6263c4c189971186128c1d0898505423d948f443a181ba265415381d5074226621ccc399007203742fa8994873303744ca803900d6261c181897507322f844c6837f0db21b5c8998869074607542d488170fc20ea48cf898324ba52621d4c0dd132a0dfca3643a381ba265401c806b130e0c0c4ba839917c226341bf86d9055a04244cc926d094a26421ccc06b130e0bec4c2830312ea00e436c86d701ba26544cd85f70f2e264442381ef10221f6c4c78699131a14fc74a89650956477206ec39901ba0ea4035898706060c0417d89751302261429d86350ace1b4489f8116873303741d4839913362f0c4c08305060225d40d58986873313f41d440dd881e03744c783ad13360ea41cc898b0c52235427b898c873303744c783ad13361a5c1d4840f0c66))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c7fd865d1fe50106039807523e211b402084351ff6194413a8ff30d8e197c7fe4041801a11b48f8926301be05f421e8041013d003605d82af00de3d24038807700ea3d74023800d1ef6378c902400d80ee01bc03882af001a02f47c4400d8176011c157806f1e9201dc03881991ef60034269807700e23d240cb8f3d00ea3d7409280a5016201dc03885c70bbe4e3c7ab400d855e01c403b806f008e3d240cc8f7b0176065c79e916f1f0a39b47bf80af001a366c31a93c4815f01c403b8075024a3d72006c07100ee01d47ae800d015e171c2ef85d31eae3e1c15a859f03ee3d4491982190e323d9c73182b31d8d02f68b783208177011c157806f00e201dc03a8f5d01963d24064814c80df011c03780cb019211b419780bb017901be02382af00de47c4177916b25fa377a177c0c705dd02f615791f100e201d46f78047017a4c2c1958ddf0d56209a05ec2af22de0dd2037c04726c201bc75680bb86a245bc157807300e23d2c1c48f4c80df524c023c2af0692011c05d864d00dd02ee039807100ea02ec06481531e863fbc17a406f855e0d240238541016a01cc038807500de3d0c7a5817f042a49eca888f4d068a02f419883898dde3d1a05ed51f26da509a037c349210e0abc038807500de0bc43658f5880df192403780bd01960b1a037c155055e0d2484380b500de5b441d3838880df4914023c0b500de01dc038807525f23d747a48217042a054c023925118923dec7c4912f06410d268b5834886eb01c403a8f631ebe1bbc7ad4349a6da0abc03880771e9201d47ae82f11ef6054c038807700ea3d7464a855f1f120c863778f8485a30a9426742af813201cc03b8075055e25644b483491fb6153c1908828855f01dc157807300ee01c421682d10f9646ec4b1434980e624f44b48e2b12b10c863fa89551ce213bc59942af9282208c49c424780e601dc03a86f90a760d241908c430722378412383751ff205d427e84f317720aba1c8c3210df23e74a71807700e20dd427e84f9075626a47bf43758df20c847ce916a86a3524ca539100864301dc03880750da2498c1a88def064237da1a8d2cf24c50d2603880750692498c96892cf1bdd0d2616c84fd069213cc5dc82a8869304640848c430c3a13f41a48039113222b445888a7060214bc1da434989fa310c039807709e62ee40b78349087a40121a4c7c91e910b6616c824911a10c86a538c6285d350a493142d991a201ac5ae827f09f6231c45e88b104ca22da168c07700e201d42168fb71fb50ae62ac82f72161013615c8b631bb2467c02686ab05ae407c36882d903ba28b416880fb1c9200aa16cc2e905722d8c6ec919f009a07ac9fd9173299a1dec35582d705b2225a174c2b916c637648cf86ab05ae407c36881e106ee28b442d42b986422b1415c82e510a21ec418082e9060e0a2419d42e985720ba401b81d505ca211c3bf82f3040a20b2190cbc305d32d6c5b086a505c90ae66178b06853b43b441e82b883e30bec57441ed83da00ec053869305d20a7431782230b3607c4acf806b2b460b540ea95ed09da17a48898771151e2a8433b85491d6907c60f6803b1a0a0ba20f6c2e90c5e088c35a81f106420d2405382e5108e20441a8853f0b36046415681d50e5636842d4809506e607b48d5435185d20c8429f81f10446166c1a7c119198a0ab21a4c3212db60ba2190c1f1053a281414e8dd7140507c614e81f100ce0b9442887b1140a088c9fa93d085d30c8401d82230b36567cad182d509d20754af693fb23fa042405382e90be218bc34982e51d5e444c2f4884705fa19dc3ed84bb0ee23222174c5f10c5e088c2cd822f014e1ac4190959f00d6568c16a81d52bda04241fa82e90bd20bf43cb9443108e19dc3ed84bb07823222190c22f053a0ba41808a050d6a08bc17483010dfe0bf4053859b1866421c57142e9814e17c43178eae853b058c033862f053a0c1405381d51d5e14b4acf8b0305ca580c428429d82c6019c05383050c5e57342968797108e20449d88b5682db05b40ea829d00ce18b405382e906420c143ab432185d20a74508816d03aa18b403380a70a562dec50f83010d260b943b386771a822972174c16d03aa0a7403380a70c5a0ba4515869305ca14acb0b87670d72213c2a18585143e2024aac83fd0ad50ba603380a70c5a05b40ea853316f6287c69483030d260b94b0b8767109e150c2c288092ab255bc52d429d88363544a94829d173628e420d868b06861ea4a4a880a853b18c420d95291aa254da138c32118310996320852884ab190422e41d3a5224542073c6d106e901f63df804589da13bc0018b93008a14fc08c817f013213b425596410f8613ac24a803901aa1c7c2718350808b0464276806b0956590429f84ef09d6000c730807b09da0b7411d807d008a1b440a9825504ca0ebc0739527143a093c9b693f910be484c2af81d30ca2333a132c4eb0a7e12ac31b80990f9a28741744045800608ec29f84ef05ba13ac1958c851d1609540228637013228749fc943f1bbd095627784eb0dfe540a022c003065613bc16e84ab2c82058c2768223075e039c0228f6d033e494c778407d89560d84b204069a09a411c1ec8ee2807f36bc24f8aa8802f407c23d802a800713b400b803f00d213bc35884ab00fa000c655407d87ee09c2001c0030c0e) (q (ReplayFast.packedGroup 6 0xf549c387750e764b3c9f882e70e85031611c83c901921f24018814d05ae50342828507018a37e4762814a818b053416b82390a0a0f2406480bf018a1f2401893e9079a562c076940d00d60b4c2eb85e103f243c4262817124560a54a008867009206bc0b18245146e076c789865d1e31091684490831ed63bbc08f8e1e8473503427184db05a608e41e39151043d08e68b883cb0062032c69740ed829a118c6f48e390c9e0674076821f89c64a042ed965c81db01ac07684632cf24bac2bf902484331ce42c781ea833b4e743fe915102c24e1c15f87750ea24b3c3a181832572391a0a6c19d0432503471c8de90c9e0b8c0a6806b2cf20a6c0fc85db00562454882934c8433503471c8de90c9e0b8c0a6806b2cf20a6ca7984e7055246cc153419da6fe06720a6d109029a0b320cec97b05c608640ce8605079a0f2c06283771bb106764bd82e3281a45642e785d71cea58fca79819d09ce04c210cc97b05c6503403586090c16163caee85d7271239d4b1f82972cf21cc466e804b27b5084e35585d50c1107dea0f847283b31a343478c2c834b151c2a78c34833328fc3719606832f2c8c1c08b3082eb4b2c55f4171824243c2061c2db04fe030a0b5d5db09ea0b720a6c4e70bc1037e0b380d4817b02f443f867f0cfa1aa49c888e30df605341ab830701be03540b385e70bde15bc01c86350b7a192c1f980e082cf2b745a18b55024623fc2a4867909ad053637d88e310fe1aa433e93e3054e092c71d857b029a586c70384c9092a25ec4b9414d90fe0a9c125867d1c761aa447184fb0af61bec1549203024b2f748b183d081c3038483c865f215d038632c865b20e5037e27e84450e6902f647180e0817709149fd40b19666120469640a589da029427b8cd4814b13b405284f70ab102960b18075028a402471f8e4109da01dc16a8353068e5a54809831318a230ec613862d182901de26c893300ee407c44f88f5112a259c4a285ab114501de03b84c5014901de276839d055a07a40f093ed0dce545c5b1869b09b224cc87893e529d61b8427b8cd52a9e1564ad480b103660b5435986890ca6192c6de90d900ee3ebc7c6932102ce0692058c93309b20e7427b84ed0ab233540f081e921e24f94a7580851ee9029627b80a516a2151c5ac40a5822613b41ce84f71266553c08d8ea509b21564052911f21ca25dc0ec84132b52192c6de8c1d1b72436475e869121ba069499083050831029627b85591266553c26c802907762d8c052869b21ca56a43258dbd1d7a276c40a9320814b13dc152834a80ef02146fd407589ee06ca039c00d042501c63478dfc80df0dcc1fb40418c3e202a006c00d0082468c349800c8083211c8ff807700ea3f6c465400d85b2229c0378041014a21d418188d100e601c400688ef09f213cc47088e50a62042c25184bb0ebe05aa006c00d05b215940d940a580de0c0c468807300e20294751816b117a14c405840a58ec21ebc052889d29ae01ba052c06f06060104468800d05b201cc03880750d560a2411c82970e6e1eb419d830705ae522c800404180822344039807700de02944ac80bb166602f43ad91970a3a13bc4aa40bd8082029403789590a4e0b6474189288177256416c8929060601cc03b8071094a0f0a058c4f91161029646886f900de01cc03b8075016220ac41487a10fea02ec05280bd0a4e39c428e80df0606187c33540df91a20b6448f84ef124502f616c807300ee01d4492895f060644b4a1a89130a3e14cc7958938814b01bc46886f9016220ac3b1800d05d20b6405e8925014a294c49c40bd80de234405888290fea02ec40c82d900e601dc2938e710a3619b427c891f0606187c3fc40b180ee01d40588fdb017701cc03b89631ce214744a684eb12ad02c603b8075232e02c47ed82d9125a258c4b783030a4e1a8a058c7f70f42465c46886f9001a0ba416c807300ea18d4058892d12c60c0c8968527122e445c529853712822534347934e8163234403b80750c3602c2037c00d00ee01d403787f310423f6c448406f91a20034445807300ee39c428e888709de2222020c00d05b201cc03b8041110a222c75c806f0fe6220441088d1001a08944478e871121010616c807300ee010418189251d721fcc410892d11a20b6403b80751d0e186c49580b184ce231a020c52d05b201cc03b8071008224943f68eb8808314b4468807300ee01d4751875b0ec2465c3d78eb9008208944af943512c50106020833c815f1a34a2340a580e601c4181853302d5003646882d9048e0032037c30d00e601dc75c8717052501061868904801b003401e806f05ae01bc020807300ee01c47b880bb200901be020800d00ee01c403a832b00de029446c88f9061a417c7bd828920fa09bc98b40a5801a0104037832b00e601dc038830b201e05c47bd406f80e601dc46d890d125223f417e92c90f3e1fd475c89248083003403980750082236c46c912d0f321ea47504041808201dc038807500de243411c877d21f62064933891680df0104039807505fa0bb43cc87a90f3a208403b8075067a3f6c496404180de010405880a5015e02ee0ba919e814b02c405280ae81630c3499640af91fa0c2c47c40a580e201d416b8f5880df0d4402040478d4e516a020c00d00822e2410f80cb29210106020807500e63ffc8f8800d086a) (ReplayFast.packedGroup 6 0x295a0efc68d0d1e2d7c59d81db80ee004a0e9c1850029074631f8ca6839f06ac04c8637091e018c7348367166e28ea0e0c2fb117502ee320869b0e124c441ee8e3126422074418818d0b9a198c13480ba835f4dfc39f419d851253220cdc06b002608ea0c8c63f0317209443594ed1191058657e8ce50fa612e20abca3d082e3cc4794414d97fa2a8a0a5c397089104c6107935c825b0f04009405ba89a0634315825b2b22097c145845700b60c62094c5e70b0e0b94426881f277d045e37c84f3177228fa082c3950335040e2f1934b1bf103fe31f8d6c818314e400482c4817303fc009801f05aa162c05c80c129b503feb4980ff060e163c35780a7002617f400f82bd2116178a07fc0a7002617f407f86df06be1cea07fcbc3006e040c009801f2b121abc07f82d50d6a29dc51280f3143d040e00995892acd03feaee8013003e0a94ac4853b073e3934b5f40f3ac0a340a02dc40700b501763199396801b003402e40ed801a155a06dc00d26d50316006921e81770034ace4069801a1f0202dc00d1b7d008e00691e6803f0a9c2c785fd07c216f436f801f0c2e1abc1dd8023223d007e2fe801f2b1245ac854805b215a163c1f085bd21461b8c20e8a3f1659016e2fe958907a6163c2cd83eb07be3becaf8960f2146452c9ca8f768047303c154401f8bfa007c31d858f2b120efc1dd85df07ce001c85683d30b360ac41f083ef0b7a428c77d861d082a00d4854835b083a1e5c1c3884d0f761e94388870d0e463704331401f8b1e00dc2fe958907a6166c35790b50bc60acc1df83bb07ce3bec856845907c2583c85188fb082a00d4a0b91812151006608788c08007141c0018508802700e4007c06900b6004c942800f06c2503403580bb0032007cb3c8022803f004c1b0806b281a003c02d8069003e036c1e592850176087a00fc01906c2003c94280bb281a273c028932680330d84007928501765034035801f003203149a386f306ce0b4c16785db05ae48d428240c5801e0d84a06806b018a036e0658367078e251a062c361001e4a1405d8cbd0032007c1e5858f0eee000c10c8f448177503403582e3043a0b4c1b3819c80d3004c0078361281a01ac03480bb025a040c9a387c90d120d9c01840698d061a1c009800f06c2503403584e3268e1bcc03483670bc2163c16687772c2a0b5c2838c590c6e107a02dc013001e0d84a06806b00b6165c0e783cd07960d9c27182d280b70094942805b0177138c034d347019204c202dc0250042006c0078361281a01ac02d95e30762447c15382d70a0a4a048b3803105061dd400491690ea5016ea12802506c2130c26691670d120aa410e8031242a0a0c3ba925906ce391c14081d2801f1b441b0940d001e01a402d821b2a8e041407e81550d120ab42d9965280d3003c05d806908e2009400d901f0da20d8428583cd018a415c0ef81cb03a23a5463440c5804a006c0c895e281770d8480f86d1281a045c6ec919f039650c46e34069804a006c80f86d106c20f2c1e4955303f212ac27394f32bc60ec416b811718c1003e1b0940d001e02fc1e583c900d207742df406980061b4402d80691c4e292a007c361281a003c0648327299a055c10b805a801f0d8480f86d1281a01ac05d82f9018a0ab4670923b020a055400740c586c2024480f82d7233e08942678bd304c102ee1b0901f0da2503410b8215019a016c00c80690d1202ec16b919f2d462f4c4b5874f065902ee1b0940d042e016c034809100321b441b082ad225246bc05d8cab0eee0ebc1e3853d089d01a680f86d102e203fc8948a4a80b7407c3688023805648ec993401380b600a4013802306d600741b4801300621f141b68fe7079e032405f8e490d5601ac28285070a6e4fb408c81ae8027016c1b6836b003a009c011802900d6457c009947b1c923f9c3e29637042625ea009c369004e008c16082bf1c921b443a892150506378c1b387430eea060c0098e4680b74dfc0a680c500d603b402d80bf1bc60f2c1e486d109b613741dc8e511c4e0af4269806b1bc60afc16b82b1012250042da81e701aa076c789845701b5016e0a682d700b6045c062806b2cf2016c975847108de114c0a682bf057a03b416b82b10252134c1e38069009a2fe42f7809101b7052c772800d03ce3b3478c818b01e609ac95480db1c1e3bba0a5c00d07b60f5c06c81e72092434c0ed8fa7031609ac1044129a81a0f3428285072b1a142c684814a80d301a4238846f08d20ac426983c7009a2fe40b08129219a172486741619e2a1724789412985be0f640f390df21aa04a483482f1203203e49b3932926d104a613581c10c22217202dc14d018a0afc15e80ed05ae01ac158836707960f242e384d309b613740b0819d22b241547288e2700d209e411c805b1fd60f64768405b82520f6402d818b03cd04a6a008f1280b7015c1ec81e721be41a422f935d0ede1c148ae8bf100b604a211cc00d0562433c78490cb1fc209ac22f818b01aa016c42c416180d603141b383c909ba136c26983cb0b8e053415f82bd01da0b5c158816104724a044e48e5104f20914701800d280216d40f39065210641240c584570382036c9c0424587ae0f542da8ee51e2e4ecc0c584571e320fc4773935d03821c149848bf11dba036c9858eee84731f1c1e441618ffa1de43a8916702c2))) (q (ReplayFast.packedGroup 6 0x2d2c08acb4f001204140cb86ab022a37640f1818717520cd400982d7035e467c0848b3116460754847411583162b5c00481050b360cd43558ba91bb2467c16b8115112e061c313829702ea376c05484f32c7e17c4183843b06022afa0d7c5410c6e026427e814d26f2133a0cbcad70317062c00480150d1a2afc5768b4f054209ea0c5c1970c4e062c004830d0d3e0ac4346833516462d3c31f931124de0bec1028aed1512377a0cbc009020a0f8c28f818b020a0c3415883350be21be45918f2b09fa0cac0d7913683170414004818b0a5e0f8c598418b88360414186869f0376065c0c585f5007213f45a48041090254120cbc00906e60fdc0cb418b8c5a166c0c58aed05f6158c992418b8d3e166c2b18b4f27ce18fc0c541bb8c5a106c00480451662065c0dd9133169e21a4b0441bb820a17d427a8038829f1a3494141258bde00e2082cb51024a2f0c5a5814f169e2d44082823b05ca211c4088143276207547fa80091d2a065a0a7cb510d260414092823b05ca211c8ff8811028600241948b4e824b2d44082814302ea3c745a7410d861e0d02082c105021a2d44094803a821b2d44082803b0b3600245a68125021a01aa092cb51020a00245a7803b05ca211c40880a7276206145d9410d8d5e0b541e08896820b2d2c086800903562d3c5a881430f2e211487d884d0e2204145a48abf0376079a086cb4b020a0024086803d15d904360d58008820b2f0c5a840d385aa30bc18d86af038d00160098004801f079421f82110c6a0a9c0078c03118a085cada894b03ed003e01c806b001e308a040cf731fa1004616b84fb25e10026125808109f60414313824b002209fc04084fd00121a342f88a0f16024f7456b4011820a092c040801101a60b6c5ae86fb09f613f42f883dd1006043454c8d9d05ee470a086c6270d1a1a6c2f3825481a7092c00481050102004406984fd0815002612580091852020427e81b2820b00245a540d38d1a2c0456b8485169902060a78b5114d601ac00980390012283c5a58b0116622f1c56b80d506fe042c8d894d6808332b45a44009824a079431a931b0012528426c912909624394082801300d6046c52384c717a6104c2ec8b9301ce1b0c96c4009824a07940a78011010200246018d830bca18043858d6f16c636f46d5868f0082187c4dd8831040a04343314009824a020400486350472034c2f8806b002600e40088b0115ae2d241868c0c847301ac0098c648103049412282390072004c035825f048e0204598425f8bca17bcb278b4c81031a3c008880b10d2049412582670102351460f924119690206347847f06f60e8c217828501020b0a125c14f16a108e60a7823909ea2d4211cc24704722cc2123c61f0c52351a11cc125180609140a780110d1e202c38488690fba08e43008a9d16c6361ca3c8433134d08e631a91291ed204241b988b3097d04960a78b510472004427d84f5024a56244f295ab0be2091c3478b30848f2cf44058869048e3674b508da8848f1a845a441258472091c27a84fb05b609fc27e81250551091e11c84fb09ea0044123851314ba2bf466684331381091e0ba823909f600441238bb514f234b431589d10685091e0ba8239002218a427d8b31082201c2122d40f1a5a14cc54042398022087e035801315ae2c040ba8177169d053e10f814f00222afc3159536843f102c5e3821389ee066a0a7c2130c4e053a10ec37d2c464822109c21d002228941098bc7043713dc009414f843a004c1098bc30022053c51284f71505053e5e1814f192e087417288510f62086a10ecbc30439084e5e18213043b019c5a542139786053c34582e5108e21443d88213192e2a5cae195a104373a8407e8cd88427084c0a782e510a21ec47508aec8427029c34980110c4e289452f959f03aa1d72107c6030571053e0a7806705ca1a4c6008b4e829f00440cd83d3041e257454b814f1b49083e01b81e11786276c63586d1002256aca9b820f04765aa4ab5840a841f2f0c36895a32bba05d412d804c8023084c5a5820f00222d420c5c8130315083e5078303060a087416f806704360a9c165820f19b5086e03382e5141e0c0c10e82d50d26300466d401180222c041818a0e80230874368821300d6283c16d827f04360aa427d8011231e1b0405e421d941e0bfc57642138426119410e8bc303ca087c17f8a5d1c122a7210fcc5f1c12326a10ec21d14520bfc5c2421d85fa0c145264213941e086c1098bc327122a6c6d5830305b6336a109c21d0426283c1818b5127120b6c580421d941e086e1828abe8427407c36886d703361a4c01b8bc3028607a40f089db05521adc42388450fb647fc87d95ad0426162c10c8a0f060a2f045e689091341084e5ed83051531083e17288471022050c0ea93b1041e325c54b830305563362107c6d705ca211487d884723fe2f0c0f08b850da256b463595dd0099079e0a182fd23ad03f6acf81e52606567c16a95a309d203f40f3867f258a004c08e84ed1181079eacf81dd09d203f401582d50c3a079c165842105aa568cacf844b191e0b8a0f3d59f03ba0794a098c2905aa13a430e864b2c62180c85a8e970e4e3f9c32082b881fb567c0f28c2903ba0b54ad184e90c3a03f407d811329ca504c2109231191e0b8c39381e704133f9c28141e7a93a0c8c0d8416d82da) (q (ReplayFast.packedGroup 6 0x13c40cd4067802a03cc275800900ce006c3138a25008603d44b040ff8042066a079c21301e6019c17288470fb60e644ff94df157503ce03380f301eb0b9442887b12d6103ce00d859b00ce4bc431782e5108e58d403382e50d263004094804d0d5e0b9442887b114ca03cc183929a8087148c512401b8036010c5ca822f05ca211c0538693102203d415681091c6e002207ac1d527622e7a021c0151739006e36c86d70b361ad40cd8021042608bc0f680a705ca211c408815d02da3a542768965023214fc0ea83a123ba57dc19f84c30012006c39581eb073e32ccae380430282054c9b6929f0a2e43dc1198547176d006e00d80252bd200f449840938c5a1702046cbc3158900c662a95af184d008e07a86df011a095c05980f50dbe0234128931904ae024ca7b82230eea0b8c3b6805704ba0cd41a3921100621d0c9d0846b253a4b542298022811b1b7c07a808d0da203fca54801b298503fe059820c81eb0acc17183471651038e0108090817f385c8d0409180d6004c0488c2a816b004c5bf40b189f6004a056d52f1c49026e3469344812b068c368870305e613fc0c4408183ba597a032c06b055210dcae8405da1424274288900280a33b642888f0680970eac02887770a7218dc4a44041a3fe20442c4815b1fe900fe499819a804313ec01084f700ba08bc032803f00120e5c29e84ed0d260204ae1804b2346211c422815d21f6025431b809b22fa11d4223840121ce010461b409b95de46b462340958d26468c42287e51c52211c04d95c30d1600244ad8157101601044bf960d13dd020627b84ed0ab201740328021072e227cac486331826439435981e103d208f487887b306e23c8422a83ff0f121a2202ec4f700ca00fc0048021072e14f4276954f01aa01dc66a80ad05d6025430e8637102a0204346805c812b12a42068401088e11d42b4847d10063144520915517fd019627b89330a7a0e5c08c84d1095e12840d4802109da05940b1803f0012156402587951b42025404c93ed1d2a072403288bf015a02c461d8c5117fe2de434682fd16ed02c645f80b11b26324c5ea868d05fa20fa058c52102463f7ca4788e909ae11f47ca8fc11236116424380f4815b2bbc625859d1b1d01961178eb1108a213c3f28809226a36243f38c46809733541178d9a807f00fc27b8119072e02d429e91e3296e026401e403f89ee0084276804b0c66019411786930286366c01f86b681031c2440587e9100621a404091c314821f9c5494081ab9636d2032c4ed009618cc02e868d004206ccaa786370c3a01944058080809714f40258397298a02b42689681055a31a40e48c6a815b0e5c63380ad0052276c010853d072e13b405883e7088d02c6368935f0e1e1aca056c11b0a7a53146848ccb0201012e025807681370adc3f7404b804213b4349822f02861adc0258d9b007f211487d81432b6200fa025c53d072e5314368802109da562407186b31826439402581e926be1eca040c80311a5019636c834d14320c1425b815117c901766dd8db11b262a540a8404b8232044c02580768093192c06b8dbd1fd90086024848f004206cc499802100ba012424783970a7a04645d48e9509a21bfc3958685210e381c2218da080430174024848b09220e5c27695a30236044cacf82d50042227c1fd8bec804307acaf6802104e254c202ec049091e12441cb853d09da18dca6283f72d02046c08984d900ca13ec0d9959f05aa03f40ea81dd05c605c43e283fb0ab258c41a5820f216217a46cd4049809218dc04080490c6e275c04b80b30a7a0e5ca62939f04365a0408984c50f8a0b8c16a81b2809303fc29e80b100ba45249ce80bf015a0124499809a815b18cc44f83970a7a22349e68111015902c68b380b0815313a4acf82d5015253ca058c3ed02060e5c0a5807901fe14f422386e30dbe02c42858855037e142c03c8866820703fc27b84ed07a202fc06481b11a0a06da07fc0ff23c502c627d81032b4602c41cb853d020a275c02e84490dbe180c2368b972739041672e81192abd040e27b934b1cba06da058c0b101ff459c8f0814a81630e5c29e84ed09a2478c34086850d0e5a7c1df85df2572040c9eb4081872e14f427683e729e901068fd8c9080130454580806b020a13d40408105022e288c27d80090b7213f459e85f101fe010429480b1180d01062f88175187a041416d804081ff03fc31f8d9e81ff17c42a480ff0fd220142b540ff8a921a74aa580fe82eb27c44f389d5090208a44fa4117822a2c02040c10509fa045404089c1022a02046668cd70a9200242ac8117020a05d45d4919f05ae0e3457e81090bfe0c548584175822a152400481051812048c7ef8c5f0da226d47e884fb0d961b1457e963b196a0ecc1c08fe28103041461482db01aa2cf456b80418ab2048c0208080822f041427e85591b3627cc6c0811519b2041461482db187e50643074115822a045c5a541698d4e1be40b44117822e04140ba8267157e0c0410f4117801204141f18187061a1a7c0ba81170b1e17ec13384f528a22afc0208b311646559c180893a830f062c56b411789fa045a0bac18b15ae061c19a8b4d248219044368711032e05d40da8abe832f0414004849d0ace0ea459185e5120e00e20c5c105002613d40048105233e043c16b80131bb21aac460801f030f) (ReplayFast.packedGroup 6 0x2bca01fc2e5108a43ec4268711014e2f1432092dd156500de01d803703c207a45e182df0da2407c01f8041009a1b5c172884d0e220ac4a46825b066e229402d8ab48083086405c403f833600ec27b8bc3007e2ad457e862b0086002201fc19b09ee0b9442290fb109a1c4442391ff014e066c5e189712a6e00fcac48053009a4b74ad68ac6807f00249cd87f080773ac400b8693160a211487d803b15e20c2c683403b802e066c01d86d9001207bc530403b9c52211c00b868b0076504c5939501001100ee00b819b0d16008459a88a900f2202a00dc19b002e006c5a98bc3158218ac020803b14224eec18295368077006c00b8b5317862b04315803f0be254dc17e803a80832b0431580210be254dc18282fd142200ee01e8aee803703540cd801700362f0c0d58a1301e61c4c5a0401b833613c40cd84f702861bf406a801700362d0455e8b2f0c5600ec56a8b45116a1a4c3cb884521f657d40788f1d28ae06340d5845705160a1c506946901d9006e3cb88470fb6035400b801b166a24240d58a1280371e5c42287e501aa006c3f3800880371e5c42387db0dfa035400d83652ace00ec56989090356280201dc0b905aa014ca8c401b8f2e211487d819b0bfa00240299596802f023c11780a705ca211c408806900de0df40ea93b11c52010403a8009095e12b401d801b0d16048400b95b92ac5023e01d862d045e029c1728847102201a4037837d03aa4ec40208075095a006c155807f112623c448c407f85aa2f4a037c06f03aa01fa037c03b045e0b94020801b108e2044053862d00de16a203fce95008101d61178041007618b405382e5108e20440cd808f00fe01d2047c53f1d2a47744b2407f8082341401d862d014e0b94423881100d2028c0ea93b10b4616148f980a7012e01f455688f1194901f616a86af0a021a2201dc04100fa00ec68285f300fa00ec1728847102201a41be81d52762025c03f8a7d22aa31fa03fc07d007601a42f982e5108e204410e407d80d201042f9823b05ca211c408807d2762075474a837c80fb01a465d807d06fa29f40ea83030936573a03ec0690082006c03e8d3d0d2e3a6c020801b00de4a92020c041045d01e62918008808301a4053859b28260b944238811008201fc2d181d50fb60ab4084807880ff01fc0348589165501fe17288470fb6204405384611076024a03cd3b7001101060208069163d0106004807900fe023c0ea85250036407c36882e5109a1c4442380a7025201040f78d7b1aca16fc87496a4811f0b944238811014e4ec459c407f80f201fc00d84e50c4e0b944238811014e023c0d580232b3e2ccc0ea81dd2762168c2c2894f1fce12046b286f50011023e0f88afc80ff0b94714868b2ac6002203cc0690c4e0b944238811014e1a2c1be81d5276201e49c9880a80f301a41be8079014e0b94423881103aa4ec436c809c80f3029c034862705ca211c408837d03aa4ec4714868b00120aaca808a8506063322034c22f00d2066c01086b50036029c03c80a9011e2f74ad182e5108e20448ff838b00fe38a4004809b142d023e1c58027004218dc2a08099135e2f640478dcf01a60b54152867b0da23682069c371003a00a41718208815300740138029004218dcacf82ad053e2f74286809901de52a203fc6210b124ec40ea82ad0c322f72034c069045e029c00d863729cd01a611780790336008400d82e51c521ad403f8069012e002404d8a850a4604a40f7804d07822a4204dc5270d26026ca348b388137026c4e24097ab3e13a40694069833602a424785390036008435a822f00f201fc07f80970c6e01a48b3844680d300240cd82e5108a43ec42387db00360dcc03480fd2b3e4f840b08d651a2a322a054c6b50036066c117807900fe066c01085f105ca02a442340ff8036066c01086b5045e0b94423807900fe020431b94a901fa0fa42f880a9815256e41ee40a9801217c417288472b46108405440fd8036075417288510f62211c3ed8811014e0dcc2d285a90cee1b5407e84b919163a84664407f8c6e150404c84cf09ca01fc0e780f5825e07f4015407f85aa18dc1fc82d509ca026403f960b29ee45b41c9938729264c3203fc0990a820a9450e93f9244a377a03cc19b0042006c17288471022029c31b807900fe407c9b282531c2a07549c393b11232375c49795a326660d5488e40a982121f6c9db8c67013b322c8aa8a8480d3027408e8c5a8037006c01d82e5108e2044053806901ea4ec2034c069003600ec17288471022029c158859b0d6a567cad184e905aa0754af681eb27f64a9c00381cb0262416c30186af015252fc19180ff0c76276476240ff814e416c2e9905c81eb0754acf406983da006c01d859b0336567c395806785aa06ac27b934c8037040c0828207045e0b94426871125ba08bc17288510f622134388810303da159407f841b03360f4c103810500ce006c07a90ef051219143219187091204343e888a100d10416081822f05ca211c8ff8067161210e45714103956a006c08182072679040e0338ab2820314fc1a740ff845e084c17288510f62211c10380ff15fa3cbc57d40ff840e03fc9e98ab881ff019c7978abb251a4a6a07ac2e510a21ec46a14067845e029c2cd801b00ce169c757406780ce00f42f880ff045e0b944238811014e0df4b11849881e7)))) (q (q (ReplayFast.packedGroup 6 0xdc183800902a6050400781ed005621f41989255257209f46ef93a1008613ac151809b080a18fc8dc92010749010e2c4862104460b7c04d863f080a38aca7f908520ce412c2a9855115fa010c1468d7e8057005c0248003035600dc0a986d11c0a0c9401586b1010214ec0d586370132377c0a6848d166e4e72040c00f03da16243108049060e005c0aa8009028218fc04d8405045637ac25081cf09ca2e2a015c00f03da162400b81550012050400181ab1c0a00ac04481610c7e08ac04d4049802e05540248089000606ac4df804880e7045431f81c28093005c0048141000606ac702800f03da0bcc01d814b040a1624024802b2c8a20a43fa910701350126252805a802f005c17a4045ac1204a200bc003002e13dc0484017800606ac702802b0012000c007801703360124022803a8093003c0f683810135011608b819d09e204c200bc0030356003c0cb8307001207b417c820500761624b228825105620a440987dd0f621f3c7fa929510760c7c08b8afd0a4a1014215865f0681000e00480490006003c0f6803b0c7e005c0898405033a0e9408d8825008a204c3ee81b51666505441d831e802f00ec31f800f03da151c17c82051f7208c2001c0fd0006050402485210a8e00ec00b961110d20574af5930f010201ca001c5470282000c715803a800714842a38141012a01140018115031a1c5cb3e40038042000a04ac155028201ec00781ed0176421c37f803b0636025410d81d28177151c08b95eb0fe61fd4410886f007618fc464920b0ded022619c80128103101475c94bd2bce046c0228b3280e70454022811680cf08fc853405580ce01ac010805480cf1b4437f80092d2a015602480fd022200c402d4049a03e1b4431b8541013241c42729353025e03d4b68814d0092122c24882c700aa033492182731bbd01567f789aa809301ac35f86fe805702642a0863703fa1394097802b2a760242020c0670c6a01cc024805509ee022405d8251040a019c00480c10356092c02081cf0076163407186350c9605b40408615021a045c07688210d1e060205dc0890092019c31a805509ee002403981ab0182092c2c1809b010300ec9d0816d080a3eac04080f6811301cc033863500aa4d940d681a7174e033410a82f280e7019c0f281cf007616340248067018218d40b68009077a1a6c1f085c50bca172c40d881f23fe21b417081c90a9e0452024c1cf0c120494024405583ca019a024c06728de092c0b6864b1f6201ac98d93891f9a079416a896d00aa03ec024406780e6180cb1880670e0605b43258ec080cf58c403981cf0dfa00ec0338075011a07b4108808901c658ec04e4073832e07b4b188193013606ac07980e304461a340e78335017606fc0358c2f00ea01cc1c08254832758c40e781ed0b0e1a34035809b011a064c2b0825589ee016a0c9c813032606ac0884067ab3e1cac0334015802a07b2125c06b09fa30e402d806b09fa06ac123c0d502160442122cf170cce3b7211fd0ab0a22401a11ec09b033a023a0f9c549061a07ca11dc5210a4a044a11cc3d3070d00e61eb8038845f0f6c01c422787aa00e210fc3d9007108762418038843717d401c406780ce01aa008c0110025003e80f800e8433118c71a407789f601da10bc52314410676202854f0591049e0ce830b0cd219d4093421380260592108c63f044d083e5d792b2841b042c06a420983b6308a0d8c43301a90636b50803a81c7038c0d84151861a1ea419e40e381c60634010806b0026054406a809d011e01e4184807482a30634275815081c7038c0c6c1110a62016a0a8c03b0c7e05442f8802100d6004c0c6853501de14b4034420795fe0c3456a41f795de047428a80ec83e3151cab041ef89da029408280691fbe01ba018c36301a9005e00b803083db005c5af4049802e01220efc01703bd076e00b81da83a3005c0e840a5802e029203bc01700ed07ae00b844c83d3005c27041e7802e08fa0e7c01716c5072e00b8b908393005c5f441c7802e16aa042c017010906fe00b88d68377005c46941b7802e24420dac017171d06c600b8c0a835f005c4e341a9802e124a0cdc0170aa9065e00b8476831b005c671418b802e21220c4c0171029035e00b80d6830f005c9ed4175802e2ef20b6c0171b79059600b8c8482c3005c2b6415b802e55ca0abc0172aa1054600b952c8297005c56d4143802e2252098c0171acd04a600b8c3a823b005c649411b802e363a08bc0171a69045600b8d3e8227005c6a74111802e2862086c01714fd041600b8aa48207005c60840ff802e30c207ec01716b103ce00b88ce81e3005c5f240ef802e312a076c0171901034e00b8c8c8173005c48e40a9802e2de2053c01714cd028e00b8a54813b005c57b409b802e2cb2049c01717a9023e00b8b46811b005c5644079802e2c2a03ac01715c101be00b8a9280d3005c520405b802e2cea026c017150d010e00b89508083005c02080c115b5010600b8d5a807f005c00a958716bd00ee00b8b64806f0bc4a52401b8a72233200bc0171d62213c404913b0011005e00b801b006e2d4c5e195f917422d5a01bc23b033600ec5e1868b05ca211c8ff8037007e2ad457184f70c560bf457e880b0a5e2bec8a6958916121004a168b06807f0b9442887b103362f0c01f804109e202e2020c08d1a86) (q (ReplayFast.packedGroup 6 0x2400180e3001e035400d901f02e200ec010808902ae009415488f3007e041c0a0822d00e500fe0078121203e0eec62d4025801e407c87c401b801e009467083391996003c012833900ee07b401d858900420224004815f03de07440fb40179872003e02a81df007e0154007806b05aa01a400f81cf0c821a6c27495a3008a0b7c00b804d0312006c05693112642117418386fd2272442404c403f80aa003c03582d500d2011416f8017009a062405685e500b6017c01f4069801e015416a8017009a4bc202ac103008a01a4189800f002e0b7c02a81cf01aa01ac1e082a3009a062400d80ad01ba4c44435868f0f2632fc0984069801e005c02282df00aa073c06a806b078201340c480ad00d203fc219812880ab190403a404d809a011416f801b002e00ec31f808d013601540f6409b801e108416a959f00d6005c00f864b20ba3a640e38376811b00ec31f804d001e01ac03a83c1039d015602a808c80eb1a6c022801b002e02b4046805b00ea0bf434780e48133055c004402b805603c2040c0c72351015617e8bf2809b140c0d5800e808b016c04e800f00d600dc00b80f5015a030401fc08f03620442015c5490125006e00785f10356038a00bc017001e01ac00d84f101f9006e02d801b013612040158217001100ae02d801b0136120401f80750056027418980750d3e3114004402b8006091a00bc01b0136044c007808f002e07b4015824b01fa1204114803a802f016c0078ae7002e073c13280fc8057016c251803f00ea1a7c00d809b0226020400780ad06ba1f643f087dd21f6215c01581bf013a06ac96b80fc807f016c00d809b001e567c0f281ed2b4604240ea908f007500ae0c8803a80370204004803b0c7e00ac20080990c6e003c035801b0e06123ca14820b106e02cc8a1401b80360264056809d0222016c0a282ff01fa151c055403195de0bfc082401b801e18dc00d8055001100ae0048099006200ac08840318c6e003c00d805480570264071800f006200ac0f6803b0c7e06fc831403181c602b40188b3301a6151c17f9119009900c601f82ff006100fe05687f9007e465c0a28044813318dc007806b0356008c7ce83530132133c004838b17b2100401d882301f902661aa825280df01a40378fdf0145018e0ff959e805701acab580a72b1202cc0b68a30802f2b9c020400f80b6003c0888079001e038c1068017008600ac347890b011900ae18382f50282003c07180ad0d1e237200bc0ad182e1ea40e583030679003e007811300f200ac00b80ad00b61a3c0e0809c805701e405780f700760c0431f81270139003e015800f015e00ec03180fb093a07b4b18818480c700ec009800f2b1207b408a8637013218fc0c2931f0bca07d40e5850b1d4e52a433d81d5091e49e403183730802391208ac03b01f7062c03c808d0c7e049a015c09d001f00ac00740af815e03ec04e40af815e01e2081c63f007502be03a80af0206044e04d852f00b5040e17d82df0656059405682dd1d123102057c2df065605940568103015e061c14b8c4c815f0bec0568223093a07b43eb869f07ba02bc98888650f221e8431f829c82070b7c19581650be2040c31b849d263e0b7426789af0c16500484c4103830e0bec0bb803a815b187c01d40a7891e06e2021c043011202b40f6803b0296000c0db85890d1a000c071878d0ff2208487d820f0d3a023a021c0ad029600ec02180a7015a07b4346800301c61e34410858925660814179830703d5029e00181b68087010c05681ed0006038c0db83dc808702b401d810315fa000c05381ed01aa010c57f869d121204363ee81908207000c08183030221040e05681ed0d1a052c00180e30f1a2084434803b0b12083c34e8043011d02b69c482dd03ca00ec31a8013015a300c10281cf02da040c18395210405040e0f28635015a085489493890206000c17a8a6d2b8e44c4161410383ca082207ac0f501f700dc04840f7806e004a07ac08901ea0234071805b01821a3c0e7803b02b605b496d920b137503d61e0809081e7406486d851121a9022627784ed01122e4c154815902321efa060c08d060a044205dcf0d0a223c4204ad5ad007502262768012809b0ccc28c814500990206347805a806300c4577404595de51cc06940378012000c01e84f1001e00ec015823c801f0024040805b0a461a3c3688003007a2e940f480370f1a1c443fc881921f600ec0078015008a0224081863f0d3e46e418395ad039e163c35682f311f609dc2f281870cc50226004808100b6148c007803b03d200dc34787f921f6582403a404581123084022408998422bfa01bc6d1000600f45d28037002d003e00794e5002e00dc0f4808100b61a3c0048523001e0bd418380170006539404481872241022631587f9297643ec57f944b025a073a007c0090102016c291868f0006005400b86d10282003c044911b00260e3c13680970b86073c0c381d5012a0c0411b4095851e2bfa007c1550006003c211801481130554004808100b6000c0078015007607a4009911f1be64d0c3ef87d90622073a040c003001e0054b1095c11d2a076c03b839503c201ac87e40498282528c004404389e2024200ac003002900fe2919496806f0c0403c402b8dc6000c01f401780060232007c6d11c0a2e9401e40038076005c00181ab0092) (ReplayFast.packedGroup 6 0x37a011c003000e00342ff8019213209fc97e906f0cbe0f9c84a4007800e00c40068037212658a40114037806200349bf8ef1004200e40369094804700349bf8ef100d6425411790990eb239b459b92e6800f000c0118031001a4dfc7788089006e424c0039095045e426427185fb078a3f2c68e886301a9001e00c8023011200340188037212600ec003937f05c601ac01a80211c5a1254220803f0082163c940404181120f14a84403f801a3db483781d7205100ee00191d303f606644904037804600c4006937f1de2008401c9095078e521a011c031001a4dfc778801500d600d40108023011217c401b909300722c1c5798a6916a900de035802126da1572011c6f32c6e008c8494035806a00c400c85c7001a4dd4029909a806b000c27a804f0032171c10085c7000e00341f68219006a426c2e49098806b001c01a85c9215a383c32e9076806b42d470780e080330064004403180d6005419540238072425200cc019004200c401140198006006406380cb0042157c006909727f22eac5ae8f73063a25947e885f101aa048c53981f115d50066001802100322d749fc403180062d7401093f8803b13d400a4019818e032c010855f034a000c0069097050242cc139907500424fe45d5827f12ca17c456e8ad90cba25f2006c00300322d7413f95ef0032003403583ed000600640358021175600c427d92f1000602f400c400d8006006437d830706ae03ac010803701960b1c5ae808104ea0a4412c827f004a239c0358f7307c20fb410c83ef07a23824013801d06b254fc630809f0b360aa472d80091cce030c2128b8100ba019c02b8035047203643da87b9001a036c85940378006006437d830703460094473806b06ae03ac06683b7099e0a62018c00300321bec183835701d6020a012c385000500660018307004200943558013059a0b3c00c81f909f625ac9bc83bb2d4500660018025060e1aac16780030032004c27a838c8033000c00986ab003e13d427d82a7233e00644b540259a72000c18382f50552005427d84368043000c27e80210062009400a8d3880430084018c24900050086001802500420cac27e80148043000c15380250042071437c82e30af6268c374402b89fa000a012c00309fa004a010c003054e1be401084fd26fe0b8c2bf857b0dd216dc2dd846680430aa40018025054e077437c84f909fa4dfc171857f221a1dac0258020804b000c15384f30e5604cc012802b146e41ba015c2b3033d009600182a72a7e13f4740800309e613f49bf857f08ce1d6497340238a9e151c59f40219352424a00bc567007900560018017055a005400284f300d6004cae8801b82de06ca00bc0030da2005400286a91c92407c152801b002e000c00284f3007a2df200dc015000601ac00284f3002626d425982a5020e05540d9401783c6316a00ac00300d6004c0328be114c5003e27a8003801e022400a800300ee00149c44003801e005403b81db0006061c14b809105ba008c6f240158006008401280150316052c0048017003607b4346800f011213dc11d81570ff218343f284d502350096010814b001207b4346800301c606a40128307006e12a42a788eb02820bd40e540258042000c0d480e30296002401581ed0d1a003c04494bb004a024a010c01b0062003c00b83e107ed005e048800300260cac30594010046003c0448016803700ec0208003008600fc00780210112008c00d94010c1602d484c403b80060104021800f004200ea020c00f004202240028003030e50043059674807f003c010808902320014154403b80260caa01bc00f0112023a018c02b0006010c04e8003035e065c0f6868d01c622ea015c00300f10096071814f03d9008e00182128037004c39f812101d1005e00290988007003c035807703da0224001801700c6073c2c382d512ca025c0c4802102ea038cacf81d518ad005e00182d5001e01ac03b8017095a006cb1886030c9605b485a401bab3e165403e401780060b540078965012e01ac03f800900f602e405281428007003c03580770042000c011802b002e010401d8197039e009487d88190129005e035800f0112000c3598023005601dc00b953f00361b4442589c30ffe3172012c00f011220040dd4017804601ac00b800f011200ac01082ad2ca204cc01280088057003c03b8021006e0ce40804023801e022400186b300d601dc0138c59095e3d14015802318b900ae007806b004201dc0cb81ed0006073c2c38f4503aa58c42d18817101213dc257802701121acc06a80e3007e00ac201803105fe55bc08e403f8da2317201dc00f011204cc06a8021032a458c0af966f001207bc0ab81e701da3fa4577402b801e02240378104804b055c2ac8085001e022406b8f40800701ac01280370006003c01080a1011201dc62c813303da005c06a803b007e011404980a90056048c0ca8f40808b038c0078089148a200c0dd403f806e044201dc00f00d6000c012803700420212012c0030037003c035802100ee065c00b81ed0d1a035408080248007003c035802100ee065c01d801703da1a3406a80890036000c012933f1d2a0ce408c83f71ee605c40ea810706e60504004815704763adc03940258076038c0128aef020a5994077402581c600ec007808900de009408e966502510096207803a8007))) (q (q (ReplayFast.packedGroup 6 0x2f240388bba80b700fc02e807b067642047cc8e7d2afe1ea4019863f0cae202c6c18bc90a5e2eea027c03505f6013c02d802b002e2bba02dc301060600ac515404f85f60c040078565009e00f456581f31705013e01f83010606519cb53945f144d012663c8c4080734f642b8402f8c7e2b7a003c0ab000d00b60458006805323cc0034023a4e6001a00dc06b000d00660278006801b0124003400b806a00c2000c007009e0004001c57f0269000605c800300b2002c000851f0a7e15040048173006a01148b782f500360064007937f034245ac006401b8102020c240801c8033525401180191016006c25287a9011e02bc02f89b300b5008e346868f0cde027c0ec84b5013201e405f8d60803752542a3860c800300d4000401980c6029caba4001800e002c00180730152016405c804900d2028c02280012bf6010c0fd91d30052165c8a8809d055a1ba408481790c3a001c25085f1008a02a49608a7500fa02c47a78eb318f2012a000c0070006011402c80870152002c960816300e602e4024803d005e003c7b980390036063c04d940300ee114406786e90002194403492c725a5000600380a3005a194431c839b01aa007403e80190046018438d928f1be2000409c8f38807300bc0078f73000601cc02c80a9010e194403485e313623014962946502fd00be003800300b202a4005803d008a01cc024845b0dd200e43288007000a0f149bf800300b2021c0518073017201a42f1840913624e7401780b68073001c001804526fe002c05180b900360ab43cd807d0071002e001807301520164034800b006a407c04884e50126500c0aa86ec8017001c051800700060164039804900d200d402280bd014201fc724800a80ff09340be400b800e000c02c806900e6139405480970ca2002c152810f010e5a9412781cd25a5002e003800300e602a404b805900d200d40228049017a0284272914101720ecc9d085f119c208849a0800902fe01fc0a0800b0112003c05d40a1a742028205ed39f2c923e7205dc0d50da608cc590408980ba002c01cc0890176089c01c8f0281773c0410f90c0811342dc77f822f2171002e224800b04660222017c02f02fd02e62c780690172000c0548073006a011405d800508b6194463885e2817700d42c780690ca2021c1f291d307c211e205cc0070116016200fcabb15a6007c53a87ea804f138c01340b7801a002205ac08500b9009e1e683cf004e032409b40b3815a1524052404580ea0112058c06315a62ba40539658815f02941a040118022081a001c1690005011e0238002815b004459240ab802205aa054c01127f1029e00896b8814b0044afc40a38862000a045c08b0005028600880e6813f0044213409d84c6000a04dc011048102660088a38812f004455540958022293a049c0112ba102460088e10811f004438a408d80221cca044c01112f1021e0089378810b00444da408380221d1a040c011127d01fe008967680fb004469c400b8022002a03dc01116d101e60088c8680ef0044af9407580221e02039c01126d901be00886dc80db004494f406b8d8a000a034c6a70005019e0088b0480cb004457f406380222bf202fc011196d0176008832a80b7004466f4059802206ca02bc01116110156008829680a70044581405180222c1a027c6cd0005012e0088ab480931b2c001404180222b8a019c2a5000d0076020801d01aa000c008804f0f06001c1528109009615942f88571100a1d2409d813f00a2012474f8147205a1b2c01981b31cb6058c0bd817920221ba47be818301f21874068924d046a021c394872524be02dc095814903e20c5a028c01b05e9013e08485650be2016406a880d0ae1006e008801a803b010400e804d85660ab2024c01100910076008801d009600d469c8fa11e02035409c8fd909be004c85f4049806a34e200ec04b002200d400e82f50aca4db496180090092151c10390be803b0074001404b8022159401a8781008b004472a4043802200d470840418006004406a8041006a13d427e8b3f16662b6458184a32312153c00440418022000c01a8007000a0054018937f008217c4599871515de3c0406a8b030d9a430410f84e31fb204e479184c08083000c2798004807f000c04484fb000b0014003403b80222b3201bc5f100422cba01ac00305ae001a012c21d06dd00862798002803f2aec3178b348027151c004401180060b6c003400d801a0044009801f043e02ec76d401fa18a144480a4013845e089c0284011802208bc1138f0a80233c4410f90ca801b091480b803901e5001e0018007002613d40018007001a3764154810f00261aac46084bd003e17fc8ce88b907760b42006c003006a001c01b802500260034010801105524e240848a7509ea15bc313803b16122bfc2078a04807731dc5058fb5141900460018037000e004c355801109ea220a008c003000e004c00f8010806f000c0588006806b000c0038021006a02c42f840358006001c010803516a6189c0128b03002602c41548b33021213d459f869d2af247bc17d87dd15de06445ab40358006008400380251606004c006822509f60a5c56095f90be239e44854023a0f642ec32e90b680333c14775865d1e01001e00380350032003401080d5222a000c5ae827f02cd001e001800709ea00840118035001a) (ReplayFast.packedGroup 5 0x1dd400280070216005c0928001003600ac00780732905005e01f8001006a285456e830d0d3e0d043d587a70f2643eca4c8659003a005c049815300d9005e56e805d15e63bac15081390575004eadf8004802300b404b4007807e00140848007225200d453a8b3500220054015800f0025004601f862700c62b4c5748309006e10a2003c02d000a0424026803f014e01543ba80630be200d40038059002e007a003c03f0be2029c02a8063006a01bc02e963d1cfa4484006861d1762447402c4005800e0054002800f005600442b38058802300d42b78011002700fc0318b3315a607cc5974011807e17c40088b3f16ae1a7408691ee802300442948fb50c7e00bc1868056802300fc2f88ad500221a7c0094007800200d4003802d004a017403e80210c82192c8614021807e17c40104025807e17c4092807d00432bcc0288b5505f60092003c02d007e001c0318053006a01f47da8028800f001c577800f006a00fc17d8b330be22b6459f91ef0fb60542003c007001e00fc01a802117ea07cc6414021807e2f2c5974007801e453c01a808d15d60bec612800116850016010802b007e015401a80210be200140318007014a003c03280b3094614a4017865d08f9001e01f8063006a014c00383150053003c03240079f36003c00380951f8d001601f85f1000a00a434780310c4e54cc01f8005006a00a401885f100720294558869f061a004e009876880732b0401f86270d1e17c401a957503820c0c01c8a1b007a2d9a01cc6270d3e0c343b483410072152c2a687a90f561e9c24388110fb61d243c990fb098212ec09e949907060de433b8679094e191432c85a322f606f406240318d1e0264561803f0be218aca704029807e17c401a8005003d008601f8005006a0054016807d14ea169c2f880b10042242c033804105fa0eb2010c03f0be201240254005807e00d402a8029000a005401880210be201f40218c79008e00945604047851239f44854043807e018c01d80410096014c4818056805300a401a803b007e003c0328063024600cc3a691ee805300fc0078035009e00a431582890086011c417802b0be2548c3478d64808f003c56a4043807e00a4315804f006a010c019957915a500ce01f8032808700fc144830d017e19bc4858033805617c2014c00f006a00a40568ab103e600ac0524029809e003c02a803500522dc434f86712b0a016c5a1863b0086163c0234029807e013c02a803500520c345b784a300be00cc6c1956704862db202fc03f16de3e6c18a802b16e500a6007803500aa013c34e805b00520cecabf87b10c7e017c01986651f21017e01f8d832ace)) (q (ReplayFast.packedGroup 2 0x401a803b005a00fc2f8805303e20022000c005021201340008011000e1a3c002800d0cbe00fc001801c801b00d4006802d00b20114007807d061a0cdc8438ad919da2b42007cf0302723f72000c001006a3dcc0078026802300d400281090022004c1598017023e021405a807d2101005e00880130566) (ReplayFast.packedGroup 1 0x6406a80350002000c183800b00ba01d404980230282002403280330da5000e00182f50002002401680350076050400a8053291e00a2001c0010082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41510 : (runProg 6 (evenMask 217) (s41510,get4 s41510 0) p41510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h76 h80 h84 h89 h90 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41510 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z7343 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4906 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨Z2706,Z6120,Z2706,Z2706⟩⟩,⟨⟨Z247,Z4063,Z7703,Z247⟩,⟨(R u71 Z1175 71),(R Z5013 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2044 56),Z5540,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2956 121),Z6512,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4328,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1515 62),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5665,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R (R Z4751 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1729,Z5225,Z1729,Z1729⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5790 u109 109),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3530,Z7011,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7510,(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),Z4925,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1927,Z5457,Z1927,Z1927⟩,⟨(R u62 Z2777 62),Z6209,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z297,(R (R Z4133 u20 20) u84 84),(R Z7745 u28 28),Z297⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5573 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6584,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,Z4432,Z499,Z499⟩,⟨Z1584,(R (R Z5139 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u62 Z2351 62),Z5693,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6888,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4776 u76 76) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5245,Z1754,Z1754⟩,⟨Z2581,(R Z5821 u109 109),Z2581,Z2581⟩,⟨Z3596,Z7140,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R Z7594 u28 28),(R u65 Z63 65)⟩,⟨Z1106,Z4964,Z1106,Z1106⟩,⟨Z1963,(R Z5483 u109 109),Z1963,Z1963⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6284,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4165 u20 20) u84 84),Z7789,(R u71 Z324 71)⟩,⟨Z1374,(R (R Z5066 u20 20) u84 84),Z1374,Z1374⟩,⟨(R Z2162 u44 44),(R Z5609 u109 109),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3105 108),Z6712,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z599,(R Z4539 u117 117),Z599,Z599⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5159 u20 20) u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5725 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,Z6914,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4830 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1799 99),(R Z5269 u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2610 u122 122),Z5918,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3661,Z7235,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3878,Z7658,(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z4985,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z5514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6440,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,Z7852,(R u71 Z363 71)⟩,⟨Z1449,(R (R Z5100 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5634 u117 117),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R u126 Z3198 126),(R Z6808 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4628 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2452 u127 127),Z5755,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3456,Z6980,Z3456,Z3456⟩⟩,⟨⟨(R u90 Z899 90),(R Z4862 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5292,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u99 Z2659 99),Z6024,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3713,Z7267,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R Z7359 u28 28),(R u1 Z10 1)⟩,⟨Z1038,(R (R Z4910 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1888,(R Z5435 u109 109),Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u120 120),Z6148,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4087,Z7725,Z269⟩,⟨(R u56 Z1197 56),(R Z5021 u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2052,Z5546,Z2052,Z2052⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z6533 u28 28),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z440,Z4344,Z440,Z440⟩,⟨Z1554,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1554,Z1554⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5672 u109 109),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3323,Z6858,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,Z5229,Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z5796,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7026,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R Z7522 u28 28),(R u65 Z33 65)⟩,⟨Z1079,(R Z4929 u109 109),Z1079,Z1079⟩,⟨Z1937,(R Z5465 u109 109),Z1937,Z1937⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6228,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4140 u20 20) u84 84),(R Z7757 u28 28),(R u7 Z305 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5043 u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),Z5588,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6608,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4443,Z518,Z518⟩,⟨Z1600,(R (R Z5143 u20 20) u84 84),Z1600,Z1600⟩,⟨(R u62 Z2360 62),Z5700,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z798 80),(R Z4799 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1758,Z5251,Z1758,Z1758⟩,⟨Z2586,(R (R Z5828 u109 109) u117 117),Z2586,Z2586⟩,⟨Z3615,Z7158,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7610,(R u65 Z67 65)⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨Z1972,(R Z5490 u117 117),Z1972,Z1972⟩,⟨(R u63 Z2839 63),Z6360,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4172 u20 20) u84 84),Z7807,(R u71 Z331 71)⟩,⟨Z1387,(R (R Z5071 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u108 Z2173 108),(R Z5613 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3115,Z6726,Z3115,Z3115⟩⟩,⟨⟨Z620,Z4564,Z620,Z620⟩,⟨Z1639,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1639,Z1639⟩,⟨(R u63 Z2407 63),(R Z5730 u109 109),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3434,Z6926,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z843 65),(R Z4839 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5273 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2620,Z5964,Z2620,Z2620⟩,⟨Z3670,Z7247,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3882,Z7680,(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),Z4991,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5519,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2933 57),(R Z6456 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4221 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1469 u61 61),(R (R Z5105 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u99 Z2233 99),(R Z5643 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6829 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z675 u16 16),(R Z4659 u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5209,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5761 u109 109),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,Z6987,Z3498,Z3498⟩⟩,⟨⟨(R u90 Z910 90),(R Z4870 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1850 99),Z5301,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2668,Z6040,Z2668,Z2668⟩,⟨Z3719,Z7284,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,Z7365,(R u1 Z16 1)⟩,⟨Z1047,(R (R Z4914 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1897,Z5441,Z1897,Z1897⟩,⟨Z2735,Z6172,Z2735,Z2735⟩⟩,⟨⟨Z289,(R Z4107 u117 117),Z7732,Z289⟩,⟨Z1210,(R Z5025 u117 117),Z1210,Z1210⟩,⟨Z2069,Z5553,Z2069,Z2069⟩,⟨Z3018,(R Z6552 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,Z4384,Z473,Z473⟩,⟨Z1564,(R (R Z5129 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2310,(R Z5676 u117 117),Z2310,Z2310⟩,⟨Z3335,Z6875,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1743,Z5236,Z1743,Z1743⟩,⟨(R u121 Z2541 121),(R Z5803 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3574,Z7042,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7559,(R u1 Z37 1)⟩,⟨Z1087,(R Z4933 u117 117),Z1087,Z1087⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z6245,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4151 u20 20) u84 84),(R Z7766 u28 28),(R u7 Z310 7)⟩,⟨Z1341,(R (R Z5058 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5593,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6664,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4472,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5149 u20 20) u84 84) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2367 62),Z5711,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4813 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1762,Z5258,Z1762,Z1762⟩,⟨Z2593,Z5841,Z2593,Z2593⟩,⟨Z3619,Z7172,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,Z7634,(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),Z4974,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z5497,Z1976,Z1976⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6392,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4183 u20 20) u84 84),Z7815,(R u7 Z335 7)⟩,⟨(R Z1391 u89 89),(R (R Z5091 u20 20) u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2187 u122 122),Z5619,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6759,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z626,Z4581,Z626,Z626⟩,⟨Z1650,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1650,Z1650⟩,⟨(R u63 Z2415 63),Z5738,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5279,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2643,Z5984,Z2643,Z2643⟩,⟨Z3689,(R Z7254 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R Z7689 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4998 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5524 u109 109),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2939 57),Z6476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4228,Z387,Z387⟩,⟨Z1487,(R (R Z5109 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u108 Z2273 108),(R Z5655 u109 109),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6839 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4680 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),Z5213,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5768,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4876 u76 76) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1854 99),Z5419,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,Z6060,Z2674,Z2674⟩,⟨Z3737,(R Z7322 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7390,(R u65 Z21 65)⟩,⟨Z1070,(R (R Z4919 u20 20) u84 84),Z1070,Z1070⟩,⟨(R (R Z1923 u109 109) u117 117),Z5448,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R Z2744 u61 61),Z6192,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z293,(R (R Z4123 u20 20) u84 84),(R Z7739 u28 28),Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5031 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5562 u109 109) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),(R Z6568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4408 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1574,(R (R Z5133 u20 20) u84 84),Z1574,Z1574⟩,⟨(R Z2319 u61 61),(R Z5685 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,Z6883,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5240,Z1750,Z1750⟩,⟨(R Z2556 u117 117),(R Z5812 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨Z1100,Z4955,Z1100,Z1100⟩,⟨Z1957,Z5476,Z1957,Z1957⟩,⟨(R (R Z2821 u117 117) u120 120),Z6260,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4156 u20 20) u84 84),Z7774,(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R Z5062 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2157 u44 44),Z5602,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6688,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z548,(R Z4523 u109 109),Z548,Z548⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u126 Z2388 126),Z5718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6908,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4819 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u99 Z1793 99),Z5262,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2602,Z5855,Z2602,Z2602⟩,⟨Z3635,Z7185,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7647 u28 28),Z141⟩,⟨Z1129,Z4981,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5510,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2884 56),(R Z6412 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4199,Z7841,(R u7 Z341 7)⟩,⟨Z1427,(R (R Z5095 u20 20) u84 84),Z1427,Z1427⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5626 u109 109),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u62 Z3193 62),Z6771,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z646,(R Z4623 u109 109),Z646,Z646⟩,⟨Z1659,(R (R Z5176 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R Z2448 u109 109) u127 127),Z5745,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3449,(R Z6972 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z887 u20 20),(R Z4853 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,(R Z5286 u109 109),Z1834,Z1834⟩,⟨(R u99 Z2651 99),Z6000,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3707,Z7260,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4008 u76 76),(R Z7696 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5004 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),Z5530,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2947 57),(R Z6493 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z5115 u20 20) u84 84),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u108 Z2280 108),(R Z5659 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3302 126),(R Z6845 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4739 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1720,Z5220,Z1720,Z1720⟩,⟨(R u80 Z2489 80),Z5777,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3522,(R Z7000 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z958,(R (R Z4885 u76 76) u117 117),Z958,Z958⟩,⟨Z1860,(R Z5423 u109 109),Z1860,Z1860⟩,⟨(R u56 Z2683 56),Z6084,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3742,Z7337,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7354 u28 28),(R u1 Z5 1)⟩,⟨(R Z969 u67 67),(R (R Z4907 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1876,Z5432,Z1876,Z1876⟩,⟨(R (R Z2714 u84 84) u120 120),Z6124,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z259,Z4064,Z7710,Z259⟩,⟨Z1177,Z5015,Z1177,Z1177⟩,⟨(R u56 Z2047 56),Z5542,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2958 121),Z6516,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1516 62),(R (R Z5120 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5666,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3319,Z6854,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5226,Z1732,Z1732⟩,⟨(R u80 Z2500 80),(R Z5791 u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3531,Z7014,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z7513,(R u65 Z30 65)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨Z1928,Z5458,Z1928,Z1928⟩,⟨(R u62 Z2780 62),Z6212,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z298,(R (R Z4136 u20 20) u84 84),(R Z7746 u28 28),Z298⟩,⟨(R Z1256 u26 26),(R Z5038 u117 117),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u57 Z2086 57),Z5575,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6592,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4435,Z503,Z503⟩,⟨Z1585,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1585,Z1585⟩,⟨(R u62 Z2354 62),(R Z5694 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z787 80),(R Z4778 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨Z2582,(R Z5823 u109 109),Z2582,Z2582⟩,⟨Z3611,Z7146,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R Z7595 u28 28),(R u65 Z64 65)⟩,⟨Z1108,Z4966,Z1108,Z1108⟩,⟨Z1966,(R (R Z5484 u109 109) u117 117),Z1966,Z1966⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6292,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4167 u20 20) u84 84),Z7796,(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5067 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2164 108),Z5610,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,Z6713,Z3106,Z3106⟩⟩,⟨⟨Z606,(R Z4540 u117 117),Z606,Z606⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5160 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2396 u109 109),(R Z5726 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z828 1),(R Z4831 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1803 99),Z5270,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2611 u122 122),Z5942,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3663,(R Z7238 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3879,Z7659,(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),Z4986,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5515,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6444,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1455,(R (R Z5102 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u108 (R u99 Z2224 99) 108),Z5636,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R u126 Z3201 126),Z6813,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,(R (R Z4635 u109 109) u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5756,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3458,Z6981,Z3458,Z3458⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4864 u76 76) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1847 99),(R Z5294 u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2661,Z6028,Z2661,Z2661⟩,⟨Z3715,Z7269,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7360 u28 28),(R u1 Z12 1)⟩,⟨Z1041,(R (R Z4911 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),Z6152,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R Z4091 u109 109),Z7726,Z270⟩,⟨(R u56 Z1198 56),Z5022,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2057,(R Z5547 u117 117),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z453,(R Z4356 u117 117),Z453,Z453⟩,⟨(R u63 Z1557 63),(R (R Z5125 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2297,Z5673,Z2297,Z2297⟩,⟨Z3325,Z6860,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,Z5230,Z1739,Z1739⟩,⟨(R u57 Z2516 57),Z5797,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7029,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3809,(R Z7530 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1081,Z4930,Z1081,Z1081⟩,⟨Z1945,Z5466,Z1945,Z1945⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6232,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4144 u20 20) u84 84),(R Z7760 u28 28),(R u7 Z306 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5045,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2112 121),Z5589,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨(R Z1601 u127 127),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2362 62),(R Z5703 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z6893,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z800 80),(R Z4800 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1759,Z5252,Z1759,Z1759⟩,⟨Z2587,(R (R Z5833 u109 109) u117 117),Z2587,Z2587⟩,⟨Z3616,Z7162,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z7622,(R u65 Z68 65)⟩,⟨Z1115,Z4970,Z1115,Z1115⟩,⟨Z1973,Z5492,Z1973,Z1973⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6368,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7809,(R u71 Z332 71)⟩,⟨(R Z1388 u89 89),(R (R Z5088 u20 20) u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u108 Z2175 108),Z5615,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),Z6729,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z621,Z4568,Z621,Z621⟩,⟨(R u80 Z1640 80),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u63 Z2409 63),Z5732,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3437,Z6929,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z847 65),(R Z4842 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5275,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2634 u35 35),Z5968,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3671,(R Z7248 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3883,Z7685,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z4992,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z5521,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2935 57),Z6460,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4223 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1470 u61 61),(R (R Z5106 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u108 Z2269 108),(R Z5648 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3228 63),Z6830,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4660 u117 117),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5210,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5762 u109 109),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3500,Z6990,Z3500,Z3500⟩⟩,⟨⟨(R Z913 u84 84),(R Z4871 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1851 99),(R Z5303 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2669,Z6048,Z2669,Z2669⟩,⟨Z3722,Z7285,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7367,(R u1 Z17 1)⟩,⟨Z1049,(R (R Z4915 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z1919 u109 109),Z5443,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2740 u61 61),Z6180,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z290,(R Z4108 u117 117),(R Z7733 u28 28),Z290⟩,⟨Z1222,Z5027,Z1222,Z1222⟩,⟨Z2071,Z5557,Z2071,Z2071⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6557 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4391 u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1566 63),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2313,(R Z5680 u109 109),Z2313,Z2313⟩,⟨Z3337,Z6876,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1744,Z5237,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z5805,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,Z7047,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,Z7566,(R u1 Z38 1)⟩,⟨Z1088,Z4935,Z1088,Z1088⟩,⟨Z1953,(R Z5473 u109 109),Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z6248,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4152 u20 20) u84 84),(R Z7767 u28 28),(R u7 Z314 7)⟩,⟨Z1355,(R (R Z5059 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u121 Z2125 121),(R Z5594 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z6668,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4500 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1605 u127 127),(R (R Z5150 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2368 62),(R Z5713 u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z6899,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4814 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1763,Z5259,Z1763,Z1763⟩,⟨Z2596,(R Z5843 u117 117),Z2596,Z2596⟩,⟨Z3620,Z7176,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7641,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4975 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5499 u117 117),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6400,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4184 u20 20) u84 84),Z7817,(R u7 Z337 7)⟩,⟨(R Z1393 u89 89),(R (R Z5092 u20 20) u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2189,(R Z5621 u117 117),Z2189,Z2189⟩,⟨(R u62 Z3190 62),Z6762,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z628,Z4584,Z628,Z628⟩,⟨(R u80 Z1651 80),(R (R Z5172 u20 20) u84 84),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u63 Z2417 63),(R Z5739 u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3445,Z6957,Z3445,Z3445⟩⟩,⟨⟨(R Z859 u89 89),(R Z4850 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1818,(R Z5281 u117 117),Z1818,Z1818⟩,⟨(R u99 Z2645 99),Z5988,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3690,(R Z7255 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5000,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z5526,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4240 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u108 Z2274 108),Z5656,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6840 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4716 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1712,Z5215,Z1712,Z1712⟩,⟨(R u108 Z2485 108),(R Z5770 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3517,(R Z6996 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4877 u76 76) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1855 108),Z5420,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2677 56),(R Z6064 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3738,Z7332,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨(R Z1072 u117 117),Z4922,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5450 u117 117),Z1924,Z1924⟩,⟨(R Z2745 u61 61),(R Z6193 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z294,(R (R Z4124 u20 20) u84 84),(R Z7740 u28 28),Z294⟩,⟨(R Z1232 u120 120),(R (R Z5032 u109 109) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),(R Z5564 u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6572,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u90 Z486 90),Z4413,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1580,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1580,Z1580⟩,⟨(R Z2320 u61 61),Z5687,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z5241,Z1751,Z1751⟩,⟨Z2560,(R Z5817 u109 109),Z2560,Z2560⟩,⟨Z3593,Z7126,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨Z1102,(R Z4958 u109 109),Z1102,Z1102⟩,⟨Z1959,Z5479,Z1959,Z1959⟩,⟨Z2825,Z6272,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7775,(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R (R Z5063 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2159 u44 44),(R Z5604 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6704,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4524 u109 109),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5155 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z5719,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3390,Z6909,Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4822 u76 76) u117 117),Z811,Z811⟩,⟨(R u99 Z1794 99),(R Z5264 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2605,(R Z5858 u117 117),Z2605,Z2605⟩,⟨Z3639,(R Z7217 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7650 u28 28),Z159⟩,⟨(R u7 Z1132 7),Z4982,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z5511,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2885 56),Z6416,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,Z7846,(R u7 Z344 7)⟩,⟨(R u90 Z1433 90),(R (R Z5096 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R Z5628 u109 109) u117 117),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6774,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4624 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5178 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),(R Z5748 u117 117),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3451,Z6973,Z3451,Z3451⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4854 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1837,(R Z5287 u109 109),Z1837,Z1837⟩,⟨(R u99 Z2655 99),Z6008,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3708,Z7262,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4013 u76 76),Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5006,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2038 56),Z5533,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6496 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1504 62),(R (R Z5116 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 Z2282 108),Z5661,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3303 126),(R Z6846 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z691 80),(R Z4740 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1723,Z5222,Z1723,Z1723⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z5779 u117 117),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z4890 u76 76) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u108 Z1861 108),Z5424,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2694,Z6089,Z2694,Z2694⟩,⟨Z3754,Z7338,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R Z7356 u28 28),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z4908 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1879,Z5433,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),Z6128,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4071,Z7722,Z267⟩,⟨Z1182,(R Z5017 u117 117),Z1182,Z1182⟩,⟨(R u56 Z2049 56),(R Z5543 u109 109),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2959 121),Z6524,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1520 62),(R (R Z5121 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z5668 u117 117),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3320,Z6855,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5227 u109 109),Z1734,Z1734⟩,⟨Z2507,(R (R Z5792 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3534,Z7024,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7516,(R u65 Z31 65)⟩,⟨Z1077,Z4927,Z1077,Z1077⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6216,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4137 u20 20) u84 84),(R Z7747 u28 28),(R u7 Z302 7)⟩,⟨(R u90 Z1328 90),Z5040,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u57 Z2089 57),(R Z5577 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z6596,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4439 u109 109),Z514,Z514⟩,⟨Z1590,(R (R Z5141 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u62 Z2356 62),Z5696,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4780 u76 76) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1756,Z5249,Z1756,Z1756⟩,⟨Z2584,(R (R Z5824 u109 109) u117 117),Z2584,Z2584⟩,⟨Z3613,Z7147,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7596 u28 28),(R u65 Z65 65)⟩,⟨Z1109,Z4967,Z1109,Z1109⟩,⟨Z1969,(R Z5486 u109 109),Z1969,Z1969⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6352,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4168 u20 20) u84 84),Z7803,(R u71 Z326 71)⟩,⟨Z1376,(R (R Z5068 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 Z2166 108),Z5611,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3107 108),Z6723,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨Z1637,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1637,Z1637⟩,⟨Z2402,(R Z5727 u109 109),Z2402,Z2402⟩,⟨Z3427,(R Z6922 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4834 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1805 99),Z5271,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2612 u122 122),Z5956,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3665,Z7239,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3880,Z7665,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4987 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z5516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6448,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4219,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1461,(R (R Z5103 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u99 Z2226 99),(R Z5639 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3202 126),Z6816,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,(R (R Z4636 u109 109) u117 117),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R Z5757 u117 117),Z2454,Z2454⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩,⟨⟨(R u90 Z908 90),(R Z4866 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1848 99),Z5296,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2666,Z6032,Z2666,Z2666⟩,⟨Z3716,Z7270,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R Z7361 u28 28),(R u1 Z13 1)⟩,⟨Z1044,(R (R Z4912 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1894,Z5437,Z1894,Z1894⟩,⟨Z2725,Z6160,Z2725,Z2725⟩⟩,⟨⟨Z287,(R Z4092 u109 109),Z7730,Z287⟩,⟨(R u56 Z1202 56),Z5023,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2058,Z5549,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),Z4371,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u63 Z1560 63),(R (R Z5127 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2299,Z5674,Z2299,Z2299⟩,⟨Z3326,Z6869,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5231 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z5798 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3559,Z7035,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7534,Z35⟩,⟨Z1082,Z4931,Z1082,Z1082⟩,⟨Z1948,Z5467,Z1948,Z1948⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4147 u20 20) u84 84),(R Z7761 u28 28),(R u7 Z308 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5047 u117 117),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R Z5590 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6656,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,(R Z4455 u117 117),Z535,Z535⟩,⟨(R Z1602 u127 127),(R (R Z5146 u20 20) u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2364 62),(R Z5709 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z804 80),(R Z4802 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1760,(R Z5254 u117 117),Z1760,Z1760⟩,⟨Z2589,Z5838,Z2589,Z2589⟩,⟨Z3617,Z7165,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7625,(R u65 Z69 65)⟩,⟨Z1121,(R Z4971 u109 109),Z1121,Z1121⟩,⟨Z1974,Z5494,Z1974,Z1974⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6380,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4176 u20 20) u84 84) u117 117),Z7810,(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1389 u89 89),(R (R Z5089 u20 20) u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u108 Z2177 108),(R Z5617 u109 109),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3117 108),Z6746,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z623,(R Z4575 u117 117),Z623,Z623⟩,⟨(R u80 Z1642 80),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u63 Z2411 63),(R Z5734 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3439,Z6931,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z849 65),(R Z4843 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5277 u109 109),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2635,Z5976,Z2635,Z2635⟩,⟨Z3675,(R Z7249 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3884,Z7687,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z4994 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z5522,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),Z6464,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4224 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1471 u61 61),(R (R (R Z5107 u20 20) u84 84) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u108 Z2270 108),Z5653,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 Z3229 63),Z6834,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z678 u16 16),Z4668,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5211,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5764 u109 109) u117 117),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3501,(R Z6992 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z917,(R (R Z4872 u76 76) u117 117),Z917,Z917⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z5308 u117 117),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u56 Z2671 56),Z6052,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3733,Z7292,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7372,(R u1 Z18 1)⟩,⟨Z1051,(R (R Z4916 u20 20) u84 84),Z1051,Z1051⟩,⟨(R Z1920 u117 117),Z5444,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2741 u61 61),Z6184,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z291,Z4116,(R Z7736 u28 28),Z291⟩,⟨(R Z1229 u84 84),(R Z5029 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),(R Z5559 u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6560 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4392 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1571 63),(R (R Z5131 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),(R Z5681 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,Z6877,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1746,Z5238,Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z5807 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7050,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z7568 u28 28),(R u1 Z39 1)⟩,⟨Z1093,Z4952,Z1093,Z1093⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨(R u126 Z2816 126),Z6252,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4153 u20 20) u84 84),(R Z7768 u28 28),(R u7 Z315 7)⟩,⟨Z1358,(R (R Z5060 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2131 u109 109),(R Z5600 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4516,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1606,(R (R Z5151 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2370,Z5715,Z2370,Z2370⟩,⟨Z3385,Z6900,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z808 80),(R Z4815 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1764,(R Z5260 u109 109),Z1764,Z1764⟩,⟨Z2598,(R Z5848 u117 117),Z2598,Z2598⟩,⟨Z3632,(R Z7178 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7643 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),Z4977,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5504 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6404,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4196,Z7835,(R u7 Z338 7)⟩,⟨(R u90 Z1421 90),(R (R Z5093 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5623,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u62 Z3191 62),Z6763,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z631,Z4595,Z631,Z631⟩,⟨(R u80 Z1652 80),(R (R Z5173 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u63 Z2418 63),Z5741,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z864,(R (R Z4851 u76 76) u109 109),Z864,Z864⟩,⟨Z1830,Z5283,Z1830,Z1830⟩,⟨(R u99 Z2647 99),(R Z5992 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3691,(R Z7256 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3983 u76 76),(R Z7694 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5002,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u108 Z2276 108),Z5657,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6842 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z683,(R (R (R Z4733 u20 20) u76 76) u84 84),Z683,Z683⟩,⟨Z1715,Z5216,Z1715,Z1715⟩,⟨(R u108 Z2486 108),Z5772,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3519,(R Z6998 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 Z1858 108),Z5421,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2678 56),Z6068,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3739,(R Z7333 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7503,(R u65 Z23 65)⟩,⟨(R Z1073 u117 117),Z4923,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,Z5452,Z1925,Z1925⟩,⟨Z2772,(R Z6196 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z295,(R (R Z4131 u20 20) u84 84),(R Z7742 u28 28),Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5034 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5566,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6580,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4416,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1581,(R (R Z5136 u20 20) u84 84),Z1581,Z1581⟩,⟨(R Z2321 u61 61),(R Z5689 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R Z4769 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5242,Z1752,Z1752⟩,⟨Z2566,(R Z5818 u109 109),Z2566,Z2566⟩,⟨Z3594,(R Z7128 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R Z7591 u28 28),(R u1 Z45 1)⟩,⟨Z1103,Z4960,Z1103,Z1103⟩,⟨Z1960,(R Z5481 u109 109),Z1960,Z1960⟩,⟨(R u56 Z2826 56),Z6276,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4163 u20 20) u84 84),Z7785,(R u71 Z321 71)⟩,⟨Z1372,(R (R Z5064 u20 20) u84 84),Z1372,Z1372⟩,⟨(R Z2160 u44 44),Z5606,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3102,Z6705,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4527,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5157 u20 20) u84 84) u109 109),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5721 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z6911,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4824 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1796 99),Z5266,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2607 u122 122),(R Z5864 u117 117),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3641,Z7225,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3876,(R Z7651 u28 28),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z4983 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z5512,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2888 56),Z6428,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4204,Z7847,(R u71 Z361 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5097 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5630 u109 109),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨(R u126 Z3195 126),Z6777,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4625 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1677 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5753 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4855 u76 76) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R Z5288 u109 109) u117 117),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u99 Z2656 99),Z6012,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3710,Z7263,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4052 u20 20) u84 84),Z7699,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5008 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,(R Z5534 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z6497,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1509 62),(R (R Z5117 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2285 108),Z5663,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3306 126),(R Z6847 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4742 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1724,Z5223,Z1724,Z1724⟩,⟨(R u80 Z2495 80),(R Z5784 u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3527,Z7004,Z3527,Z3527⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z4894 u76 76) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u108 Z1862 108),(R Z5427 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2695,Z6092,Z2695,Z2695⟩,⟨Z3755,Z7341,Z3755,Z3755⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R Z7357 u28 28),(R u1 Z7 1)⟩,⟨Z1032,(R (R Z4909 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1885,Z5434,Z1885,Z1885⟩,⟨(R Z2716 u84 84),Z6136,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z268,Z4083,Z7724,Z268⟩,⟨(R u56 Z1186 56),Z5019,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u56 Z2050 56),Z5545,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2961 121),Z6532,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4340 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1553,(R (R Z5122 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5670,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5228,Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z5794 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7025,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7520,(R u65 Z32 65)⟩,⟨Z1078,Z4928,Z1078,Z1078⟩,⟨Z1936,Z5462,Z1936,Z1936⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6224,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u20 20) u84 84),(R Z7754 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5042,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2093 57),(R Z5582 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z6600,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R Z4440 u109 109),Z515,Z515⟩,⟨Z1591,(R (R Z5142 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u62 Z2358 62),(R Z5698 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z794 80),(R Z4782 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1757,(R Z5250 u109 109),Z1757,Z1757⟩,⟨Z2585,(R Z5826 u109 109),Z2585,Z2585⟩,⟨Z3614,Z7150,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7607,(R u65 Z66 65)⟩,⟨Z1112,Z4968,Z1112,Z1112⟩,⟨Z1971,Z5488,Z1971,Z1971⟩,⟨(R u63 Z2836 63),Z6356,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4171 u20 20) u84 84),Z7806,(R u71 Z330 71)⟩,⟨Z1384,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1384,Z1384⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨(R u108 Z3114 108),Z6725,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z615,(R Z4560 u109 109),Z615,Z615⟩,⟨(R u80 Z1638 80),(R (R Z5163 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 Z2404 63),(R (R Z5728 u109 109) u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R Z4838 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1808 99),Z5272,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2613,Z5960,Z2613,Z2613⟩,⟨Z3668,Z7246,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3881,Z7677,(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),Z4989,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5517 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6452,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R (R Z5104 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u99 Z2230 99),Z5641,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3207 126),Z6827,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z669,(R Z4644 u109 109),Z669,Z669⟩,⟨(R u65 Z1695 65),Z5208,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2456,Z5759,Z2456,Z2456⟩,⟨Z3491,Z6986,Z3491,Z3491⟩⟩,⟨⟨Z909,(R (R Z4868 u76 76) u109 109),Z909,Z909⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5299 u117 117),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u56 Z2667 56),Z6036,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3718,Z7278,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,Z7364,(R u1 Z15 1)⟩,⟨Z1046,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1046,Z1046⟩,⟨Z1895,(R Z5439 u117 117),Z1895,Z1895⟩,⟨Z2726,Z6168,Z2726,Z2726⟩⟩,⟨⟨Z288,Z4099,Z7731,Z288⟩,⟨(R Z1203 u20 20),Z5024,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2067,(R Z5551 u109 109),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6549 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4380,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 Z1563 63),(R (R Z5128 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2308,Z5675,Z2308,Z2308⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1741,Z5233,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z5800,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7544,(R u1 Z36 1)⟩,⟨Z1086,Z4932,Z1086,Z1086⟩,⟨Z1950,(R Z5469 u117 117),Z1950,Z1950⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4148 u20 20) u84 84),(R Z7762 u28 28),(R u7 Z309 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5052 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5591,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6661,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4456 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1603 u127 127),(R (R Z5148 u20 20) u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2365 62),Z5710,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z6896,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4809 u76 76) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨Z2590,(R Z5839 u117 117),Z2590,Z2590⟩,⟨Z3618,Z7171,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7632,(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),Z4973,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z5495 u117 117),Z1975,Z1975⟩,⟨(R (R Z2874 u117 117) u120 120),Z6384,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z334,(R (R Z4181 u20 20) u84 84),Z7811,Z334⟩,⟨(R Z1390 u89 89),(R (R Z5090 u20 20) u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2180,Z5618,Z2180,Z2180⟩,⟨(R Z3119 u122 122),Z6751,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z625,(R Z4576 u117 117),Z625,Z625⟩,⟨(R u80 Z1649 80),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u63 Z2413 63),Z5736,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4845 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5278,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u99 Z2642 99),Z5980,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3677,(R Z7252 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z194,Z3885,(R Z7688 u28 28),Z194⟩,⟨(R u71 Z1158 71),Z4996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5523,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2937 57),Z6472,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4227,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1472 u61 61),(R (R Z5108 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u108 Z2271 108),Z5654,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3231 63),Z6837,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4679 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),Z5212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5766 u109 109),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z935,(R Z4874 u76 76),Z935,Z935⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5418,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u56 Z2672 56),Z6056,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3735,Z7320,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,Z7375,(R u65 Z20 65)⟩,⟨Z1054,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1054,Z1054⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5446 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2743 u61 61),Z6188,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4121 u20 20) u84 84),(R Z7738 u28 28),Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5030 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2078,(R Z5560 u109 109),Z2078,Z2078⟩,⟨(R u57 Z3021 57),(R Z6564 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,(R Z4407 u117 117),Z484,Z484⟩,⟨(R u63 Z1572 63),(R (R Z5132 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2318 u61 61),(R (R Z5683 u109 109) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,Z6881,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,(R Z5239 u109 109),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z5809,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7578 u28 28),(R u1 Z40 1)⟩,⟨Z1098,Z4954,Z1098,Z1098⟩,⟨Z1956,Z5475,Z1956,Z1956⟩,⟨(R u126 Z2818 126),(R Z6256 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4155 u20 20) u84 84),Z7771,(R u7 Z317 7)⟩,⟨Z1361,(R (R Z5061 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u64 64),Z6680,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z545 u67 67),Z4520,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1608,(R (R Z5152 u20 20) u84 84),Z1608,Z1608⟩,⟨(R u126 Z2386 126),(R Z5717 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z6901,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4817 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u99 Z1792 99),Z5261,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2599,(R Z5853 u117 117),Z2599,Z2599⟩,⟨Z3633,Z7179,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R Z7646 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z4980,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),Z5509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2879 56),Z6408,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4197,Z7840,(R u7 Z340 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2212 u44 44),(R Z5625 u109 109),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3192 62),(R Z6769 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z637,(R Z4607 u117 117),Z637,Z637⟩,⟨(R Z1654 u94 94),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2423,(R Z5743 u117 117),Z2423,Z2423⟩,⟨Z3447,Z6965,Z3447,Z3447⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4852 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1831,(R Z5285 u109 109),Z1831,Z1831⟩,⟨(R u99 Z2649 99),Z5996,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3696,Z7257,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3984 u76 76),(R Z7695 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5003,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2031,(R Z5528 u117 117),Z2031,Z2031⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4313,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1497 u94 94),(R (R Z5113 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u108 Z2279 108),Z5658,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6843 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,(R Z4736 u76 76),Z685,Z685⟩,⟨Z1717,(R Z5218 u117 117),Z1717,Z1717⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5775 u117 117),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3521,(R Z6999 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z943,(R (R Z4881 u76 76) u109 109),Z943,Z943⟩,⟨(R u108 Z1859 108),Z5422,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3741,Z7334,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,Z7506,(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),Z4924,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1926,(R Z5456 u109 109),Z1926,Z1926⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6200,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z296,(R (R Z4132 u20 20) u84 84),(R Z7743 u28 28),Z296⟩,⟨(R (R Z1234 u84 84) u120 120),Z5036,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5568 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6581,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z493,Z4431,Z493,Z493⟩,⟨Z1582,(R (R Z5138 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2348,Z5691,Z2348,Z2348⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R Z4772 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,(R Z5243 u117 117),Z1753,Z1753⟩,⟨Z2576,(R (R Z5819 u109 109) u117 117),Z2576,Z2576⟩,⟨Z3595,(R Z7132 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R Z7592 u28 28),(R u65 Z62 65)⟩,⟨Z1105,(R Z4962 u117 117),Z1105,Z1105⟩,⟨Z1962,(R Z5482 u109 109),Z1962,Z1962⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6281,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4164 u20 20) u84 84),Z7788,(R u71 Z322 71)⟩,⟨Z1373,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1373,Z1373⟩,⟨Z2161,Z5608,Z2161,Z2161⟩,⟨(R u108 Z3103 108),Z6708,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4528,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5158 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u126 Z2393 126),Z5723,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,Z6912,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R Z4828 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1797 99),Z5268,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2608 u122 122),Z5886,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3653,(R Z7228 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z163,Z3877,Z7654,Z163⟩,⟨(R u7 Z1137 7),Z4984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5513 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2897 56),Z6432,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4212,Z7848,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1447,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1447,Z1447⟩,⟨(R u108 Z2222 108),Z5632,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3197 126),Z6804,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4627 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1678 1),(R (R Z5181 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5754,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3454,Z6979,Z3454,Z3454⟩⟩,⟨⟨Z897,(R Z4857 u76 76),Z897,Z897⟩,⟨(R u99 Z1845 99),(R Z5290 u109 109),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2658 99),Z6020,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3712,Z7266,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,Z7702,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2042 56),(R Z5538 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4324,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),(R (R Z5118 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u108 Z2289 108),(R Z5664 u109 109),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6848,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4747 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5224,Z1726,Z1726⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5789 u109 109),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3528,Z7010,Z3528,Z3528⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4904 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 Z1864 108),Z5429,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2700,Z6100,Z2700,Z2700⟩,⟨Z3756,Z7342,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41510 ok41510)
