import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s18652 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9371981903129110954012) (lf 286725) (lf 286725)) (node (lf 1564735) (lf 999887087334047752) (lf 1564735) (lf 1564735)) (lf 66527500755017) (lf 1116978477548142603)) (node (node (lf 1187979) (lf 8633941017687197483062) (lf 1187979) (lf 1187979)) (node (lf 98531217785703672605851654) (lf 91270203375654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712130743) (lf 109960223260744)) (node (node (lf 1279038238836817932) (lf 1053947873035288640) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14027448521) (lf 3178801) (lf 1053968763756265483)) (node (node (lf 4228259887) (lf 125351037239382) (lf 4228259887) (lf 4228259887)) (lf 69825498701915) (lf 3408249) (lf 1117012562409111576))) (node (node (node (lf 1597603) (lf 8486367063997741006900) (lf 1597603) (lf 1597603)) (node (lf 140200551833775) (lf 738678309751390228) (lf 140200551833775) (lf 140200551833775)) (lf 17114718439) (lf 98965106982964)) (node (node (lf 10805715081) (lf 981884780365398070) (lf 10805715081) (lf 10805715081)) (node (lf 57729796874249) (lf 999903583229689918) (lf 57729796874249) (lf 57729796874249)) (lf 2089087) (lf 1026937269984591883)) (node (node (lf 105563922071696) (lf 109957605933128) (lf 105563922071696) (lf 105563922071696)) (lf 14698569875) (lf 3440961) (lf 1144000075715018776)) (node (node (lf 3691405331) (lf 1117012562409160794) (lf 3691405331) (lf 3691405331)) (lf 193520556818512) (lf 98965106622475) (lf 8412526031313100505116))) (node (node (node (lf 319495) (lf 8634031088580233429044) (lf 319495) (lf 319495)) (node (lf 13356277955) (lf 891794097059708948) (lf 13356277955) (lf 13356277955)) (lf 811091) (lf 100064618528822)) (node (node (lf 46732801155093) (lf 9371972910223507357750) (lf 46732801155093) (lf 46732801155093)) (lf 14832771275) (lf 17249018049) (lf 139647037456470)) (node (node (lf 15369412773) (lf 1144024264971386952) (lf 15369412773) (lf 15369412773)) (lf 12618104422856248672326) (lf 3539285) (lf 1026920777309929496)) (node (node (lf 1098979476296204436) (lf 1117021358502264928) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1876069) (lf 9060401176) (lf 9371810766343270563868))) (node (node (node (lf 1155211) (lf 1053941275965521972) (lf 1155211) (lf 1155211)) (node (lf 125908377182403) (lf 891813891356016662) (lf 125908377182403) (lf 125908377182403)) (lf 2007269) (lf 954868683447631936)) (node (node (lf 47830836387863) (lf 9150539929242110165056) (lf 47830836387863) (lf 47830836387863)) (lf 7449731147) (lf 3244303) (lf 125351037239307)) (node (node (lf 12349391012) (lf 1026937269984690260) (lf 12349391012) (lf 12349391012)) (lf 1558297154224209946) (lf 3391845) (lf 1117002666804314136)) (node (node (lf 136901614297269) (lf 5534689829625983565832) (lf 136901614297269) (lf 136901614297269)) (lf 56631493189671) (lf 900805696441352220) (lf 981870486714236956)))) (node (node (node (node (lf 1106053) (lf 7379517383576880857140) (lf 1106053) (lf 1106053)) (node (lf 69823350956063) (lf 999900281473581064) (lf 69823350956063) (lf 69823350956063)) (lf 130857656139978) (lf 819754091852234763)) (node (node (lf 1433739) (lf 8043681236124437119030) (lf 1433739) (lf 1433739)) (node (lf 8486430125394151096454) (lf 122058140024926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144050661371723958) (lf 1053952273028038728)) (node (node (lf 156132597465100) (lf 9371972915721065496640) (lf 156132597465100) (lf 156132597465100)) (lf 14027399313) (lf 3391797) (lf 1144040758250029158)) (node (node (lf 7449600047) (lf 1035953265466703958) (lf 7449600047) (lf 7449600047)) (lf 69825498701903) (lf 3506553) (lf 128649974775832))) (node (node (node (lf 2483101701) (lf 900818887292551220) (lf 2483101701) (lf 2483101701)) (node (lf 175926223028272) (lf 101165808386068) (lf 175926223028272) (lf 175926223028272)) (lf 17114718383) (lf 1035926879402246196)) (node (node (lf 10134659219) (lf 1144014369366655030) (lf 10134659219) (lf 10134659219)) (node (lf 13490495625) (lf 999907975907491910) (lf 13490495625) (lf 13490495625)) (lf 141304358887615) (lf 1117009263874179083)) (node (node (lf 6644097059) (lf 1117002666804428872) (lf 6644097059) (lf 6644097059)) (lf 1531270608053633044) (lf 3162439) (lf 954862082686615576)) (node (node (lf 12148170899) (lf 9371972930014716657754) (lf 12148170899) (lf 12148170899)) (lf 7181475939) (lf 9060483083) (lf 9371756723147742019612))) (node (node (node (lf 1368199) (lf 98962489655348) (lf 1368199) (lf 1368199)) (node (lf 13624729795) (lf 747685509140365334) (lf 13624729795) (lf 13624729795)) (lf 2023669) (lf 100064618610742)) (node (node (lf 117110136283283) (lf 9371999931821271629878) (lf 117110136283283) (lf 117110136283283)) (lf 14832722061) (lf 3195139) (lf 1026940570868416602)) (node (node (lf 56628540137507) (lf 9150639012831959007304) (lf 56628540137507) (lf 56628540137507)) (lf 16711852233) (lf 3490135) (lf 105558888153112)) (node (node (lf 34638307581975) (lf 9371981942711529554020) (lf 34638307581975) (lf 34638307581975)) (lf 6778560549) (lf 9060483096) (lf 900805693824106524))) (node (node (node (lf 1155085) (lf 9150611980239078457396) (lf 1155085) (lf 1155085)) (node (lf 125908377215173) (lf 8191237156723686408214) (lf 125908377215173) (lf 125908377215173)) (lf 8523817079) (lf 105562176749632)) (node (node (lf 12215050374) (lf 1026926274868330560) (lf 12215050374) (lf 12215050374)) (lf 14027448519) (lf 3424537) (lf 128649974775819)) (node (node (lf 12349374600) (lf 1144030862041153620) (lf 12349374600) (lf 12349374600)) (lf 999920078253867210) (lf 3424615) (lf 1035944469373550616)) (node (node (lf 12953526453) (lf 7231790284410349322248) (lf 12953526453) (lf 12953526453)) (lf 131407143526599) (lf 85767678558219) (lf 981870487116922908)))) (node (node (node (node (lf 1138823) (lf 8412535051706494795828) (lf 1138823) (lf 1138823)) (node (lf 12953575607) (lf 720660612170072076) (lf 12953575607) (lf 12953575607)) (lf 876645) (lf 900818890580885556)) (node (node (lf 1695919) (lf 9150485880549023481910) (lf 1695919) (lf 1695919)) (node (lf 1646665) (lf 999907979665588294) (lf 1646665) (lf 1646665)) (lf 25233924214) (lf 1144024265575612488)) (node (node (lf 990879889489084564) (lf 9371999937318829768768) (lf 990879889489084564) (lf 990879889489084564)) (lf 5839167571) (lf 3359031) (lf 1144042956669141003)) (node (node (lf 16040452263) (lf 1117019159478976598) (lf 16040452263) (lf 16040452263)) (lf 14967062734) (lf 3416479) (lf 1144039658134208536))) (node (node (node (lf 13221568645) (lf 8486403092794760036404) (lf 13221568645) (lf 13221568645)) (node (lf 140750441922744) (lf 909815095591780372) (lf 140750441922744) (lf 140750441922744)) (lf 17181819088) (lf 1116991671687872523)) (node (node (lf 12013756563) (lf 9371927874227233570870) (lf 12013756563) (lf 12013756563)) (lf 13893198019) (lf 1153061708850118878) (lf 6443155467)) (node (node (lf 1351717) (lf 8486484168583169130568) (lf 1351717) (lf 1351717)) (lf 14832803989) (lf 3195211) (lf 1026919677798285336)) (node (node (lf 1466531) (lf 9371999951612480929882) (lf 1466531) (lf 1466531)) (lf 15369789635) (lf 100064618266648) (lf 819740900531290140))) (node (node (node (lf 9740205138888510980100) (lf 981883681256456244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8338874188302428700867) (lf 891800697216483350) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023651) (lf 1035927976698888199)) (node (node (lf 810733704834072708) (lf 8633977051981774651456) (lf 810733704834072708) (lf 810733704834072708)) (lf 120960239354052) (lf 3547567) (lf 1053962166686400523)) (node (node (lf 10847144912192639614982) (lf 116554675699796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 16644735176) (lf 3473755) (lf 1035933474257109016)) (node (node (lf 11437512784544503578646) (lf 9372063008604333998182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1099004218327990436) (lf 136348502523928) (lf 9150485866255372320796))) (node (node (node (lf 10537279629) (lf 9371981916323250487348) (lf 10537279629) (lf 10537279629)) (node (lf 14295801989) (lf 936831192845123606) (lf 14295801989) (lf 14295801989)) (lf 8523800679) (lf 1035933474257109003)) (node (node (lf 153933305790472) (lf 1144019866924793920) (lf 153933305790472) (lf 153933305790472)) (lf 14966972619) (lf 3391773) (lf 139646433230859)) (node (node (lf 15772016811) (lf 9371981933915436531796) (lf 15772016811) (lf 15772016811)) (lf 14832853205) (lf 3457387) (lf 6443155480)) (node (node (lf 1116998273120780468) (lf 666607518621007880) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1108016365720846534) (lf 85771235885084) (lf 1026906483659112476)))) (node (node (node (node (lf 1335435) (lf 864790090273521716) (lf 1335435) (lf 1335435)) (node (lf 140200686117039) (lf 6124994653782087483412) (lf 140200686117039) (lf 140200686117039)) (lf 16040943847) (lf 98965106901044)) (node (node (lf 3288473609) (lf 8412670160794827784246) (lf 3288473609) (lf 3288473609)) (node (lf 57729796874311) (lf 891813892429758502) (lf 57729796874311) (lf 57729796874311)) (lf 1153058410315284664) (lf 981901273039798283)) (node (node (lf 4228112407) (lf 8486457146985404858440) (lf 4228112407) (lf 4228112407)) (lf 14698586323) (lf 3277119) (lf 981870486713761816)) (node (node (lf 1466419) (lf 1144050653250650198) (lf 1466419) (lf 1466419)) (lf 139652943790286) (lf 3441023) (lf 6715425576528734748700))) (node (node (node (lf 13221798021) (lf 8043735278220454035508) (lf 13221798021) (lf 13221798021)) (node (lf 4765294659) (lf 747678908983590932) (lf 4765294659) (lf 4765294659)) (lf 2097360) (lf 900819990092513334)) (node (node (lf 29139004465171) (lf 1116992771199860790) (lf 29139004465171) (lf 29139004465171)) (lf 15772246211) (lf 17249067257) (lf 126450683002891)) (node (node (lf 1482917) (lf 1026930672914923592) (lf 1482917) (lf 1482917)) (lf 47834326425623) (lf 3391829) (lf 1144013269854748696)) (node (node (lf 169328347856916) (lf 1144039658134208608) (lf 169328347856916) (lf 169328347856916)) (lf 15504007331) (lf 109960223064088) (lf 8043645193033766928412))) (node (node (node (lf 106507) (lf 9150566944242804670516) (lf 106507) (lf 106507)) (node (lf 117111478853827) (lf 828753600967917590) (lf 117111478853827) (lf 117111478853827)) (lf 1859763) (lf 1116992772206690358)) (node (node (lf 7822230220957683957892) (lf 954868680561950784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5436465223) (lf 3293449) (lf 1144034161180262490)) (node (node (lf 8486322024707295297670) (lf 8412697198885266473044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 52232909840411) (lf 3408225) (lf 981894675969933336)) (node (node (lf 9076626847213796245654) (lf 1103490769484300296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029942616135) (lf 810733698323546123) (lf 8412670146501176623132))) (node (node (node (lf 1155205) (lf 864791189785149494) (lf 1155205) (lf 1155205)) (node (lf 56630687899719) (lf 90170691747876) (lf 56630687899719) (lf 56630687899719)) (lf 7986798647) (lf 954873081225707592)) (node (node (lf 14698127515) (lf 8634058116775067467840) (lf 14698127515) (lf 14698127515)) (lf 16040845519) (lf 3162407) (lf 1117018059967332363)) (node (node (lf 11409850508) (lf 1035947767908483158) (lf 11409850508) (lf 11409850508)) (lf 14832803997) (lf 3391859) (lf 139646433148952)) (node (node (lf 12752142506) (lf 101165808287752) (lf 12752142506) (lf 12752142506)) (lf 1108016365720617126) (lf 1035913683047514123) (lf 1144000075715575836))))) (node (node (node (node (node (lf 548869) (lf 9150638988642703196188) (lf 548869) (lf 548869)) (node (lf 35738356211759) (lf 87970057879560) (lf 35738356211759) (lf 35738356211759)) (lf 66527500738633) (lf 1144000076319801372)) (node (node (lf 1187975) (lf 9371810780636921724982) (lf 1187975) (lf 1187975)) (node (lf 98531217821735768159698950) (lf 108862389141552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17114783975) (lf 1026930675263766600)) (node (node (lf 156132597514260) (lf 1116998268757999680) (lf 156132597514260) (lf 156132597514260)) (lf 1712335) (lf 3309873) (lf 1117019160485757030)) (node (node (lf 7449485359) (lf 126450683084886) (lf 7449485359) (lf 7449485359)) (lf 53332690001999) (lf 3424633) (lf 1144034160575987736))) (node (node (node (lf 7158066364012550996100) (lf 8633941016587685855284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1144019871287656622) (lf 747685509006147604) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16040911055) (lf 98965375418420)) (node (node (lf 14026940553) (lf 1026920777310191670) (lf 14026940553) (lf 14026940553)) (node (lf 14027399367) (lf 999907981276201030) (lf 14027399367) (lf 14027399367)) (lf 1720444884563640414) (lf 1035944471588290644)) (node (node (lf 12886220944) (lf 1026930672914841672) (lf 12886220944) (lf 12886220944)) (lf 1744981) (lf 3506497) (lf 819754091852234776)) (node (node (lf 12282405043) (lf 1144034160576036954) (lf 12282405043) (lf 12282405043)) (lf 23623114832) (lf 100064618266635) (lf 8486313007608072929308))) (node (node (node (lf 581639) (lf 9150539922645040398388) (lf 581639) (lf 581639)) (node (lf 13624713411) (lf 909808495569223700) (lf 13624713411) (lf 13624713411)) (lf 811059) (lf 100061329932299)) (node (node (lf 29139004465157) (lf 9150620988537844842550) (lf 29139004465157) (lf 29139004465157)) (lf 14027415693) (lf 2105537) (lf 139646433148939)) (node (node (lf 15369281669) (lf 9150611991234194735176) (lf 15369281669) (lf 15369281669)) (lf 12618104422856248672278) (lf 3359063) (lf 1035927976698888216)) (node (node (lf 1499191) (lf 1144042956669141088) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 5771558923) (lf 7822320292945868685340))) (node (node (node (lf 1269899) (lf 1116991671688233012) (lf 1269899) (lf 1269899)) (node (lf 14295834821) (lf 999900282413105174) (lf 14295834821) (lf 14295834821)) (lf 2007253) (lf 105562176667712)) (node (node (lf 47832447000599) (lf 9371900858127027437632) (lf 47832447000599) (lf 47832447000599)) (lf 6375989319) (lf 3260687) (lf 126452897726560)) (node (node (lf 11141415048) (lf 1035944469373648980) (lf 11141415048) (lf 11141415048)) (lf 1558295504352788506) (lf 3457381) (lf 1144024264971190296)) (node (node (lf 12953526455) (lf 5682263782215928414216) (lf 12953526455) (lf 12953526455)) (lf 61029808136231) (lf 954848891969896476) (lf 1026906483659030556)))) (node (node (node (node (lf 1138821) (lf 819754093999734836) (lf 1138821) (lf 1138821)) (node (lf 69823216672815) (lf 891787499989942280) (lf 69823216672815) (lf 69823216672815)) (lf 130857656139946) (lf 864790093561856052)) (node (node (lf 1695883) (lf 8412616117599299239990) (lf 1695883) (lf 1695883)) (node (lf 1035937878814244998) (lf 12349341800) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2039929) (lf 1117002667811340360)) (node (node (lf 86322065875085) (lf 9150620994035402981440) (lf 86322065875085) (lf 86322065875085)) (lf 1712273) (lf 3424565) (lf 1144040757645852683)) (node (node (lf 11745452199) (lf 1117018059967332438) (lf 11745452199) (lf 11745452199)) (lf 69825498701855) (lf 3539321) (lf 136347495694360))) (node (node (node (lf 4630585349) (lf 8043681235024925491252) (lf 4630585349) (lf 4630585349)) (node (lf 21475369008) (lf 855771900063236116) (lf 21475369008) (lf 21475369008)) (lf 140203773485287) (lf 1053941277911760948)) (node (node (lf 10403094675) (lf 981884780768084022) (lf 10403094675) (lf 10403094675)) (node (lf 936859236700815496) (lf 8781650087062056714310) (lf 936859236700815496) (lf 936859236700815496)) (lf 140204310388959) (lf 1144030862645379156)) (node (node (lf 11208532131) (lf 1144024264971305032) (lf 11208532131) (lf 11208532131)) (lf 1531270608053633044) (lf 3211591) (lf 98961818288152)) (node (node (lf 1499315) (lf 9150621008329054142554) (lf 1499315) (lf 1499315)) (lf 7181492323) (lf 85770966892568) (lf 7379517370382741323804))) (node (node (node (lf 1630343) (lf 1035926877187522612) (lf 1630343) (lf 1630343)) (node (lf 14161600707) (lf 87970996944918) (lf 14161600707) (lf 14161600707)) (lf 2007267) (lf 100062001020939)) (node (node (lf 117108525670533) (lf 900825484362317888) (lf 117108525670533) (lf 117108525670533)) (lf 14832771269) (lf 3318163) (lf 1026940568519524363)) (node (node (lf 56628540203047) (lf 9371999941716876279880) (lf 56628540203047) (lf 56628540203047)) (lf 16644735176) (lf 3359067) (lf 981890277923356696)) (node (node (lf 65424633159703) (lf 9372063007504822370404) (lf 65424633159703) (lf 65424633159703)) (lf 13134550210374361710628) (lf 6442647563) (lf 8412616103305648078876))) (node (node (node (lf 15944059559941) (lf 9371972909123995729972) (lf 15944059559941) (lf 15944059559941)) (node (lf 117111478853765) (lf 8191246163922941165590) (lf 117111478853765) (lf 117111478853765)) (lf 8121147495) (lf 105559559241739)) (node (node (lf 13745439023113) (lf 1035933474257289280) (lf 13745439023113) (lf 13745439023113)) (lf 14966989007) (lf 3490073) (lf 136348502524000)) (node (node (lf 1433771) (lf 9150611997831264501844) (lf 1433771) (lf 1433771)) (lf 999920078253867162) (lf 3457383) (lf 1053958868151468056)) (node (node (lf 136902151184565) (lf 7305577260705321746440) (lf 136902151184565) (lf 136902151184565)) (lf 131407143526567) (lf 981870486713761803) (lf 8412697168098940895260)))) (node (node (node (node (lf 1204359) (lf 8633895980591412068404) (lf 1204359) (lf 1204359)) (node (lf 12953575599) (lf 828755799320117260) (lf 12953575599) (lf 12953575599)) (lf 1957999) (lf 900818886352863243)) (node (node (lf 927837190414745734) (lf 954863182332723254) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 44535120453701) (lf 108862389420102) (lf 44535120453701) (lf 44535120453701)) (lf 25233924200) (lf 116557292945492)) (node (node (lf 990879889489084556) (lf 954873077937373256) (lf 990879889489084556) (lf 990879889489084556)) (lf 6107603027) (lf 3408183) (lf 1144050653854679160)) (node (node (lf 16040583343) (lf 1144040757645852758) (lf 16040583343) (lf 16040583343)) (lf 17047478490) (lf 3359103) (lf 1117019159478976536))) (node (node (node (lf 10000375941) (lf 8633977045384704884788) (lf 10000375941) (lf 10000375941)) (node (lf 1153027620231119008) (lf 999887088139354132) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2097390) (lf 1144013270459334708)) (node (node (lf 14161240211) (lf 1026920777310273590) (lf 14161240211) (lf 14161240211)) (lf 14698537163) (lf 1153061708850118846) (lf 125351037157383)) (node (node (lf 1351843) (lf 8634058121173113978952) (lf 1351843) (lf 1351843)) (lf 14295802005) (lf 3178833) (lf 1035926877187244056)) (node (node (lf 1466515) (lf 9372063002007264231514) (lf 1466515) (lf 1466515)) (lf 15369789603) (lf 105562176487448) (lf 8412535038512355262492))) (node (node (node (lf 13490069641) (lf 8412697181293080428596) (lf 13490069641) (lf 13490069641)) (node (lf 1613893) (lf 999887088273571862) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 1035927978913873974)) (node (node (lf 954848892909928580) (lf 9150485886046581620800) (lf 954848892909928580) (lf 954848892909928580)) (lf 120960239353996) (lf 3383707) (lf 1117012563415990362)) (node (node (lf 88859811120685952352403462) (lf 1035944469373567060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 2031816) (lf 3539291) (lf 1053947873035026456)) (node (node (lf 11437512780695877238806) (lf 9372063010803357253738) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 134155788124324) (lf 136347495104523) (lf 9371846795140289593372))) (node (node (node (lf 1187981) (lf 9150639001836842729524) (lf 1187981) (lf 1187981)) (node (lf 15369543813) (lf 999881587628425238) (lf 15369543813) (lf 15369543813)) (lf 8523800663) (lf 1116998269764829248)) (node (node (lf 153933305774088) (lf 981890278326222912) (lf 153933305774088) (lf 153933305774088)) (lf 16040714443) (lf 3440925) (lf 1035953265466703883)) (node (node (lf 15771984035) (lf 9150639019429028773972) (lf 15771984035) (lf 15771984035)) (lf 1810651) (lf 3285391) (lf 125351037157400)) (node (node (lf 12819259547) (lf 720658412878348296) (lf 12819259547) (lf 12819259547)) (lf 1108016365720846502) (lf 1026906486007955484) (lf 1035913683048071196)))) (node (node (node (node (lf 1597579) (lf 8043645206227906461748) (lf 1597579) (lf 1597579)) (node (lf 12819292335) (lf 7305586274501646270484) (lf 12819292335) (lf 12819292335)) (lf 17114718443) (lf 98961818288139)) (node (node (lf 5435957257) (lf 8634031089679745056822) (lf 5435957257) (lf 5435957257)) (node (lf 44535120453641) (lf 999900283486847014) (lf 44535120453641) (lf 44535120453641)) (lf 2105589) (lf 116557293027412)) (node (node (lf 6375858207) (lf 8634031099575349706824) (lf 6375858207) (lf 6375858207)) (lf 14295916739) (lf 3350935) (lf 1026906483658555416)) (node (node (lf 3691421747) (lf 1026940568519573594) (lf 3691421747) (lf 3691421747)) (lf 193520556818512) (lf 3506559) (lf 7379508363183486566428))) (node (node (node (lf 1105927) (lf 954862083492184116) (lf 1105927) (lf 1105927)) (node (lf 5033746499) (lf 7305793440084505690132) (lf 5033746499) (lf 5033746499)) (lf 974947) (lf 900819985864507403)) (node (node (lf 29139004497941) (lf 1144014369366736950) (lf 29139004497941) (lf 29139004497941)) (lf 15772377291) (lf 2105599) (lf 128651921014870)) (node (node (lf 1351813) (lf 1035937872303882312) (lf 1351813) (lf 1351813)) (lf 65427317907527) (lf 3424597) (lf 900819985864507416)) (node (node (lf 169328347742228) (lf 1053968763756265568) (lf 169328347742228) (lf 169328347742228)) (lf 15772442819) (lf 109955994812427) (lf 864776896805077020))) (node (node (node (lf 221195) (lf 9371927873127721943092) (lf 221195) (lf 221195)) (node (lf 125907571876035) (lf 7305658333195195957270) (lf 125907571876035) (lf 125907571876035)) (lf 1728691) (lf 1116992771199516683)) (node (node (lf 954862087519248516) (lf 8412670166292385923136) (lf 954862087519248516) (lf 954862087519248516)) (lf 6376005711) (lf 3178765) (lf 1144034160575987723)) (node (node (lf 12416508069) (lf 8634058127770183745620) (lf 12416508069) (lf 12416508069)) (lf 50033349713947) (lf 3440993) (lf 109957605818392)) (node (node (lf 9076653869361651826838) (lf 1103489670912180246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029942616103) (lf 819740903148535836) (lf 8486457122796149047324))) (node (node (node (lf 1286285) (lf 8043645207327418089526) (lf 1286285) (lf 1286285)) (node (lf 56630687883331) (lf 101166211137574) (lf 56630687883331) (lf 56630687883331)) (lf 7986667575) (lf 109960223178824)) (node (node (lf 14698111123) (lf 9150566950839874437184) (lf 14698111123) (lf 14698111123)) (lf 8781650092566125297862) (lf 3211559) (lf 1144039658134208519)) (node (node (lf 1392780) (lf 1053962166686400598) (lf 1392780) (lf 1392780)) (lf 1810589) (lf 3506547) (lf 119853210615832)) (node (node (lf 12752142490) (lf 855771899257929736) (lf 12752142490) (lf 12752142490)) (lf 9076870067985174806694) (lf 1053928083772227612) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 548899) (lf 9371999917527620468764) (lf 548899) (lf 548899)) (node (lf 69823350956087) (lf 8191102041038283653128) (lf 69823350956087) (lf 69823350956087)) (lf 1925227) (lf 1144000075715018763)) (node (node (lf 1433745) (lf 7822320307239519846454) (lf 1433745) (lf 1433745)) (node (lf 127007083520195) (lf 107764488863812) (lf 127007083520195) (lf 127007083520195)) (lf 17114783927) (lf 1026930675532202056)) (node (node (lf 156132597514252) (lf 1144019866924875840) (lf 156132597514252) (lf 156132597514252)) (lf 14027448521) (lf 3326257) (lf 1117019159478976523)) (node (node (lf 4228243495) (lf 136347495694422) (lf 4228243495) (lf 4228243495)) (lf 69825498701911) (lf 3449251) (lf 125351037239320))) (node (node (node (lf 872488965) (lf 9371810779537410097204) (lf 872488965) (lf 872488965)) (node (lf 1581121) (lf 765699907515662356) (lf 1581121) (lf 1581121)) (lf 16040911023) (lf 1026919680147488820)) (node (node (lf 14027071633) (lf 1035927976699150390) (lf 14027071633) (lf 14027071633)) (node (lf 14027399365) (lf 108864000032838) (lf 14027399365) (lf 14027399365)) (lf 1720444884563640382) (lf 1053958870097805396)) (node (node (lf 2617548835) (lf 1035937872303800392) (lf 2617548835) (lf 2617548835)) (lf 186922681647172) (lf 3522881) (lf 864790088797028376)) (node (node (lf 1482931) (lf 8634103167064992415834) (lf 1482931) (lf 1482931)) (lf 1859683) (lf 116557292929035) (lf 8633886960198017777692))) (node (node (node (lf 1122439) (lf 9371900851529957670964) (lf 1122439) (lf 1122439)) (node (lf 14161584323) (lf 936830093333495828) (lf 14161584323) (lf 14161584323)) (lf 679987) (lf 981884783385329718)) (node (node (lf 46732801187861) (lf 9371981917422762115126) (lf 46732801187861) (lf 46732801187861)) (lf 14832722117) (lf 3162371) (lf 119855827910746)) (node (node (lf 15369281669) (lf 9371972920119112007752) (lf 15369281669) (lf 15369281669)) (lf 12618104419007622332438) (lf 3408215) (lf 1144014369366392856)) (node (node (lf 34638307680295) (lf 1144050653250650208) (lf 34638307680295) (lf 34638307680295)) (lf 7047258149) (lf 119855827861528) (lf 900805693153017884))) (node (node (node (lf 1400971) (lf 1144013269855109172) (lf 1400971) (lf 1400971)) (node (lf 15369576645) (lf 101165136936982) (lf 15369576645) (lf 15369576645)) (lf 2007221) (lf 105558888153099)) (node (node (lf 100065692762246) (lf 981890277923536960) (lf 100065692762246) (lf 100065692762246)) (lf 7449731143) (lf 3293455) (lf 126450683084811)) (node (node (lf 101166211170440) (lf 1053958868151566420) (lf 101166211170440) (lf 101166211170440)) (lf 12765570287405265141786) (lf 3506533) (lf 116554675683352)) (node (node (lf 136902151184567) (lf 720657313366704136) (lf 136902151184567) (lf 136902151184567)) (lf 108203214782563847118798918) (lf 954848888546885643) (lf 1035913683047989276)))) (node (node (node (node (lf 1204357) (lf 8043600170231632674868) (lf 1204357) (lf 1204357)) (node (lf 11732696719620923834398) (lf 999873891047030792) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 130857655943338) (lf 864790088797028363)) (node (node (lf 1433735) (lf 8486403093894271664182) (lf 1433735) (lf 1433735)) (node (lf 1035941177416278150) (lf 891820489096872004) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 206716307161192) (lf 1117002668079775816)) (node (node (lf 121506840682645) (lf 9371981922920320254016) (lf 121506840682645) (lf 121506840682645)) (lf 14027399313) (lf 3506485) (lf 1117021358502264843)) (node (node (lf 12819226795) (lf 1144039658134208598) (lf 12819226795) (lf 12819226795)) (lf 69825364451415) (lf 3187075) (lf 139646433230872))) (node (node (node (lf 10000343173) (lf 900818887963639860) (lf 10000343173) (lf 10000343173)) (node (lf 106115691389089) (lf 882793497827508244) (lf 106115691389089) (lf 106115691389089)) (lf 9372022478413690945710) (lf 1053941278180196404)) (node (node (lf 14161191059) (lf 8412697182392592056374) (lf 14161191059) (lf 14161191059)) (node (lf 1663051) (lf 1071978764487688286) (lf 1663051) (lf 1663051)) (lf 140204310388927) (lf 119855827861590)) (node (node (lf 11476983971) (lf 981894676372734024) (lf 11476983971) (lf 11476983971)) (lf 186922681532436) (lf 3260743) (lf 981883680853491736)) (node (node (lf 12282388643) (lf 9371981937213971415130) (lf 12282388643) (lf 12282388643)) (lf 15504023779) (lf 85763786211339) (lf 7822239228152575868956))) (node (node (node (lf 1122313) (lf 1053941275965440052) (lf 1122313) (lf 1122313)) (node (lf 14161633475) (lf 101165808402454) (lf 14161633475) (lf 14161633475)) (lf 2007251) (lf 1026920777309929479)) (node (node (lf 117110136348821) (lf 8412616123096857378880) (lf 117110136348821) (lf 117110136348821)) (lf 14027366541) (lf 3449251) (lf 1035947770123173978)) (node (node (lf 10846928735012479320070) (lf 9372062992111659581512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1736904) (lf 3391835) (lf 105559559241752)) (node (node (lf 11437260579116744491030) (lf 9150639029324633423974) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 134155788370116) (lf 125353386082328) (lf 8486403079600620503068))) (node (node (node (lf 1206973497100812292) (lf 8634112153373526245428) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 125907571875973) (lf 891795196571336726) (lf 125907571875973) (lf 125907571875973)) (lf 8121147479) (lf 1026926277217255488)) (node (node (lf 153933305790484) (lf 1053947873035206720) (lf 153933305790484) (lf 153933305790484)) (lf 16040730831) (lf 3522841) (lf 136347495694347)) (node (node (lf 1400995) (lf 9371972926716181774420) (lf 1400995) (lf 1400995)) (lf 999920078253801626) (lf 3391851) (lf 1144030862041055256)) (node (node (lf 16711622837) (lf 7453151213295266594824) (lf 16711622837) (lf 16711622837)) (lf 135805726941383) (lf 85770967449628) (lf 9150566931048665137180)))) (node (node (node (node (lf 1597575) (lf 9371765743541136310324) (lf 1597575) (lf 1597575)) (node (lf 17114341567) (lf 8191120057635816423436) (lf 17114341567) (lf 17114341567)) (lf 69826438324327) (lf 954862086109429812)) (node (node (lf 1140957193) (lf 8043735279319965663286) (lf 1140957193) (lf 1140957193)) (node (lf 57729259987013) (lf 122056528953438) (lf 57729259987013) (lf 57729259987013)) (lf 16712130745) (lf 116554004594699)) (node (node (lf 990878240020267148) (lf 954873078608461896) (lf 990878240020267148) (lf 990878240020267148)) (lf 6107619411) (lf 3424567) (lf 1144050653250650123)) (node (node (lf 1369129474381430800) (lf 1117021358502264918) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 139652943790286) (lf 3383707) (lf 1144040757645852696))) (node (node (node (lf 11074183301) (lf 9150485879449511854132) (lf 11074183301) (lf 11074183301)) (node (lf 140750441922720) (lf 87970863185940) (lf 140750441922720) (lf 140750441922720)) (lf 1949904) (lf 1144013269854748683)) (node (node (lf 1220629) (lf 1035927976699232310) (lf 1220629) (lf 1220629)) (lf 15772278987) (lf 1153061708849987774) (lf 125353386082390)) (node (node (lf 12148056227) (lf 9150566955237920948296) (lf 12148056227) (lf 12148056227)) (lf 9003002017000365523092) (lf 3342673) (lf 1053941275965161496)) (node (node (lf 1482805) (lf 1035953265466703968) (lf 1482805) (lf 1482805)) (lf 15772475619) (lf 105557411430411) (lf 8633895967397272535068))) (node (node (node (lf 900799099506311300) (lf 8486484157588052852788) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 55531042054213) (lf 87970997403670) (lf 55531042054213) (lf 55531042054213)) (lf 2023603) (lf 1035927976698888203)) (node (node (lf 954862087519248530) (lf 9371846814931498893376) (lf 954862087519248530) (lf 954862087519248530)) (lf 120959836651660) (lf 3178761) (lf 1117012562409111563)) (node (node (lf 15503515811) (lf 1144030862041071700) (lf 15503515811) (lf 15503515811)) (lf 16644735176) (lf 3318163) (lf 1144019866924613656)) (node (node (lf 11437512784544503480342) (lf 1103463281693196296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1892455) (lf 139647037456408) (lf 8043735265026314502172))) (node (node (node (lf 10537246853) (lf 9371999930721760002100) (lf 10537246853) (lf 10537246853)) (node (lf 8412670170696942895236) (lf 1071939182069088278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800631) (lf 1116998268757737483)) (node (node (lf 1269787) (lf 8412697187890150195264) (lf 1269787) (lf 1269787)) (lf 14966972615) (lf 3490077) (lf 1053967666190827620)) (node (node (lf 11476967565) (lf 9372062998708729348180) (lf 11476967565) (lf 11476967565)) (lf 14832853149) (lf 3482023) (lf 126450683002904)) (node (node (lf 12819194011) (lf 675614717875765256) (lf 12819194011) (lf 12819194011)) (lf 1071983720075411622) (lf 1026906483658555403) (lf 1053928081825988636)))) (node (node (node (node (lf 1335443) (lf 864790090944610356) (lf 1335443) (lf 1335443)) (node (lf 17114325175) (lf 675621314945531924) (lf 17114325175) (lf 17114325175)) (lf 16040943823) (lf 981883683873701940)) (node (node (lf 5436219409) (lf 9150539923744552026166) (lf 5436219409) (lf 5436219409)) (node (lf 57729259986953) (lf 8191246172719034187814) (lf 57729259986953) (lf 57729259986953)) (lf 2105565) (lf 116557561462868)) (node (node (lf 10805805200) (lf 9150539933640156676168) (lf 10805805200) (lf 10805805200)) (lf 14295916691) (lf 3375425) (lf 1035913683047514136)) (node (node (lf 3557187619) (lf 1035947767908532314) (lf 3557187619) (lf 3557187619)) (lf 23623114846) (lf 3539327) (lf 8043591149838238384156))) (node (node (node (lf 73735) (lf 8412670159695316156468) (lf 73735) (lf 73735)) (node (lf 5570617411) (lf 882786897804951572) (lf 5570617411) (lf 5570617411)) (lf 974931) (lf 954863185621057590)) (node (node (lf 46731190542357) (lf 8486529194683838267446) (lf 46731190542357) (lf 46731190542357)) (lf 8634058124478159274122) (lf 17249067201) (lf 136348502523990)) (node (node (lf 1876133) (lf 1053952271081799752) (lf 1876133) (lf 1876133)) (lf 52232641372183) (lf 3473749) (lf 981884780365135896)) (node (node (lf 1098979476296319140) (lf 1117019159478976608) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15772442787) (lf 116557292929048) (lf 8412580074508629049372))) (node (node (node (lf 352267) (lf 1026919677798645812) (lf 352267) (lf 352267)) (node (lf 14295802051) (lf 8191102048734865047574) (lf 14295802051) (lf 14295802051)) (lf 1108019663920054450) (lf 1144014369970962486)) (node (node (lf 1237015) (lf 8486457142587358347328) (lf 1237015) (lf 1237015)) (lf 7449747535) (lf 3195149) (lf 125351037239303)) (node (node (lf 12416491657) (lf 9150566961834990714964) (lf 12416491657) (lf 12416491657)) (lf 1558297154224275530) (lf 3490145) (lf 1035937872303685656)) (node (node (lf 9076653868811560468630) (lf 1103490773510832196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731273252903) (lf 819740897712504843) (lf 8634031075386093895708))) (node (node (node (lf 385035) (lf 864791190456238134) (lf 385035) (lf 385035)) (node (lf 56630687948871) (lf 891803996422455334) (lf 56630687948871) (lf 56630687948871)) (lf 17114800375) (lf 109960491614280)) (node (node (lf 981870491076804746) (lf 9371927879724791709760) (lf 981870491076804746) (lf 981870491076804746)) (lf 1712209) (lf 3227943) (lf 1144039658738401380)) (node (node (lf 1343628) (lf 1117012562409111638) (lf 1343628) (lf 1343628)) (lf 1826911) (lf 3252619) (lf 1026940568519524376)) (node (node (lf 12752076954) (lf 882793497022201864) (lf 12752076954) (lf 12752076954)) (lf 66527500755045) (lf 1053928081825431563) (lf 9371972895929856196636))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369478396991160372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 69823350956079) (lf 891813890416492552) (lf 69823350956079) (lf 69823350956079)) (lf 13355938164155175485482) (lf 819754097288069172)) (node (node (lf 1695889) (lf 900819986804178998) (lf 1695889) (lf 1695889)) (node (lf 927851487757353094) (lf 108864000491590) (lf 927851487757353094) (lf 927851487757353094)) (lf 16577781943) (lf 1035937874518523976)) (node (node (lf 1279038238836817932) (lf 9150611986836148224064) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1712329) (lf 3375413) (lf 1117019160754192486)) (node (node (lf 7449468967) (lf 139646433230934) (lf 7449468967) (lf 7449468967)) (lf 53332690001951) (lf 3473785) (lf 126450683084824))) (node (node (node (lf 1409359877) (lf 7822320306140008218676) (lf 1409359877) (lf 1409359877)) (node (lf 21475369022) (lf 87970862727188) (lf 21475369022) (lf 21475369022)) (lf 17114718415) (lf 1026919677798285323)) (node (node (lf 936836693155217544) (lf 1053942375477067830) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 114912455598217) (lf 122058139566174) (lf 114912455598217) (lf 114912455598217)) (lf 1720444884563509310) (lf 1053958868151468043)) (node (node (lf 3422871587) (lf 1053952271081717832) (lf 3422871587) (lf 3422871587)) (lf 186922681647124) (lf 3547567) (lf 900818886352863256)) (node (node (lf 12148170915) (lf 9150612001129799385178) (lf 12148170915) (lf 12148170915)) (lf 6913040483) (lf 9060401163) (lf 9150395794262824747036))) (node (node (node (lf 1237127) (lf 981883680853770292) (lf 1237127) (lf 1237127)) (node (lf 15235326147) (lf 1071938082557460500) (lf 15235326147) (lf 15235326147)) (lf 1666396739890462770) (lf 981884780365135883)) (node (node (lf 117108525670547) (lf 9150639002936354357302) (lf 117108525670547) (lf 117108525670547)) (lf 13624713357) (lf 3187075) (lf 119853210615819)) (node (node (lf 1368103) (lf 9371981927318366765128) (lf 1368103) (lf 1368103)) (lf 12618104422856248573974) (lf 3424599) (lf 900825483422728216)) (node (node (lf 30239992635415) (lf 9150621013826612281444) (lf 30239992635415) (lf 30239992635415)) (lf 57731139018789) (lf 119852807421963) (lf 8043681221830785957916))) (node (node (node (lf 1663115) (lf 8634103146174271488052) (lf 1663115) (lf 1663115)) (node (lf 13490495621) (lf 855766399552307222) (lf 13490495621) (lf 13490495621)) (lf 2023543) (lf 981890277923356683)) (node (node (lf 10134634630) (lf 105559559422016) (lf 10134634630) (lf 10134634630)) (lf 14027448523) (lf 3408153) (lf 128651921014880)) (node (node (lf 12349390984) (lf 1117009263874277460) (lf 12349390984) (lf 12349390984)) (lf 122610245001371) (lf 3359079) (lf 1026937269984591896)) (node (node (lf 16711622839) (lf 6124985639985762959368) (lf 16711622839) (lf 16711622839)) (lf 108203214782563847118798886) (lf 85770967367708) (lf 1053928081825906716)))) (node (node (node (node (lf 1597573) (lf 819754094670823476) (lf 1597573) (lf 1597573)) (node (lf 11732696719070564040734) (lf 666609717644263436) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 129207784521898) (lf 900818886352863239)) (node (node (lf 1695879) (lf 8633977046484216512566) (lf 1695879) (lf 1695879)) (node (lf 1035941177349128326) (lf 107762877792324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 206716307161192) (lf 1144024264971190279)) (node (node (lf 720662262378037388) (lf 9150639008433912496192) (lf 720662262378037388) (lf 720662262378037388)) (lf 1728595) (lf 3522869) (lf 1144042957273284714)) (node (node (lf 16040452267) (lf 1053968763756265558) (lf 16040452267) (lf 16040452267)) (lf 69825364418639) (lf 3219847) (lf 1117018059967332376))) (node (node (node (lf 11074084997) (lf 8412616116499787612212) (lf 11074084997) (lf 11074084997)) (node (lf 141300197695649) (lf 891800697082265620) (lf 141300197695649) (lf 141300197695649)) (lf 17248936145) (lf 1116991672695062580)) (node (node (lf 10403111059) (lf 9150566945342316298294) (lf 10403111059) (lf 10403111059)) (lf 12175256455500754599946) (lf 140203773386943) (lf 9060483158)) (node (node (lf 8338730055520019054755) (lf 8412697192288196706376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832804037) (lf 3293511) (lf 98962489376792)) (node (node (lf 12282388627) (lf 9150639022727563657306) (lf 12282388627) (lf 12282388627)) (lf 15772459235) (lf 98965106622488) (lf 8043600157037493141532))) (node (node (node (lf 9739988966106397196292) (lf 1144013269855027252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235375299) (lf 855771900197453846) (lf 15235375299) (lf 15235375299)) (lf 2007219) (lf 1026920777309929483)) (node (node (lf 117110136283269) (lf 8486403099391829803072) (lf 117110136283269) (lf 117110136283269)) (lf 14832771213) (lf 3514795) (lf 1035947767908483083)) (node (node (lf 10847144907794593103878) (lf 981901273039814740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2031828) (lf 3440987) (lf 1026926274868150296)) (node (node (lf 11437512784544503578662) (lf 9371999958209550696550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 134155788370084) (lf 126452897726488) (lf 8633977032190565351452))) (node (node (node (lf 9731940485) (lf 9150620987438333214772) (lf 9731940485) (lf 9731940485)) (node (lf 15369674949) (lf 8781541974282720559126) (lf 15369674949) (lf 15369674949)) (lf 8121147447) (lf 1035933476472012864)) (node (node (lf 1261021641035644936) (lf 1116998268757917760) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 13893198023) (lf 3375389) (lf 139647037456480)) (node (node (lf 1925291) (lf 9150621005030519259220) (lf 1925291) (lf 1925291)) (lf 990912328639266970) (lf 3441003) (lf 119852807929880)) (node (node (lf 16711688377) (lf 7674512142180183867400) (lf 16711688377) (lf 16711688377)) (lf 135805726941351) (lf 85768349646859) (lf 9371927859933582409756)))) (node (node (node (node (lf 1204363) (lf 7379562419573154644020) (lf 1204363) (lf 1204363)) (node (lf 140200686117047) (lf 720658413683654676) (lf 140200686117047) (lf 140200686117047)) (lf 61030076833871) (lf 954862082686615563)) (node (node (lf 5435957261) (lf 954863183003811894) (lf 5435957261) (lf 5435957261)) (node (lf 40136939708425) (lf 130852622024808) (lf 40136939708425) (lf 40136939708425)) (lf 17249018041) (lf 981901276059746388)) (node (node (lf 990879889489035404) (lf 8412670170690432434248) (lf 990879889489035404) (lf 990879889489035404)) (lf 5839151123) (lf 3522871) (lf 900805692213133336)) (node (node (lf 167129056133136) (lf 1144042956669141078) (lf 167129056133136) (lf 167129056133136)) (lf 17047478478) (lf 3408255) (lf 1117021358502264856))) (node (node (node (lf 13221666949) (lf 9371846808334429126708) (lf 13221666949) (lf 13221666949)) (node (lf 140750441873568) (lf 8191102047635353419796) (lf 140750441873568) (lf 140750441873568)) (lf 17181819088) (lf 864791193073483830)) (node (node (lf 29138736029715) (lf 1053942375477149750) (lf 29138736029715) (lf 29138736029715)) (lf 14698504387) (lf 1153061708313116862) (lf 126452897726550)) (node (node (lf 15369281699) (lf 9371927884122838220872) (lf 15369281699) (lf 15369281699)) (lf 52232641470535) (lf 3375445) (lf 1116991671687872536)) (node (node (lf 169328347856932) (lf 1117018059967332448) (lf 169328347856932) (lf 169328347856932)) (lf 15504007363) (lf 109955994812423) (lf 864776896133988380))) (node (node (node (lf 1138699) (lf 8634058110177997701172) (lf 1138699) (lf 1138699)) (node (lf 13490495683) (lf 1071944682311630870) (lf 13490495683) (lf 13490495683)) (lf 1859795) (lf 1053942375476805639)) (node (node (lf 954862087049461892) (lf 954868679890862144) (lf 954862087049461892) (lf 954862087049461892)) (lf 120960239304844) (lf 3211529) (lf 1144034160575987719)) (node (node (lf 15503646887) (lf 981901273442500692) (lf 15503646887) (lf 15503646887)) (lf 1794139) (lf 3375457) (lf 954873077803057176)) (node (node (lf 7010591510958326464662) (lf 1103464381204840456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731273482279) (lf 810733703893778460) (lf 954848889352650780))) (node (node (node (lf 10537246853) (lf 9372062981116543303732) (lf 10537246853) (lf 10537246853)) (node (lf 1630279) (lf 101166076919844) (lf 1630279) (lf 1630279)) (lf 7986798679) (lf 1144019867529101376)) (node (node (lf 10537361555) (lf 8486484164185122619456) (lf 10537361555) (lf 10537361555)) (lf 16040714439) (lf 3522845) (lf 1117018060974129252)) (node (node (lf 1392804) (lf 1026940568519524438) (lf 1392804) (lf 1392804)) (lf 1810645) (lf 3359091) (lf 136347495612440)) (node (node (lf 12013887643) (lf 747685508200841224) (lf 12013887643) (lf 12013887643)) (lf 1108012517094375590) (lf 1035913685262712860) (lf 1116978477548699676)))) (node (node (node (node (lf 1597587) (lf 8412580087702768582708) (lf 1597587) (lf 1597587)) (node (lf 17114325167) (lf 720660612706942996) (lf 17114325167) (lf 17114325167)) (lf 16040943791) (lf 981883680853491723)) (node (node (lf 10805715085) (lf 9371900852629469298742) (lf 10805715085) (lf 10805715085)) (node (lf 57729259970569) (lf 108858631045168) (lf 57729259970569) (lf 57729259970569)) (lf 17181868252) (lf 1026937272333533268)) (node (node (lf 12886220956) (lf 981894675970048072) (lf 12886220956) (lf 12886220956)) (lf 14698569923) (lf 3408193) (lf 1053928081825431576)) (node (node (lf 3557187603) (lf 1053962166686449754) (lf 3557187603) (lf 3557187603)) (lf 193520556818512) (lf 85770966892555) (lf 810733701276532764))) (node (node (node (lf 188423) (lf 8486457135990288580660) (lf 188423) (lf 188423)) (node (lf 6644359235) (lf 7674737328758622568468) (lf 6644359235) (lf 6644359235)) (lf 974899) (lf 954863182198259723)) (node (node (lf 29138736029701) (lf 9150611981338590085174) (lf 29138736029701) (lf 29138736029701)) (lf 14027415749) (lf 2105593) (lf 136347495612427)) (node (node (lf 12148056197) (lf 1117002666804510792) (lf 12148056197) (lf 12148056197)) (lf 65426780905495) (lf 3490133) (lf 100062001020952)) (node (node (lf 1098977826827436180) (lf 1144040757645852768) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8634112179769926238370) (lf 116553869885451) (lf 8486367050803601473564))) (node (node (node (lf 614411) (lf 1035926877187604532) (lf 614411) (lf 614411)) (node (lf 15369543875) (lf 82470351798294) (lf 15369543875) (lf 15369543875)) (lf 2040053) (lf 900825487650652224)) (node (node (lf 47830433718291) (lf 8634031095177303195712) (lf 47830433718291) (lf 47830433718291)) (lf 6375989323) (lf 3162383) (lf 125353386082400)) (node (node (lf 101166211170440) (lf 9371927890719907987540) (lf 101166211170440) (lf 101166211170440)) (lf 1558297154224275482) (lf 3514795) (lf 1053952271081603096)) (node (node (lf 12416639157) (lf 134703462809670) (lf 12416639157) (lf 12416639157)) (lf 61029808365639) (lf 864776894657298443) (lf 9371900838335818137628))) (node (node (node (lf 81605370723245044590002182) (lf 8412580088802280210486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 98530627489893313900199942) (lf 999890387479543846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712130791) (lf 981894678989979720)) (node (node (lf 1286173) (lf 1026926274868412480) (lf 1286173) (lf 1286173)) (lf 1513254010252492816) (lf 3309863) (lf 1144039658134208523)) (node (node (lf 3288719399) (lf 1144034160575987798) (lf 3288719399) (lf 3288719399)) (lf 53332690034775) (lf 3375481) (lf 1053962166686400536)) (node (node (lf 11946770586) (lf 891800696276959240) (lf 11946770586) (lf 11946770586)) (lf 57731273498697) (lf 1116978478555529244) (lf 9150620974244193681436))))))
set_option maxRecDepth 524288 in
private def p18652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ca5c7c38507392e3613783d096eb2dd43724b8b82de07fa5c4c3af08112e1e10081fa970b0dcc15d836895b32b642484b83875e2dfe13483cc96eb19543858b7516fd2e061d9802296ff19543858b7d88d22dee59d849096f30e041b04b7780b6017c5a5831316172c2c2a74b75870a1ae25b1c37516c52dce261823696e3099416b4b6f8986127a5b6c5590ab614e42c18327087a124232ac4bb0ca9032e065833496d70ecc1d8802296d30c941298b6785ae0bf41d14b6586320da232ac6550dc92d8e07c836a96c310a40494b5f89222d7659e82268de703340df4671818a041a32ac6f30caa0dec2fc465596ba19c45a984f50a4613bc57886550e03080411346558de6195402d805f096a0df43804b5d8de6195402d805f042a12d41be8b5309de2bc4380c36106e61b3a379c7010de62d6e230849e8e031044380841b02de127c225840a96b305bc2054b57875e0f3a5aac16f03f12d4e02d80590209195635c847d0e0a121432a844900b6017c02c8ab50b0213c42a68ab10d9e127c1ba81050bf12d4659f8b4f8a9e2d362c1849096970c4c1b14b4980c2027c04944df86e60dba140c28109be01425a3c3b50811138e26a805087db0ef427143e987d20fb422e4b2f86f2127a561c06d029d165606b83790225164621384b0837b068c0de458f875e0f322c6c41b081916161bb849e8af7088c0d581fe8aef1074049457583262b0a17ac2f5051915c61d7840e873312bc1cc45698992141a2afc3070871155625781930445091e2a48446848b091c122845c8953064c254822283b715741cd41d783ae11540ed406d8aaa0a02021c05900d9000e021800285bf0b7c597402580b20092028c03d00a10536020814c8503010c140427f808609fa141c043050505460208150855f017c15745478b0a15a2293c5850a8d14562c2851489d3161427444f18b2213c2262c58d0989149629385248a1f149c28744f78a4e13da276c52709d915762af855c8a93157c2a4453f8abe14fa27ac55f09e915ae2ba85708acf15d42b545638aea158a264c595099114d62ca85668a37146c29a40078b1e001a223c57b088d13262bb8446800f132400344c5898a001a56bc45f15ad0f3e23083ce837f11940df415980920562144c04b051103a602380e880ab011402a43d388c20f4a1e8c46107a10cd62318334838311940e041bd88ca06f224cc45f093102ce03180b281fb018c07e428b80960a2a146c04b05192b262328ac8958f0924563412d809204b2271c3bb0045013e04c804e81cb011c072420f89c6083a147c04b051d26c620d84bb096d14ce24e823089cb0c1c168415389ca054a051c031014514a60c7842c829f01040a744c785d610da036c4c700d9137e29484d480ff01fc29984de87f72b3c1fd497b9362267c1c2897a8a63163c29842bd80ce0af2012c02500d92d161858092968701fc26f858d09aa01422bcc33306a9138e271807e8ae716442bc8446832b02640ca44e389c614662b9851881cf011c07344c7898e01fa5a0cb3d04552cfe18a837f06bd2cf62c185208ed71dac05d80c10fb91dae3b580c50e3d2cae1898b2a899f133c29f4b3b95b20e7259cc469091d2cde2cb854d8b2215322c1c5850b052cd62a4855f0b3514e62c8853896672c840db4b3188e60e142534acb8b162ad22c9c1b70afb143c293858b092114be2ca859316451406176809289ff0b8c28044fd8afa13f2027c041009d13e612182d689bb06dc26dcb21091d00b60168aca809f009c02744cb8b1e1372263c4df0b1a136a001c4f909fe131c26584d50a5e000a270c4e100fd000e00180508aab13fc2aa852e965f08ec19e82828a0301fc26f84c70a02065a281c4cb0a05000e0018280965b163427c45298b1a14a2562c067158915b62c8856c89cb13fc03f84cb09c906560ca807f0a02163426f4abb9576123255fc469157d145e25d842109651346268851696570c9c29f8491099f133c2c44b2988d22c8c269c4d30b252c9e2618438964b11ac200848c964711a42534b218b0214262c88508963f160424844d389a615fc2484533898e14cc17f4b1d86220c9a58dc47704f20d0258cc0b503712c5e22f84bf09312c562c984d30a0e06e2589caff07392c4622281b8961f11a42484b0d873a0c442ad8b0b8a760c9a584c39d160f15742678b058a46089a581c475094d2c0628e82268a2316542884aff8a7216442ac450b862a0d7a266c50b044e13342904afd8b2616542834afb833606e257cc373093d2bde185843695eb13cc29dc5850a75152e2a5859509dd13ae26784ea95e714dc578c5950a952bbe266851503a12bb61a08aeb8a6e150e2ca854295d313cc573c5850a150efe00e801f077d2b9623d8ae381c60d0a570c37704de0b4256fc37305760b4256ec48d15b70e6c56cc5830b0a156a1e6c46107992b5e25c849895ab11d410281ce95a70c441924ad1842a07ea567c06705de092415e40a981520342566c4bd093d0a1e0258286959701140508054959306940de4ac780960bbc1434ac585e20af2561c2f901250e7e1c0839e8147011405182a700a92b061bd849e8ac316442b04abf891e2af62528abb8afe2ae62ca8592956f11b424840b3816603f255ac46f09212ace18d831d0045062e21f81b6825b04b40c5815895630dfc557c31506b9) (ReplayFast.packedGroup 6 0x20c09182330136023c0258049008e294c52a8a5114920e5c16c83dd000600040c3814e800300140008280830f061c0c28a57095e293a0e5c5cf0106048c023804513e628342e78083011a048c11982fd009601240228aa10386038c33d83490556307c50189f713fe094c60e83dd0392072c575855513f52a862e780830246023c0258049008a280450189f713fe30741cb83dd15ae079c57341e183c2035c0f38c1a941b173c04181230466283402582a105362a4a506c04b008a280c14c89fe811b023424b8233140b0bf421c408d980a305c2e7808d0446023c2d983970baa16c41028aa08b9f07bc50284c1093211fc60e85cf152e01245538a9a940b130411982fd009601146128a0d06920aac12981ef0932119c23f8c1d152e28145758aa787ba2a9a575c6530d461adc18880e315d5309624081e517a528362608c2503de08cc0228499183a2a5c14d82991419309631c8c25008e2f9c0f78c1d14c53096071867a9847030419641e1890207840d145558aaa0fe2610c20103b930760478c1c983f020c02281231401307623e83969837011c556804513f12ab651480eb149917de56085f69557079c31c4233846628de22f84bf0b0908ce119834c8d0f0114500423384661a1c047808306920e5c5548a3703de048a51bc047008a280451b8a52955301240228166946f020c009800901d607bc0918a3303da035a502c0830092011c02280130012281452e80eb153628dc53f80d703d6048a1edcaad15520f6c5554aad87ba0f8c556470b8e16155a60cc47f162d2a5e0258aa284671a1c2e485d5152e305c2d88c1b09822f4c22a85c10466080460c42338b92020c0fd823301ea04741d080f90ab217142a68b3e983716c42e486870baa16cc1028c199606076e0ed859a982f01240238481182b06ac0ec4a978d0e175424a8a96980714942ce4a97809201140f68be703ce16bc2d985b10336081423a84a7152e165a540c37501f20442343c687010611f46028be70246079c0258049008a27dc50189ff07ba2a04573cc130ca52a0623e8c0503ce020c5f381230d0e01145008a81009627fc501804913ee0f7402389f30392038c4fd84af07f21ada540c045009627fc501804913ee0f7402389f30b62173c0e483f9095e27ea343cc0503ce07b402480450d0e17242d88ae70b5d1a1e60281ed08fa2f9c0f386871502012402286150d3618f4573c3a10336156454bc509036e2a5609881629503004c00480d70106048c0258049152a03045178a3514460f745404a958c32188430383110742300c5724a8198261b8c2e786290ca61a8c0cd80c1074206e4573855a8d0f020c23e8c0517ce048c0f3804b008e0d2460986871502173c32986b701c6295414e8a5095031a1c0418123008e305452a86870106048c0258049152a2a0454983e3052e09e46048a97151e190407584af066607245154c158106048c02583ff053a0a7c60a8a8d066609bc51780eb0b99305614e804b008e2942343c0830246012c02480470b7218e433d868701c6292452a83dd14a1304e025804908420fe22d5c5d70b5530461ba849e981f0124023821d181b06ac0ee4aeb86862bac1924c0b80962a1a604c5cf0b7209e42e041a38092011c0d181d8980f012c02483ad07ed301623e8ad69807150c2ab4c018092011c10b81d697ff030458e4bfd8006053a5fdc45708b604ba5fcc1ab03f52fde0c3814e85130bdc1444591897616425fac08702452fce24284b297e3093c22e4bef96ba124a3b3c0e703b9178e2f187670e3603043ec4767817603143b345e38e621e8405e883c8b5716ac2de80c50b5d175e5f785d70182178a5f7c0bd017618525f6c35f17d7152c0824be98842120c2584bc188d6123221fc43d087e2f025dfc485042e2efa5f3c1ef17a52f9615d82d497c70eb41e64be1835203240df4bdf87020d72136c07b02f5096e12d826d00452f760848af506552f6e102822697b311fc5e94bd7817a2c7228bc4830a2d2f560718a6297a7130424c4bd1888e14fc1924bcb86f22f2a5e7c37b05a52f360a083ce9797118c5b7457d8afa06e25e4c19b017606e25e3c313064d2f16231849e97870c4c0608bc1864e16560dc810f8a1e150200bc061002e002c0318595021d2efe25e84b4977b0184032817a8b1b019c032858c977711bc5dd4aef95de16625ddc1d109a31244268858a97730e041af44c5883610da170c43b08820d02092cab106fe2e8a020c041024a1312141c2e104760f8c1414bb788e212925dac2f7051900be01780548a5f14bc2bf4bb39762024c03181fe94df2d7455a41d594da29bc1ed8a5a839b073421f81d4976301940c6809289af001c26b4baf8a3e089a5d6c03900452eae243845c975301cc0bd4b9f85de2e7a5d3cae70a411c2e55c84a28d730c4435c46e5870a2cc4367c39d0aba166a35ccb31064e14ec2cc40db8982127a06ac0db001a035232ac2650799041e188810715ea0c9a2fcc6cf0bf21954385805b00b21b9435c8385073a0414382c4f10ab11b3e38286cf0dca19543858ba580b6017c1c08b79174715342ac839c96eb0634111470586ea2dd43828ba188be2e6a5cfc24905112e7603d817c973712fc24f4b9987020e725cbc1a503fd0d961c68364972b0c6419a4b6780f62d9a5c9c37300f603e408a4b918986)) (q (ReplayFast.packedGroup 6 0x1044352829d0cf20c1c4eb82aa853b1044012804b008a18e414e89e10d010a760258049053a11a41fb84910b0215fc29c8ab9064e129459880c5082a1f9214ec6bd053a17fa31ccae70d6a0a7431c46a58096011434889e10df917ee373870f0d4a17ec14e86ba93c70dcc1b5816d02d60c8403382b70d3e0acc4f1800901252796139814507a1278e0338023008a012c295861113c30c1c13282aa8d3f020c039869e81b303644f086f586e60adc03389e30dea0094340830716e1278e0b680fb056e019c573869e86970c1c1a549e181b21a0a4efc3dd045d1a0e4ee86828c23009430846f582da03ec011814502f91a2609e83d28d0705b407d82b700ce1a24341869e8d131a244ef82fd01ea0acc033830b0aaa1bd431c49df82da03ec15b80670a561a7a4eec13d02f9276606289da93ab10443cb468986e60b5c15b806701f605b44ea89d713b21a224eac16d01f60dcc16b825301ea0adc03389dd04ca09cc01180250c2227542f049dd86e60b5c15b868902da03ec1b982d704a603d415b806704ce008c29589d50c71276e614832c93b309cc01180250cf1275e033826504ce008c341c6830d491a26344827493ab03140818af5065920f620888de8deb031437a47cb8822249a37ac3a30e0a040a35cc47d09691a7e011813b02f91a2601c817c8d07104434f40d985660adc0338175058e0b0c03c807301b21554373841107a61b7a336c961082225922aac16b012503660ba80d90aa917de41e84111081155603380fb02da008c352841107a61a7a06cc17507a605d42aa80fb01b113fe588832681b3036421c81f500ce130c25d84bf02d6024c09084ff082217da27fc04b008a00ec33685f30dfa1bdc0628b6d14562794517839d144e046c103809909fd17de37a85fb018a28841e48a2c8b9b009434484110d05155607d85548af311a423788148aab019c295816d004514c6434841110e514ae31284110c550d961b98be485370c541b2428186e20a6a073c37b050102be05780e68a07081458144d989762fa2269c2430669132e17c818f0125125e5bc86d0885f11540fc429b81f20a6a1ccc1ef18090d6623f8be6800302640004357834a07ea000c00117f90cfe17c8398865f11dc236847313a10abe4178917018a1f2a14ec0c50d710a6e18c836a852f0ee4011422f88d22aec2514159898610da095c12b02b105fe0b78176809f0f8c5fb4025808e0114012804f02fe275c11789f282ff0a4414b817f053a011c1178a5482ff011c60f89da804b009414d80eb02fd0a6e14d804f03c2011422f822f055e0a544fe417f809e0a440bf432986ee0cd20bfc17f06a50b7e189832485372aa4027802505360a44075832905be0d4a194cc1f002a002413a832f0652301c24a8350865f125c1aa432980920114157832907ba08bc4fb43298d4602f42fb42df892e0a4460f832f093d0abe022822f14050a6e027829b02ff05fc001429b852217441a8804f0522012c02485c104de302419e833f0b9a0fd42018413091a15fc55c84a30396175214cc4d309450a0e1b380fc82ff0cf42e0410d845a27ea027c04f021a05fc117c083023a0dec506417f8522012c60f822e809f012c5418025021a012c05a8555009229f402784d90a0605fc04c81968477012c0238a6c84670dcc169422f93ba0a7c4ef411780922a82086c0450096281c4ff804b008a276408689fb045e2b02086c083023900960258045004a045c119823b13d60114025810d13fd08ee1198045047627a408689fc847708cc022829513e204345014233808a004c004846508c6035c4ea411784660a7c08b804b13be29040868a928467012c0128117147627740868a8c822f0a7414b8025147a3074547810d821a2832012c291155215e401240958a720ca2012c045147e08cc0238025067a278414e8a1c804b0a641198a3f0522045c14e8117183e01245228a3905960afc1668a43141e0094141842e804b025429584cb0049045e02282e3183e0124023803b002627bc4f089e705960afc16689ed047627c41ee82df0a5614c4157835706b2278c07e8a0d022d0a6651f804505360a644f84a3f8096011452b8c2b148e28fa615caa9052215e252bc2911552307c1658353092e127a2bcc579092e295a614c5410a1e06ea086c083021a0472613cafb0c8114be2978b38983f0054004846308c209d260ec0130012119423180d6982f03e45fc4c13981e1962170c2e107c9303e2428c0e94af0ccc52b4a4793d60a84520442f948e10bc24f41278252049c2644b13891a13242bf4aeb876a2b9e36f8ad788221b9a553c3ad079d2a86022816294af004c00480d701a611945604a4f83b6128a506cb6f13f50fe628481ba87eb0fe422883f493f7020c09146398be610442fd44cf899e2b4a2e7c4bb093d1556025804714a203ac51744af88d2128a16cc2bb08110a0603d82d68467000c0f0c29106a5072e2418c12829f2cec249408d8a1206da002c0830246306a001c08d141a000c00280e3029e0d2431c818783ce305a0a7c003011a001407181cb01d6173c041812304660bf40258045002600241a682ab04a6053c0c381e10c79061e1888b130651053e009800903c21922002c1cb011a000c0758a0d04660bf402580450cf61abc1a482ab0d26094c1ce8aff0659000e0e58a0d0b9e) (ReplayFast.packedGroup 6 0x66c2c949c381f2270a507c4bf141d28fe03481088a8316545ff44ed8a8213b40794a3b81c6150427680ec94230c1c2184a0f8902079c24c49f185fa104c21b49ed833606da4f5c24d17e1278e25f843093870dac226849e8f4312fc17346f58a1e19e40cc85a5036d1a9e1fe8bc08d43031434fc43f147d1a0e1028a3a8cf313dc0ff80f5020a01a40bd45a5826205da173c2e70b49169e19080fb06d513e610e848509690cae588832a89e70e1458642c9827a05da162c0ad058a0b240bd449b81fa15ea217c42f09690b1605682c5093613cc0fe81ff089e06ac24f82c3095210d2279c2c501fa007c51382bc8937130c0bd869f0592127c15e844f003e0f4607e81fe869700943404325848604dc0bb42c586e62e841a742c3858605ea14ec19b1665090e011811380f205ea083c17702f601e4099802281b32ea404940ad820e02b406c816d02250366056810700f60dec06c816b064a27ac14e8a8d159e2b9c52b8242853b1b444e186a6815b02b4083424388221a82083c107053a090c15f8a0e849f03145bb4243848612742d28243058a041c33c829c84870a740838a27057a093c12183d0853b041c14e82e705860b045d0834a853b126c14e810701b2169c51384f3057a01cc27c45a780b60164164811f142113ce083801502d6019c51380928937041c24d849d09e6007c15e85a585e610da279c10701f9126e08381f503ee036402d8059055a289c5d089ed057a093412787a10872126c22e846709e61ba436887110bfa27c4353429d93c6041e0b680d900b6016403382b7053a03ec3418079004616842d2859f0b4e03140834683853a1a0c37a4bf797d203625f6c5810a9a2ac25f4c55516e20ddc00a8b9302da2f9603d8bb301ce2e845efc30706a50fe61fc84909767019c1218333004603dc08a4b219642124a5b8c16d00ce155400a8b9315662dc2269c067004603442694b718aaa0ddc5d08b7106a52e4e1bb800f04e201e415e830305ad2dc61bb8263060e0b5c03c8b13003e0af4179843487a30f440ba82d696db0e744bbc38512ed2da64c6812513512d9e1bb827101952d3e2348b4c9683078c0eb46b986ee098c58980ab0669155618c83770aaa0daa2e6c4b90d71155615982b700ce03e407d80350632002458983770b9a09bc2aa468b804a1a2a595c0250cbd29be1028a6e96270ddc131855496170ddc23185ce8aab034419a403581f605b418c83770aaa008c0398271006a0cd2523cbc110e10c261848092802b00545234af59682124252bc46900f60ab41bd831314ad2bce0608b2a95cf2b9c208896c95cf10443c880c1087e2caa567c37b17422b3c573841112d52b9e208837b17420ab44db831315e52b3e20889ca951b05b40898a8d159e2b9c208895895cf11a403d841113362b9c098817c959f10444d44a8d86f62e844e7c411134d270e5468acf06260dec03d82ad15ea270c2348a56938701ec4e185f7156a2324248846b1542273a57ac31306f62e8415689c113a62bce1c08ba317bd2b9e24885810bee142422281b6957711d410284a49543055c1fa4a8d80ce0bcc15e801504862d1407349eb93da27ac0fa82bd022a2a0e00f800f01ad0c960b681130649295e24885810a7215341938b4b016a03d408a411386f6118403d8b6f145a097c0898a47811e0af2516c0e7141f0b9c33cc3cd049e0af22fbc37b0bed044e1bd806704be09cc15e8023010e03dc09181128bef16042c485390aba2da2192c07b055a17dc5168a0f082219e4435885d06260dec192854f0a9a14ec2ac8b68941f28b433c82ad10ea0dec4308a0f064a094c2a6855916cd19e62958a4706f612ec4f58679086d291e295837b05e60af412180e70cf319e44f64a2d945a215a522c3ab08d62c4a521c24f04860f322b4c19b0ad22bea021c207008529061328be2947f124427fc5810a1214e427f4a3d821e0c9a51dc4cd15f528e607a810293e327c41924a2d8822214a515c41110d50fc623f83f0929f0e041c2894e8e430314060872081b3289c06c43f987f21602192c31317bd0a4e192834105260e6a513c2f3060610d2510cc290655283e42b886110ea0c4c5ef8af3064927ae2c884bb13d527a6100852e93af216c092884e8ce3283c4e040d981b227a44eb81750ce20d2e15e824306960b5a507c381135d275e06c82bd002a05f4033816b13ad283655c8b0093fb027403f49f784562cf424749f18626031458549ef882223fa4f4c4bf13d22e82338c49d13d113ce20884f312da25843ec89ef12b113ce27986710fd61fec5a78b4a89e713cc277858315e22d2c24889a693df04142a58b7893db12ec25a89eb8892127a3d0c439097627b42fb841110a621ac3d089eb10b927b642088570f4a218443a89eb86260e045f649e7882221724f1c16b00ce130c34f82bd002a090c4f189e713d30b0421c49e7968a0b5a4f1c69f00ce275e03980928d3f0c0c179815881b302b406c40db88be036a01ac03502f902b603382b700f60dcc07c816d1726044c1b580ad089a1a7c5b7812281b3036414e470f84f20f92373c3ab082a101a35dc0c5163919e61858bb0853b0dcc1b5832108b6115c229844d061e07ec24f89e302da05ac14e46398612099c16b45fb844e11b45a68520853b12ec25f82b300ce0adc34f8bb30402011402580250bf6))) (q (q (ReplayFast.packedGroup 6 0x84c049475391021d4c07188ec97fb0214111415f8262057a5efc47317bd2b8e1c68ae297ef07a45b94517843a145a571c31515c52cd62398b3509452fa61028be5941a2aea056c31501590a5e1db829689cb098c2724bdf8a862ae418a838d0686129c06e8c20970f0e345c34b35966a0d0a5e2c313170f16042bf854d15722e1c1af4bb9860e2c9a5d9c4c304612d3e5988b4f0b312eae0718a4c827f097419a4135826a04fc0114ba7890e055c1db828507ed2e4e2618ac0884312ec2108432963f11bc58f4b75884e0e42056c47b01c602b2223c47b0336111a056c0ad06bd2dc636784a68e171c2c1ce4b698a062bf44f6476f87020e143b7432587020c925a8c37501f20dbc5b14b3384aa0b7a595c227174e06e2184c50909cd02b6056834285e70bcc4f582bc86030c041844b2183da301258cc37f0739036618a837f01b22cfa582c3cd054a10e255ecabd09212b6e2368b50959712f41c884b6948f02b455847a181ea1e82521c31506fe2b92516c1ff16ea07ea515c47112491506060854093af0dec5d0498581822f1a4bbc427060a10c243bc37d0969201656d84908f4f11841d68baa8f430c4c5dc414382860f4a3b3c2eb05660b42008c06300221a92382c68b03f11bf6234846f08d6231237bc31515c90dbe1b782f1072d1bd637a885b06fe213a37ac3850702211a35ccb39148d1a960fd81fd00ca1a2a040c06300ca07f200bc0810246005a345c1b10366008a08ac06300c20452088c111022a027c09145e1897a085425a45a588d215f2298c48702ae0eb41f94107861e11140834325870a239217bc21103561d9a143c3f707e60bdc143424d816a15f2121c26917c5041e58c833481b3153c2938ae4815b149c2a74035964206ea00ac243006a02b4231837707660934192887310462e4c24f8be9097621d4136801501b2041a192c0ad06ee118c2e78035015a090c12683b306ee2e4c19280150a62243c4e98be901b20cd405a83d10d06231a298c0ad04862e4c1928015006a0ddc5f480d9066a0f44298880511921bd4565453186ee0cd405a84690b4a0fe2192c07b015a090c5c9824d0649041e19a83d114de204a00ac01500ce041c0b68ab28487090c25f80ad09a70dc45e242c384de0f32121c0ad06320dc4140836b04860d4a01ac2c3015a093401a449b870225da126c015097e118c1bb8ac10f420af4010801f001e093426942c3815a0dc401a84bf178903fe1028b30808702ec3414035808600d424d80ff0976290c29840ff808600d424d8863015a2fa416180ff0a610b0e1bb82c310b221dc1c087a7020e036419a82d7016a01a41ce87050211126e0568b0b093601ec056803517260c961bb801517be0c940734555915e23ec10289b28a570e04281449b882200d402180ad17d2041c06c83b306ee0cd405a83d10592272c4838683117d09c61c683811309010e056846306ee173c05683b3006a010c00e8021057a02440b6826d0935010e056803506ee00545c98be5015a00d40218be908220ddc033801517262acc1d982710592036440f83350a560f460d58b33015607fa138c2ad07a101de1bb807704e20b5a1e8c9d710c9010e05680430767118c1bb8b6e808710440214325976605b4136410788b60c741e84043815a0ddc23185cf015a010c19283b30f7a177c0834325806a010c056832507672fa41364325815a005403382ad064a2e4c5f483b308d215543f58381161e15fc2c18ab9183e140c0d587b28aab0ddc1378177026204dc5598335016a0fe21d9c2c90ff90c963f885ef020f2fdc16440ff84de28b2021c411006a03fc0568463055a0ddc24f84bb16e20b240218b0f0dea162a082c38d13010366163817a818711640fc404396d226e201ac0ad08c60dc45b780ad06320dc4140836b04860acc15b804301b2169c033868b006a0c92021c0d9008602b418c837105020dac12182b70b4e019c2aa8b2b0649010e06c80c3015a0c641b8828106d6090c15b83c101ea169c2318067093e155425d832500760d2c083802500861a92061c0ad06320dc4140836b04860adc2d380670aaa18441924097876604dc1e7404388d212442c085890b1613c42ae8525020604141ce83a3044e030c16d838b012e010a121c2630d720c1c19a803305ad036606c82b7015a0dc418c836b01ea169c1408be904861044483424397fa019c20886f7048605ec0d8806903f2041410084f51609041e00480250d72178206cc0ad06e2169c5f4810701b117ce0d5821b03f1041e1b882b70b4e0a0403386fd0822019c2f981068dfb0dc4231849f0976169c37a858b08222c3c37e810681b30adc03380d90c16041a06cc2b306e2118c24f84bb00ce28ac06c84110a5729bc40840d9835607e410d852b01b130ae05a8102983f0e042a7859916f22e1e59180f5170d302611181f897db2fb4246432781820c9a5fec4110ff52fc601c82749783105423884a2963f066c2b98b1e858b0c1c07340ad858a02b41364b8181821a7a521ca4305ce0af2599c1ab07a12c4605e8738893703f424d81fc8b2b16541964b0d870a128a567c27908022b3a573c279159f12442c3856707c92a360cd847909911c3e1d584150e1d15261e983cf04e62e02149c55d0a9214fc2398311070a0a4a51ec311147a2bea52bc0c10e2d0a7614e8ab48b27) (ReplayFast.packedGroup 6 0x12c0238a6b0857038c2d7434b800e1864047804b008e0e5c3198385069629ac2d780e3152e078c303434b800e18643198385011e0e5c0c38049008e0d2c52e842b167216242ae80070c322e3c319442b8c3218cc1c285af01c6181c14c848707b218a21a5c04b00920c5c31483f508260a6218bc3e313bd072602381c914c5061e00381870c5e1864001847d054b0e143194187830e0d3c003808300260024001847d092a084406b81a30477306c08e822986ea036a108c00718760e141c086ac841700940d041a38baa0e142e04187800e00940c3800308fa0d240d0c67b070a1a420c3c6bd08922aa40f186590ba2038c2618149965e04062e88083008e004c00485ff0137034408e80bb142d00ae38983850d79009e32083850cb9001e357800702921b8c0158621004e121c0ef81a280570524371802b0c92061c375846d009601246168c4f013608040f18b5f0cd100ae0a486e3000e023c025804903360fd420981a10dde0e5c08081c90055068602481490dc6012c1fa81a10dbe10ac56b410180920524371804b07ea104c0c381010dd506860a486e3000e061c375808f009601241d683f5180e30b420984830c921bbc1cb819b0056072455e402b800e06840158669157630c456a41a18096012454c833d153505260038027030e1bac02480471552078c01286690d022adc2c0858b0a7214940a483fd0dbe082c22c84510e0207720a4caa9030e1bac2e481e303be18840418123000e01240228149152a00d20a4c0eb1405026e024804708b211440ec406b84222d02015c00703c6009e2e480e30c91001e0c386eb08da012c02484910afe2ae400386e307ea104c0158649189e0804013402b8092001c37180450056059a003c1870dd6001c0128681009601141fe89e10dbd00ae0c3834f0b921bac23684910afe150c55c85810a12023c025804907ea104c01584830dde0e5c55d8ae30cd21b140f482810c422f242f6402b8092012c6038aea804f072c25286ee800f061c375846d091a162c292858909d615fc2a1834b008e01142e4800700d61b8c0a4823b07c609ec256802b088a07140d08343157e0df437785e10cd227d401285a90076026c268802701d9026e04c8228805701ac371823b04f60d2c1f080070292061c1a785c90dd611b4246858909d616042b080250d02011c2b9830f062e0c54362837109c200ac07680b5066a0a94538402b804a1a042d4804b008a00ec17e809b0082134401583cb0dbe09a415540418052010427144e1808e01144fa409b813603c2256c06b0dc608ec1a583e307c2001c0e181870dd611b42468581008e12240caca75095a12ac5338a73038a0cdc2b9406b830e06543754007830e1bac00381950dc5001e3248187069e1bac236848d0b020d2c003823b07c20f8c0358573030e1bac0248047033207741008c0f02032af4377406b808e29940c386eb062a1b141b8846d091a160428481df0c42282c08340078c92061c375834b0106012c02384850dde1a6c0f1812314a219240c386eb06961214377869b03be1884047839708a60d3c2e4846d091a1604278857f0b5200ec1f083e304f609f455f822f030a046c19b838d0992049c362819f029a0a041b8836b09f613f42f680f5000e138405d806b02011a6e0258049008e29840eb83e310f90d2e0238049030e1bac236834b14b1135e1b8849e869701240238083069618840f484d68697011c02481870dd6020c1a5864903c6135e0918a4889a3135c028434b833613440e941878092011c0098009143a0d2c0c383490b921a6c61781ed0c42035c0608a18985f061c0248047143a29620c3c187185e192250eca1d141e192250eca1d185f1abc07185c8943b172450e862103da2aa250ec1b5143a00941a48680943b188400980090d36035c060804b0092011c50e8a1b07ba1b8c23f8c2f15d72bac1fb4a5f89762fca505c539004a1a041298ad304c61a6a105c6af079a094c1348ad30d3506562d4804b0092011c022803b07ea072c20986ef045e2afc100811b189e1924102820b0d5e0e3c505819514bd313e0258049008e121c616845903b930be1d6804b009230ba626c04b00920fd2625cb5902de030a624c25305fa0aaa21ec07b087913961bb84e480db12fc2af404f87c601b40274501814a14025aecb5d091d311e05d857c96c3109c5b042198432024a5e6c3ad179931161c08b0293bb01ec4ee42d580c2019c16a4425884a10d22bdc2730285022620f84348023018c03280890af6004261ec48702ae0a1a130c3b104c20f321f7c3ef08b930b624383f6818f0de4063802284e309c461e89a0865f0cbc6164aad955a27e2621c41908153106031806503fd30fe175839695b30e5c1b6487d84022afa266c46915b106be26681b6822321ec1c0887c818f031c07b81108353121c0d6845c834f069c0d48022835b06b40d74a9f810a021c21641af835e008a505c9f5067a282a52fca5f067a2a7a55ec46915790a662348298987b0e144be4c37929e30da61dc6ef0db20dfc3604c3986fa08ba5e7c07b179d30de4a8838d12ad1dbe3b7877b071a1dc261ac78306fe1de2619c48908b9240e47d8381120530c628a8598985f11fc1fb443d86f60b521aec43d06b930b6235899298430c541b14c1f895a11720f9c0f503e60d841be842e8427)) (q (ReplayFast.packedGroup 6 0x2a6c171818905ca082419c8317024e054a002c007156e15fc55c846d0336057c2be80b5000a17520afc049070a057c59841018092011c60a404f805601ac30c804f016a0404360804900262c3c2c0850905ee309a080c6c10092011c33185a5161e04040cc858b03ba1494380404f80561b040278b7d000d013e012867b091608441a7831906e2071a015c00700561af4001804f041604a600980090692035a027c02b0b8200ac35e80030c32001c02780c103921a4a027c02b0d7a1864360806b009e04045e9802b0d82186403586bd009e07bc080c6410336198c11f8b2a809f079c024801305ee0012015c007005618bc3198385000500ae094818500d6001c0258049008e061c23d819b01c600940158003070a06841a486ab062203045ff8a1b143214dc26483a507c20fdc384402b830a061c01280e3011e0e5c003871300560d3c1a9810104c6013a0c3c129030a023c1cb806b000e011c0ec802b0cb208ec0c3822d03c6298a116c04501d6078c5044187840601240238187045a3032101c047040508ee04180470246080e3438a3301d6294a0ecc0070006084401381d903ce00120ecc08303ca08ea094c0070026002406b8129005607261a4820a8253004c004818501ae0ccc068808f072e01ac001871306a60a4402786590092011c009828105ee06ac369867303ba2f7c1008b00809f11cc317804b0092011c0cd80e314ba29ac534823905021b4c18a8ae3166a1514172804f025215ca0d1c47315de2cc20c3c047030e2f5432c41878c5e1c4c024804703ae07641008199162a2cc20c2c0070ba2068c001415f83922a6a035c06b02be061c001824d030a121432c8083008e080a0c2c185030e023c1cb804b152201ac4fd418580d6061c0478397010601240c2812314fd061612681870006057c389806b030a001c1a58659070f0814372434b88ce121c38183e30e1509360af818700061af20c3c15f000e061c35e847d004a068423e806b000e020c00980090692125406b81231836068a0c3c06b02be001c0418047030e00ac24286590407174409181f11755061e0358481000e0e1423e865d0106011c09181a301c612545264185800e19cc001847d0cee0e14331415f80d6057c331806b02be16cc3058187000e122c23383850cee121431b81f103360934002415f830e001c0c2815f0b8a0dfc2e0415f830e06141a584670406122c0358049008a07c400280b502be0fe21a5c48504210a9650283a2830b061c23380070922162c292822b0b1215741d1809d0076089c0c0811b05b6114c1be858109e20614012807e830b2d4c0c24203830e001c233803b0b420a94308860705222ad42c4858b0aba149430c83870706089c10183a313fa2bd2152c485054a1862171c58b0a4a16242ae83a104ff0274115423f8cc60814320423d8296001a000cb290532062453f8a9114022bd417283170001065607c81fa830f0654003406b80d6001c0c3819588ce2dea0a5cb3b156d026e245834e80d7065400381870136052c03541d5818a2bea0c2cb630b3d052e242837d08ce114c24885810a1214e40a58185041a0754004801301c600942dc8afb162616aa106c6410b82179c0e9c19b188d061622a801301fa2b420a5c485097a052c0c2864106fe19120c2c4bd08ce052c22481850b821ab45798b2f0d2506161bf80e30b89052e2248c1080d7001c0a5821106fa06540c3846708a62d8c2f3806b004e066c62381a280d70124023806a8297061c0038ab70b0214e41c2821106fa0654224845316c6180c0c28b1d0d560dc45b7409b832a001c0c384530296084404d8385004a06840d181cd956e162427585810a722ffc355837101da02d40e3c2630669026e0ca814b04220df4003845303462d8c04180470026002404d85e6830b02ec0d1414b832a061c0c284850c82066c24186b7097a12841be822508ce012c02384911776161c2bf82010ace144425b81d30826052c0e6842b038e0f5c53641cd8236009422081c705c608f413f852d0a3208320e3c0250cf6119c22883e507fa2c1435a4185890a120c0ca8007030e119c1bf8383039a194c366819b156e2eec2bf851103a6061418881c70d4506160c28543004a0d1409384c9047e2b0a0e6c00706fe061c1be819508ce0734248857f0a22150c1a2834b0336074c215c3e1163d0d2e23384850922160429c864503ab12f4242844908a62d8c2ed849f06e21aec31e41cd800e0dfc0c3848b0882111419b81cd038e0d3a0e6c4bd090a119c228808f0c8a009455b8bbb0cfe161c10085671596104c1f283fd160a1b220e3c4bd0892135a0cac007089218641a584bd038e0dfc30e81950622135c30a41958c32071c1a581870c220df425e8467092216042c3857f0ace14440ea8195090a181c241862908ce11440e981cd0886080425b841307ce0ff45828624832b150c2338345090a181c2418629008e0f8c1f083dd03290756242842b0c0d071e1a584850c0e061c30c804b0092011c0e381d50856296a0eac1870696071c24286070c32119c248857f0a220754222833903a5075623381870c320d2c2428607092215fc2a18ae50b5d071e2428607090618a430c8467008e07541f183e107ba12342c0857f032a0ce40e384c883ab121430384830c52012c0248047095a12ac21581d4895b) (ReplayFast.packedGroup 6 0xdec168406b883201aa11ac71d0fb603043d1422d82de05ea114c72116221ea210bc13102fd08461ca808b012508360ef8185187d082e20f8432840711cc51541df897e10e208ac0cd06f204520ecc1010a050186033806105a5075e25d8a108117022c033806315b1074625f8432839b06ac62041cb80ca018c5cb41c9838e05b438241c7804603ec35241bd80ca019c2b8419f827205da05cc19f017206e20d0c0a1005d02362b0808d08860f2a0cec46f09b627b20cbc3cb088606da0c4c76f186a1e320c3c48703b9061620d84b9086505960f8816082bf06740dc4151870212ba0a6c46d06fe2b720a4cad306222bb2058c16f03fa07e422c80b10506103a094c3b51885049e1bc8334823b077c0de410d85d20a32080cc0317b503ae397872b070a1ce206fc7d30f920e043e340d785de092414740bf8576137a05bc3c50539023e23584150945020e276832c80fb0ddc16b406b876a0fca024c2e7083a1022003c7bb000e01243dd405183d2013e09c8ac88093130c3fb8469009215fc55c84390866104c2528201008e029408e403189862a9c21c8433079e0f4c17683af085a2a7c0c8816300620a9c02a404980921fc400387f70d4e1fcc2618433083210443fa40078be2001c0f784c1046208dc21c84330097064c2804049894204f40bb80490fee2ce41e783ad075e1fcc20087c91722130c21c83050a5101261ac81ef184a04b40b04047898608d2022c4cf161d00ee01e8b42804f02740cb82ff0a361412009c3af0815002620d8432800b106c2054003897a0092000c0050002020c02480130006048c6058a8b004e29ea001c013000a17040018001010612f40048c1b069e0474012c463165d004e00285c100061af430c800100d6023c0248047007612f40048013096a0e4402281dd189e066435b846b0afa311c06085e70d260dd40124045811e000401d84bd00d6001400186bd002612d41c886190c8211bc106837501f207ec227849e80271af430c8049008a085c320846f152a164a004c001097a004c00480d101ae3074597403b800601440004025804a19ec024804703ba116c0e34003800a1864012867b0b820004035804b0092000c25c837d096a04a41a48693018230140868a35145e288c013c3dd03961ada002c005000201ac013800309720df425a8201007601ac00385e10c16013c113403b8076038c25c806b00060df425a8201000e0dfc23d80250336074428985150a1214e42908bff00fa1784113865e80fb04a41a4869715f601ac001837d0106175c2f08123150100ee001800706fe00942dc85c502520d2401d82290b7a16bc2d58a3c8077001c1bf85c50106012c0238123150216ac517833d142d009e00281c3004e16bc2e88ab70b02142401d81f113da04c4024804502c900ee1a7807d06e200ea03ec00100d6023c1c885e0807702dc0004027869e00140008027007601f405bc463159901f6003808f01060dc41bc83310722187408e837f04050106100887680770004002834f004e12f40718463029200140cd8001004e12f4071806b000e2adc5dd802b8b1208042ae84b506fa0e72013c0e30386020c023812303e22932002c025000e020c0248047008a00141be80030056048c1a780410076181c2d181f10c6e196460d8c0b156e11b405a8333149a27e453d82e307f22a1406f80268077303c000402b800a0df40018001000e00ac0a586588057078c6004005800201ac2f08001000a303c31b40058056020c0918001008200940258045000a0cf44ff8c0b01d628bc01d8051981e07c201dc1291555001601580830246012c0238a51066e0cec02289f3000201040028101004a00ec0af82270a421474274812701da02fc05b818500a21354596814d02a201f413d84d0830b011c02289f30132292a0afc00100d608040a9c4bb096904060258049008e292419e8a7c809f184402580450a3e148429185390b06157455b862f069218545698c49074501060008c0f0b6100ae0018001047a304a013c239008100166078606800301ac0038049008e00ac0278ab70afe2ae40008633166208040028c0d0c0d00160008007011e0e5c015804f0c662adc2bf8ab9030a057a000c02b009e01ac00281010002001c245808f072e0d3c1a98027070a061c14c81f108262e42013cab70b1614942368049008e19742ea81e30cee089c10081dd08b6066462381530af900060038ab70b1614940478397004e078c4fd80010e1219dc1138201189d0006012846d0096012402283850532104c62680010cdd009e013865d0ca60a642098c4c830f2adc2bf8ab908da012c0248047070a2cc414c8201082607740cc83db030d0406035802b009e00140c28100830f012c0248047153a29741ef8339099106160158007009e0e1414c84130386122c5c881f0820300ac02785d5004a1a4455b857f0a8611b424580e3069e04040e682110dee1b62080c30f063208441a14005800e2adc2bf8ab9004a122c0478397008e00140af8691069e17540718a6304220c640e64005800a001c04783970092004c08082f70cb9054e05a860306f2071a080cab70afe2ae40258049008e0e14598829915462a6c1008413062e075c1fa8652800b001c55b857f08da023c1cb804b0092011c01d8101000a009c2d1865d0c6e0a645948a631546)))) (q (q (q (ReplayFast.packedGroup 6 0x156e28483c5036d15260aa8bfa87bb115c1ee451b831a295a28cc41111a10006000851a80cb00040324135800204d226dc00109b5050e000814284b7000412d404b8002012a089c0010225029600080a4874300041d0429780020a5a1ebc00107ad09160008244839300040e441a9800206a20e3c001038d13e60008704818f000406342138002084a0d3c001034d06b600081ac8603000418044b380021a2a224c0010a9110260008bb087db00045a442e1800215d2049c0010125008e00080228583000455942738976121410e84f9182e2dd4259421998522ffa0c6c0c5017a1c9a0b8cb190ab611b45a6404980022ef420d800502b22b341858303058208640b88408800b00042c6841b09761124225813f000a012421b818d168908461bd80da837f0bf40df41f5882225220b8c451027d00e600083af0576103c0b98171007214620b8c00105760ebc207817300de05c4139825f038d05c60008b8505760dcc56f830b04220f5c0b8840c80df000405f80fb170a0aec0fa82e1081a15d4185806f0465030e0b780c305ed0cd600083ec837f2c1c1d14127866a06fa066c0cd024d166e1b88b948b27127421b4117844e0b6c04e8181023601fa000c1170001164605a82e2866b116c19a457b83da0d4a08bc139022d15060cd85408aef04c414e4573842e06722b8c2011361151e16c84571709052e1c2814a8a8b05cc0ff453582de2e2c0fe844f08b206ac24f84a916b1026657a809901e50846181830b042114b610e813e8a271bd42898850892b11b424a451b95660cd228cc321063e008a265c17502c9019603284ca8a2721941c68848820b04144dc451187020dfc495431d88c6161216ec2dd13f9096e3458a2c801312ec00441438286025c12d401382de004a09ac45b06360c7409a86f287e7115422c83f28a0b09bc344450188e20e0425344fd8a120102087c10f178d13ee5e38aff173101062ac851f044e01041ce44ed85d2236a271c13d059b0f4c21c82cd02f913861138b3d1671050e0a183cc847708a411d87df0176211226fc4110151050e0a18b6a89b704cc09d802289b310443c444d791ba105446f44d588260742269c90908222442267c9ef1201133643f84111101131e0628682896b0c541c68340895b273c4d7449588de11a445444818822266a216c27113650cce238833287bf11cc5864017822a005a09fc4bb07bd006e1bb813e8017006c005432f89160cba215c37116c90e561788394802311b4567400b80160042197c469065d0f8e1b98766873712ec4bb4345897e2842125c06f0c710906120824b06690a9648f8937070a24b211ec23d02cd02a61a284bb015221cc430884d156e0a942c4434590c221d41a2838510990d1643a8861073a02a4266887284eb0c442fb40a9897e02a2130c371085908fe1c08b088153117c560823f10ce213439a8a0f0af6025c40980e3015201b441940a9909a09d408f862b0c5a0a441a6837704de0984559833517c60a2c054886d04f2294211fc7a50e6a09d44118861109a0e6c11f837d0b9a08041138523054b1574152423f884221b41a28861073a15642ad85390a4e151c11f883306922f5c420423f874e11dc315862d04f20ffc1a383e501c6104c4098bf3044208fa1cdc84d10c2117c43a838508e60e742ab8ab9161a127c209837714220d321a2c2751046218423e848110ea0e1c409434381c60d0a089c1f702261a2a13ac27510c221d41a2881308ea2e4420983e30856215a1a2cc2510e610ac42b88611722104c13a887502a2166c2ae8381068a0e6a215c42b10ce11841ccc4c315f10d1617e8b2684eb2e445dc842110da213423b8413106609e41cc887308022b9c59284410afe150c13a834506fa2efc40980e30e6910ae430849510e621342158875070a12d2215c49510e6213443084ad0f4a130c26384d910da1a9c2c08539099e0dfc42b84d3108210ac58e44cf90c2125443984c709b221b459d86a6898f0df4430849510e6052c42640a597220294593449597ce11f4426886110ea0e1424a44ad89862184256837d109a0dfc42b8375138512b6256884c892b218424a8c2508ea204a25ac87510c211a424a44ad90c2052c4eb887289570c645a8449597222c9c241c41305fa293a132c2650d1110b600a8b64885702f439a441f874e0ffc1f243e7818a040a199c3ab082a0f9a173c13d154e2d5c29482c8814b0bb45d98b73014a0b9a01bc333006d05860a3816081e3038c184403f828e2b5201ec03f007a03c21fac59d094d0b861f6840e84eb11dc2a1853505c100de01b8a8304e908d611a83f5017a031439943f58ed202ec41f4309817603b41848afa87df283c45d43eb893a10e21f1c3810e150d7e1c08ba306bd0f8613889c482f305bc0bc403996ae00e42c743df883612ca1eec31b18790f6e4f68afd15750f5e20f85768743069c0df423f95ee08fa1a5c21d09650d0e24980ed09d6162208ec1390239003e00f800f01a10cf605e80c10f3d0cee1b98465093d0ce618a8b868663081455e841308690c5e0b7812885ff094c02242f782de103a177c2bb081d0ba609e8aa685cf064c04942e581aa2ab2171c1a5037d0a3e1f583ee8507003c02a424d85460432124c48b06a509161228bac847f12ec0498b61098e164211ec12b02d108ee114876c8473) (ReplayFast.packedGroup 6 0x9f438d837704c6049c05a816884fb2f84072826781c6099a136c3ab082e09f41f242238522059c246858109e210443f186b3031e26020fbc1f7044507260f881c883ef021409c8be101ca07dc3a98267823e29520fbc12f0272099c0b38085091a162c292858109e207dc17180b5044e080451c835683ef02140fb871e84cf059c042848d0b0213c43f388ed17de08041a0835684b71044474425784de0f4a0fbc591068507ce2cf8944835b0ec40d6401b8636006a0e9c1f703e5060e0c182dc838f11bc0e940818102071a128c08109f104be097824b845209220a5c8a7116e052c464422984c60b12097c12f0447122c0f880850393047c545412f82722e74245834f02720b8c05a8051034a072c1748465010a122c5f080cf01220a5c22e812f08ce0324247825d0b02162427884eb02fa0d4c08f8069050a013453c8a8f021203cc1e4871a82ab094422983f6825f055409741a7833206520c7cb5301ad05a6248858109e204ee51f817c825f05b4097409181220b02099c2690d11024e3c88741040a1d3a048c16d0a9102160428b0b049202140498091033e0c1c2728435144e14a2069c26907a502461248093177a122c013808503222c9c21c80d30976024409d8133031e0b0424e8169077e118c0d98c3283230c1c124409384920c1c212808509ca289c5de837704c60b5c039809282d30344011825900010216124808502d2063e1838bcf0abe09b421a8a27097614a20b4c249010a0c1c0738257004e10845938bbd173a05a426d4105893604120b4c01f001a03dc12d40d385d204f434482c9012204b459382a702c502460b2812d02ed02161248027177a02440428087061a10e4593849d0976088c125807305ae0b4c12b81c9057902460138169012209241cd8305164e088c2af8a27093a0b44169825704ce063c5de81390742069c06980ab03f5063e1248305086a108c013809107362c9c111848b177a13e409684ca82d30924132803d04920c1c21a8bbd02d2067c0c7809282d3035401382491772122c0f88307086a104c2af849d023e2ef40b48131026604ec0c8822882d3035401382491772122c0f8811f02d228a453b82a90bc60f1c5424191860e2af414c820106fa064400a85b9004508a6143822914510a1618382848323007c00684f902d6024a0b3c46b061504ae0b48167025606445c8428584ae0a141554389977209221a0c0f518560b8a197c1870a6610e4025823686030c0421a430b88da11bc45242cd818a1652143c845053a227a13dc13d09760b32103c3ad040d0886110842914bd097e2438be3075a055c103c25f050d009e0138265049106b612f83cc82bf0f4c12f8448822f2dcc5de8b91164e012c5d940dd87c60e5a05cc30b0606024a013c027012b167c01ec4bb0abd009e0138095013600f44dc80b913022adc2bf83d90956266a05cc027007a26e404a8401014a23fc37086dd0fe21e144c080b9023a217205ccab70b1614941138209040e1624275857f0a861604284846b0176311c05c80f301320fe40af84450052134401d827b071e0d0201ec09508d6100401380a5007a242437f86fb01af12442c585250b1215741ce83a3022e2bd201ec095004e035c01e846b092216242c5855d0a4a089c1008c1707e500f606b8095004e11ac20084910b021624278855d01ba00f45c787e2807b2d4c01e40dd82961dca06bc027014a052c4744095804e03744e489b502962622013c0dd07fa009c25780dd07fa009c26789bf0f2a0cbc4c98491035a1624400855d163212ac4d6402787fa03741c48787004e02544b1838b0f0e11a4248858909d6035c3f98411096a26ea06bc0bb01e60c1c2728263009a035a04ac3fd01ba11a404a838a8713100c1fe80dd071217e401e814b0ee90e261fe80a501ba1d44475838908d206ac1fe80a501ba06b45878b4f0f7e080460b833911ed133e3ca8971170212ba25ac16f04d912be08e88708717047442f4389823a2082013c0dd07fa100c05288cf1276009c4a3403d961e1624275803d0b1614942ae8469073a0e8c57a822707160e2404e820700fd009e587858b0a4a16242ae8469073a0e8c57a82270712081c01343f389360e72082c10513350d1e11083008353118c16081a8854705b40bb421b8436024a064c0cf0191078e23483811009061e24e843281bb145c06e80a5977a078c05240dd830e121c0ab806b01ba23a413bc41111d9037613b8187090e055c03584cf02ae037213bc187090e055c03584d2830f122c0c3835281bb2c3c2bf8543157211a45a783df070a080406e4187895e12d41008abd08262a84151843481bb104c55083f304ee061c06e8346895f12d41008521090e055c03585fb095d12d624381570b6512be208899684d70c1c21a4095818212441fc857d0b020f1c222809481af035c15541ad81760f141fc40cb86f2116c0d6826b01950f661c6846d1572150c25783d9096916e612b82d08193032401145b3835607ec05781dc8b6308045a74521844e14842c18ab7131916be1c282988b5702ac0694213842613e22d4c41302620f6a2cbc4191721156e1c0819b188a14bc2ad85968b4b16944a245a38b46222a09ac2a507020e344904115822a04d22d2c4111295168e208888e8347038c0d145a1870207622cfc4bb063a0d322bacbeb06c5)) (q (ReplayFast.packedGroup 6 0x57e5078352828b009c55f4097812e008c0a2815e831b0dcc06d418788be12e45604179882a02a20b8c0b905a505a61d782d8829302e416b411582de2d5433c82010b3a2cc2084cae9021103de40180c512e501d64b780c50ffd01c62cf88d4801f003c120401f803a003400f81a9069901460d5822d171605bc0388051077603dc19a84db00ea05e2029c07300a5006e007801a81972e9c06540af84aa0452050c0af014104fe2b183ca818f2d9c0634111890a04fc1a38110822b09e423b8ad3029214f41be8567022a12c20aac1ab16a902861b880a08033006401140a1863202820a9c2b504350456209841e81130be421a4077897602e4262400b83220e240148007013601dc005825d057208e2005c0890222002c25981531811044625d84c481af2ee41aa40c982aa14ba003c04f000d02de12983ca811708ac0c1839e800f001c0148009000e00a418b808b07fa100c00380c902220c1c06b80b7066221c206bc5f90dfa194406b88b48223001c04580c907fa100c5de80291062251c446820500de24c42ad893a81930ff42018bbd0052233c183808902de05fc05a81050366136a058c2b50819022e0038029011612ec058821f0191022e0038029062e1bf4247858b0a4a018c10082270116001c0b481710052018c10083170dfa123c2c08509022215cc44141118a5e0e0408887b9179204520b8c00700520c5c37e848f0b0214240bf8131033a06ec3d880bb0e7d018e0b7810500c62d520b4c0290af2123c2bf858b157205bc5de810502d21ea433c84b300f208b20b4c02902de0414292817102d2061c27086790402018e03181fc82d300a440d8169100d05c60b8881c830f1e64295879c82e32f6c407408b800e022c01441599576055428140b582de3022003c007016a021209cc41b03ad001e02784110766001c05a84930b02142409c81870ed62bea09cc7dd0ed61a7a045c373011601ba05acbbd009305bc1168105175201e4109841d06060562003c0a9000e2ef40248579108a123c2c0853902de01bc11681051752216c03c8b3305be084c41b8253083a0ad418280b4800f10440278007015205c459c85810a1204e40c3c6a10766226a0b8c0070f6a02a459c85810a1204e657d83b30ed501be15d82f70186115c03740dd8576098c06e842a800f013c2cb818d0986061c18e82250ae62ce42bf8ab9031e05c40038139112d063e44a86a10f5d06362618187063a2ce42bf8ab9031a20ec0b88838831b130c2af8187167215fc55c85810a7215840c68171166620b20c6c85510560e9c12a82170795061e57c844d08960b645c284131871059610080d2824f03140dd83c90655011e0bb804702f900e60608218804306f401c401980320082082c3bb0209044e027816480c7018c08940b182de02c42174047897a08540b5804707da109c093815882e305444f881e282d331140a882010826312a0b1c06300ce0db20aec4850a59054e0b980c68273031421f84ff091904be5ab808482572e7c144840c824f0bb417584b6823b11ec1238a4281df0e741be8571044d03862c78084809f038450780e11642013a070c11d009e12ec18e834e819312ec20d858d014f02e421b409182a6058a029c053014d01ae243815700d501461eb840a809f014409c817d05c60694027810b1459013e0b8813905c6072c07780c90122069402781ed08ca061c07084e481df04e4171817d00660694028812681c312244f540b58b260b42048cbcd00a20c5c014804f03da06940e58465030e04e40b882e302fa02d4019826b08260d3c0488be1019205a414783e9052e058c097845d009a119c15b80e101de04ac20889d281df03bc4ea40e1936e057407089ca80fb098c03e41878af6013a0b8c16d033d05561be84130a8d03be2cc84e908220554077416984b203220b3cac7168d057648388bf040a272a0aac8c701c62652086cbb5021a10c20a9c0a30871052e20889cc82832fd41cb4135882226ba097c3b702a904ae25284a30aaa240c1c08abb1171049e2d58a2c822b1d2c1c0874c820f130c197849e820b0ae420740e585e21032070c10516e102861b7836a809709c41f0842d06fe2662017c4c3030e08dc0258230805b07a401680e1005e02845fb40e181c20d4a016c10701ca2fdc0f4802d0381041e072815d03422dca072c35103d603865ec8c250255033e09a82a50a22250202ac98b134e0e344e5402f805e015406781c081a712140a940218042136c15140cd88221cc204ccac5002900ee0c6851b0f3500a604d802902660922014c0d304920a440978167010a12342c080e50052195c01d87b5116e13c40c7403b81a600a401284bb029500a607280d304920a440978167010a12342c084f1005210443d9864d031e22ca014c029019a0922014c0e501a60924148812f02ce0214246858b0a4a162427585870ace16042848107082220443d9864f0e82228c45e8bef01760264136822b01e606ec07681810052038401d410781ca034c124812f02ce021424685810a1210441bc80851022228c45e88b317de08040b888ad022a098c0834115834e2912072c4cd01a7092c06940cd84c6045406640d3810a0924072848b023e2a2c0f8814101a503962458085025e09240fb81c902722f84072812704b61044133874e824f04e40b382230822) (ReplayFast.packedGroup 6 0x2e0c2bf85890b161dcc3a0874f1572157429280ff01de1e42030c00b00c201be2728229009e006c035c00d0131018603284930b021534035837709ca0c1c03082ad057604443bc8ab10f0501ae03284930b12157425080dd03120e72032c771156e16042a6806508c60ddc27282ad05761dec3b88aaf0b9e0622032c4d90f0a090c3c38b7f08a211641d2877108da0214246857f1572161c2b38789007a1e3420a83331782019455f83e5066e1cfc0e28a4480cb128420a833317822afc0a3876f040202840ee404584d20382007c0cd0e720114007873700ca1cc41378be301c21ccc35c857f15721cbc03287310e721cac07585af01a2023c209872d02d202a2007c739097e0d24395872f001e1cc4137806b0b1e1ccc0548415140a06d2007c34906ee1044054806f01b6003a037c41902cd003e25f87270e560ddc231873307fe09e4560800f023e2a4a022c7290e5e128439580eb069a01140c78344808b1cac39b80650e6201bc399804504a603842c78179045d01be39b80650e621cac17f8be280d70eb423f83cf17c612fc103815b024d019626f8065019a1ce2032c3890e4a04bc035852f00ca1cb41c0872e80d70ff403540658712122c392812f01920192019c3650632166c01980be80d701ac39940658e6e1c940978abe808f02944634019809e20d2006c019008e2ef4006817d02ee01cc0b58065014d00360068373008e127c5de801900de05ac0ba81bc80df113c5de817b03f201cc1708432808f12ec00c839700320c0c044400d801a0adc03384db02fa05dc03c816d0045003600c82b705660d9c0338373003a00340d9808103fe10240b5807302fa052402384bb072d011e1b98b5b0abe011a00cc37302c601bc1b985a702c60da418f80b900f2006205cc233039202e2037c06f009e00520a1c04f1015042e13f83a281a311b413780e1029a2fb417e82ad15c100ae5f7802b092500ce01980ab0216034209bc2210976029a066c009015209ec066412f840208140aa872280d71c94210873900d61c8c102872f169e1caa023c31d17e100c60188047022e2362023c031025e04dc3eb8225008e013c41d8765023e035405d8a34826f00c425f843900620744176818700620744209804f107625a417381d4808f011c4b481370842258a09bc031097200f448a83ff09c62582023c1d711b200c4023812f941e225a023c047009e20ec01883db078a258407dc4bf09c5011e26a803192ce03ec018800b12c100c64b380fb112e013c41d812f033a04c45ab804712ce04bc027883b01f6225c0ce8131006200a2023c137008e2582097c13d025d04de4b380fb0015011e09e80fb12ce2d5c023802881f7054c07d896904f619b207dc15312ca259c01384691672161c2bf866d0ace2ae409b8963082a2f040a2820117f21a744a88c370e1e03ec0a18914826f11840138b3903561a742438aa717c61e9c09b82450642254419c895682a7259c34e815d02de05544b48201028a104c206822d00e6054a0ebc69d020e0e244b3414b86ea052a0eac3db026205fc33641cf83662e2a0e0c253087906f605c8232829703e429a403b80761d5c3e180bb104d04ee18980c50ad101d627b813a80d3073c0e0804f10de01d43ff814b12de1a2409e825302fa01a45ee84450b29052e4e389bd03aa27440de814a83ab07043ff81cf12de013c4378075082227340ae88c303aa143427a8a3f045906f60e7896f03821ffc0de890b0e0e05bc03789ab0702076446181ab0cf22e2c2a987a0839f14144e381bd161627444858707137a10444e6806f00c626ac100823e83970cfc1ca840c838312d40e041c982d605ea0dec3b30379042605d8109179106f60de896f014a230c4c885410f2507064e6841113ba271a0dec04f10dd06ee18980c5144106d61c281db07bd063e209818e82c304c40b041a58a6200a20d0c02f175d049e23f8498819f11d40e78c311605010606080410163142429c80ce805f14e42848126804306840d28021119602c449184610cfa130c0188439026206d444389ed0a1e162c5b7802f03de2ad449441b5804202944654021804224ac0d2c4bb0162138c49140cf8372111419340cb82ba02d2010c0b11246032c49280210826105449380c713ba1f1449480b11246163c13786a11225031e5c489e3057e163a010c0cb0406008450684a4804308041028887141e06ac25080b11246032c49489dd004e08bc06387c50b0213c41be80b1124606d40fd80f5019e0f9c01082611225045e0f7811681631f2c065859f1256080c492867d034a24a41fe816f02fe04c411684dd033a06644438b5500e60f5c058821a834b167c49581a51196283c443817f035316a40e841a7840205520d2c67d071224a4083c1ef08be041a0d0c04f1051032e1748923019610643e540cb81960ed45ac4167876a059c1f840cb924e0ba42088922818f123c59c846b128d005e0d08157090e122c0d0815701962f2c00b8457076e0ee406340cb8196098c12e8c3c82af0e2401440cb88c6055c065845b06320f740d284e481970de416a846308ba032c1a941a585e60fea0d0c06b0015067e02781f08327117c56041919716116417b418f8d9e0f7a05ac46100de0ebc009816f13ca041412884b303262e2c05a80b3183d021e146828b010e0a0a007c00f0515))) (q (q (ReplayFast.packedGroup 6 0x2b434c85bf16a6042405d84ef143e2894518863f15e2074c0b782f3069502b612786c701d6199a053c0ff000a17ac2f281070b59007e00f80050c0a03fc36d805b00be0164088401f803e03fc02d805f0d8e029c2778af105361ac2053cb53000a17bc00fc0ff000a000c02d805f014e177c30285eb16f202b42a985dd0a4a06ac00f85fd008b1c045aa401f800600142ef80ff0bd602b42ee805b00be2de42a8856b01de015c02e84110dce17d42fc806d075a007c02240a781fe016c02f8059014e1b6c088c575062a1b0a053c0ff01de016c02f8b5309de2bc45bc80a70da2104407d86ca814f03fc027805b00be029c5a984ef15e22de430f84f50a46044434c80c50d06032c3234111946e03ba053c0ff0006016c02f860d0cce2de42a984f7014d043e0278616814f029c2da40ff81de0dcc5d040ef81de003436a40ef800a180402d805917d6016c02f8c210d7d00164eb80ef0e1a1bb400686d5000a196c02c805d01fe1c541c0816f02aa072c03d8a1481df275c07740ff93ae0014139865a800b275c37689d7000a1c34077c41113ba1be2002c9d7000619d40a586d5015a1c5425d8005158103ae02085c6815b081402d805f16f22cdc6224033818200c2001c00d015a000c2e9800d015a000c36a804f0c62041c35480ad001a000c36a8ba516161c52001c04f00b6043c08880030b7e0d242e1803b062a0dfc59f854f0a4e2c6c0754003822204740198003069203fa001c05f00b600cc1b0837d15622de402c834d0d86000c5df80ef0bd100ce260805b0a9e154c29384f7014e0d642fc812f024e017c18a837f00662c6c612863a825f017c1a48695184a00cc31f41278d2a00942f4411d80b6017c00786170692186c309831506fe2cfc019854f0c12149c0f28b1b183217e2088cb770222003c05e82110bb1044602f805b1696153c29d8b770982117c4c280c5158216b2087c4c108be016430f85c7184a191c0848ac10bd503fe02d805f16962ac434a40ad801a1bb436386b100b6309407f864b08fa17841be80ac81ff1bc4612864b01fe1ac2083c0c116ed03fe02d838d015b02b42e540ef8212190a075c3590bf1030e0b780c309521032070cadb156203d4156819081bb040c2a5850a81b72d4c2ec40d98822263a068c04f1095031e06c803306b60472048c559074502265ce8131032d0206013848e807f009c249403b8076013c0078097009e02243af803b00922d5c098800f007e0a743b0403f81121d7c01d8049007e30942c784bf0416165c0f78b27014608f201fc0890ebe00ec02481850ec612fc3a3804f141e003c39d803f0826031a01dc03b0e8e02041c48760810300ec08b87468077013c04087610b3e02243af83170eba0e9c3b180890ebe0c5c3ae847102de003c11289d7146e003438b8757007603543ac875b023e04ec1c0873b1466072c0aa408181220204098808902fe1d7a048c0890ebe0ff418b875c8103167c3b1846901121d7c027800f033a020439d4089811203ec066403f83360f6c55d81310b320f4c28a803f0121022604480cd88220122044c9dd009e003c38b87610b3e1d8c044874709861a8418e8756811310140428b390b1614942c4855d0afe2ae42dd85b7001a1d643ad822701120542065c1a7044d032629f8446817f043c57d40b988320742057ca4104bd029e05d8102812f057c047c04913ba1eac0478b57075e163c0988253001a0b0c44481bb1109023e07d806500522242045c02716710226104808a809302244668049022e250a024c089119a130c34281f30092021459c808f004a245c5c9844f012e15fc55c81f316462f141008195125d023e0f9868501122334024808516721604284802d105e023c4458afb07660aba04bc09712710226047888b03e608140538943011224e2053c08f11162e8425f81f3009e0744417843908260f6c09880a1859e05f2047ca0f011e250a04cc4d51575025e0f983850041023e047800d125d023e01381f3035611a42478339004102265a7802080cb130c271406180c2218c1c4801080c30184008401384360552008c01110be0c5c05489e700220ba442f40118022004c431806510ba0ffc036882c80cb004c07d8862802702141fe816f05922172008c3d5103a0044432806510c61ae42bf8ab90112203c55d84130052004c005885c81130f54032801110c61ae42bf8ab910ca02240548bc1001a144a044c0650022218c4328471103a02060d38b5c80cb004422f84bf093e074421c82ed05ce217420880a9007b0b3c11640118022061c032882d0692003c08f803c80cb004423e84bb109209ec42e80af146e00c201ec03101aa0cf451a401190c6188c00889dd10ba0204005401190c6188c044885d00ca188c43180a9007a00a41d5882d026e104c00888488113001c040c221082201dc054406593ba032a030c623020d01160d680968067291c5214017802e0d2401981330f1d00ce1a48017009e1ddc3c584110f2e098c2728033055a04943c0401780c20114013806501022f2c01284bb092a12442bf8ab901120ff400b87750f2a1d0c07f875081131dcc3a0874f01fe1e42040c061004e01140038741010a013c0078217053901860998081014a019403080810ee61d3c24985890aba0e745c78bef06fa05943c8408180c201941d980290926) (ReplayFast.packedGroup 6 0x311c3a74035838600a400481c3000e29bc3fe8ab50b02142401a804f10d500d65e48790805b0024460402181e600ac273401988be118c1a74005817a13ca001c057000600641ac80210032000c002804901721462010c59f0042006400180fb01721692010c0190006008407d80b90b45008600c800300420ba4024802d082202e449e402d8006012420884bf0172246c01680a906761684499402d805a131c3e7402d8326000a010c00308be0ba4024802106f22e6a010c003082202e402780a90f9e010c01d40198032223401088cf0b3e013c4188019128e000c0d48034804300644468021003224640168831000601443e680c5017e063449840518032246401688310336000c260845f182224c45e1803a804300b400184c1004200ec01280191062223407887cc8033006408b80028033015c02d8051000603ec0e8804908261044447801911a1016e2cf805100b6252a02bca0f0005014600184bf03be000c22f803d093d00d600181df01422e8200cc205141a2eda002c0fb0007000c02c80488007000c00281570b3e00fc2c4855d082224f44a58b8f0041000e001800500ea12d400c859f000a00d4002803f0b1606ac0b78678806b009c006815501be27a200cc59f000a00fc00c80710b1614942c4855d004e0084236868f1282089c1ce89f70746046c1c18181013a00d200cc3890009000e00283c1009e00640e1809700c2002441b860f007e162c29285890aba15fc55c8027014a003440b882b02a21384115839f0412000a00cc005009e0f040048057075e0f3c00c8131053a001453788368033001402783c100ae006403b881680330ebc2bb83ce800b00640d5800d126a24fc02887d100b2167c024894d070207d418b800508e201a2028c0190d1a01444a4805b80b2033200cc01900b622442cf894d08ea003449a819b00fe247418984c90a6e0c9c01d405b80b601241d483a712920c5c034407f8766224402d859f129a234c024800d126a24fc1c08b69082204c40bf894880ef0ebc2308b6f07d60b2c1e640758016012202fc3c50786276202ec1b10a89016e03282e901f60b2409e812d0225016613280fb06a50056006806b002a0ac41c84057811e2022017c0d1005e26244ee87e500ae254c02c86a1097e01a202cc02f09c6262202bc02f1312095c017813d131100be06c802f00b201a401f858b0a4a015c06588ea80b3283c017c0591326002c03484b908be015c475804f1096061c3f28585005d01664c188a500b6016406c405b80ae0404475405980ae23ac1028159188a25e202bc117071201a2017c953005e264c2088009131d00be0628683114a00bc28f82270402055406c404580b2236c02b8661008a2384005822100ee20f202cc27b00af00c4471805900b6238402b88e316520a6410084131896135a02dc05711ba238c238803100b6077c24181d080b7238c0188059870a235a02bc057062e237a02bc41109d90116036834c8083013c42240038006060a01ac00300fd007e23e8be7161611f425c8411030a013c054899f11f2256c020877e802f256435087ea8023013c42d8017116200444d98045126e0d244bf87830a82257a00bc0111366005c61288fc802f000c027885b002226cc0e18045126e1b5c1a4878312be268c060802b09ce147c2ac80ed0456089c08583a3073a04640c082db041d004600f80111352005c4af89dd0d421fba00bc0111352011449b89dd006a005a008c48b008a24dc008895f04c60c1c3c180e70069011602281e0806b1fbc05d81c71162009c24980350b1604c403a40458f0625fc022895f009e216c50785411161011625f897f0f06013c42d8a0f116203c401287ee80570304058401193660c8c245802b009e0042015c9a300f6002c013849304ea25fa00fc04f10b500464af87ef10b6031434f89b2800b2d540b782010cf20fd2001c003000a160401f8011000a16040018ab70c8500460028581156a000a002c04f000a04c40bf801e800b00ac0088509003e0014112800300ae02d400380ea8057004400f816f000a0894001848b00b2017403d819f142500460088509003e000c0ae808b0102062c31a401180561534278801f000a0894001804f0022036c0a5861b01c2187a015c58b0a4a142400f817f003e001409881b70332011200fc02b0822007a015c02b003f016c00f8711000a000c1128029011616042a6805f001a125c374402b80060214015856f0b06124a015c003000a0894014801f005617e402d805f014e10ec220844301021604284854d015a2a9c0988363036e0034027861e815b016c02f80ad0dfd029e0018005044a00a400f802b0bf2017c02e84070826029c37f80ef0b02022a077c05b00be1534056c00d0d962de437040a78006001411281a48057000c02f805d08d61b9c04086ff0b0213c44ee8b530c09007e0018005044a00a410e80ad0bf2007c2c0856d000600141128029090a021425d8a5f0826029c01586e8814f017c02e80a6815b000c00282250a2e00a2002c0ad000903ae32789ed0c4d02b61c48002814f0eac203401f80060214249400580b6003433380030cd62b6c332400381de007c25c831d009e03fc002805b00be0164001861f0bb2043c1898574800703bc00f84b908fa013c07f845f000a000c02d805f00b20174053811f01aa)) (q (ReplayFast.packedGroup 6 0x1ae02d812280bb30640004033800200cc027806107de00043c68987097e038c18480250ff100ce00080fb137200c4004804f00c2283c45d819b0f1a00c403080330b29010602e8041006201a65c7855715720f7c033c41300cb07440004041812a015c44f805d0eda03c4020406383ce000202ec05d012a255202ec00100ba283c449405d80b600040228bdb0a3a2ae404c405b822e000202bca0f0001010e0008c19021a2a92002c00500862052019c03300c1015603680008007000c048402181820082029c3c313b501263c38795070a00ba023c0150026281a01fc1df000100ee01d81fa8047006400fc4bf000300040318048803b1d04028874280070a840014015852a000a009c29f0005004613c8002800f0dd4003400d812a25b2000c049001a016c02b831d001604145d48013018612d4116801d00ce01e41638023000202ac0e7400d809e0124006801f00ae2ef4183855f00a610d401f84a8801b016c00682c900290036001800d000e016c100805708220044094806907fe0e9c023805502fe04c41e585650a7e2cca02ac057008a01ac113851f042e0232023c20104aa0f24018804500d6089c0d7851d03362ae402a8501043a011a02dc16f0091007e02b801f0242027c1168048803f015c091809f045a277400f40578766035a00fc01f002101260088059003f104400a4011812a007c006800700b601bc008805d00ae11cc18a804906bd00a61408006802300440328095003e0764006806e802b00a400a4069805201a2037c0290ce101ae014884280cb00a4487405d8052231a02dc0291381015e014899480ab00a444e4047805225d200fc02913a500460088029003e001c1d9897300aa013c05480bf008d0156014804f01520ecc07b40478052011a028c3ff0005012e18c8006807703e4003400186ee0b540004013839a0c5c0b780130076041409582b5083a0c0c17d403f82de004c2f9841d060100b61b48006802b00340278869002a241c04a89cb000e26dc01687fb076625ac06284fa805b00540088906802b00fc00a802d012a272c00a87fb131600340038055136e0e1c45f847301ba012607a8bf904022dc200ac095002a272a021c0bd14762f5a016c7fb01761e3a00ac043002a26dc02482270a3e14742a68ab9001a00b42538007055a0d72021c9b7117e01240ec4015809e081445f8043002a00b2024c3851315010e100820502aa22fa01fc04f10d100d601f88e9006a010c478818504ed010e01a8a0f10f2013c40c84bf007e23a420888ed0172074400c802f11ce083420987b7074e010c2838bc90e91010e23a8ab9151a128c1878b85064900fe07d803591de00a604d800b0491006600c8ac08037006424f400b869208a4006801b0726010c005804b0766067c08f8a888017010c005800d000e13941d982ad00522e0c01a88b3024a228a00dc04f003604e401f404380de0c1c131837705aa01f416882b500e6004a01fc06b09c900ee0e6815502de004c17080e4804f0dcc003401f80320e62008c0191725001e00c8011097e001a00bc31101922ffa003cac1000d004600c8007003e004400b809b06f2173a00fc007002e007c01389dd007623d453788ac8077009c0058016804f001c0138405005a013c00a402d80f607241bd81cd02e1009e003802d002e00fc2c085090ac2009c01d804f096a02a400a81c1011100ee00384b5134900b64ee8006803f00645c98006802f001c25a800713ba12b2004c2550005001e027800701f6005c016806110a6007c0088009101a0e1c423402d800e283c00b8007097e03ec016801f08fa1fac4cd877d115a13f45e4402d802e004401687e90f5e1c640cd820503461f82016c011005a22ac39e88a1017600ea016c011002e010c0c481d8802f005c3a58017001221ec3dc804f103603c44724009941e001e00b804911e623ec028800911ca001c00b802d02aa16c40084009802e013c40d87b90d42011400483af170600445c6800302622c3c14e85810afe21ec2848543036e23940578325088a2c6c47b4051802e23e4208805911e901260248051133e01642404051809e012403087e91342014428280570006266c0038403007e16042b0816f03560c5c0ff83d102fe26740598131074e02dc19440579706001c0b781ab03fe0f4413180b30651014635080308093016402489a7026a01244d3805100ae2c2c0084057809e21643f68057115e010c3c04057835604544be405192ba1fb40278859018a01444578a3d12f901460aa8201034101260288049000e00fc2c585250195012602883af05860144024800900222c3c2c4855d00ae1a844a7839c80af002400883af0caa000c58785890faa0a4c3f0405180b2005c0168011010a0144208897b029d014600b8029007e16242ae8b6c8093013c02480a9082201644294049809e0124406800914de0042024c02702ba00440d384e0800f005c01a80071159005e05280650092045c1d980170fda22bc4d3895d03360144261855f0005014612a82cc802f0ecc0328049000e005a024c04f022e2164003806510a500ee1c28473171e2dc42ac820109e2142408181b901ea06640fd402d805a08740698a5f084e00341c8402d894200d4003802d005100761de801d02e6017417780fc806b00d40e18007009e207c0cd87bd08de) (q (ReplayFast.packedGroup 5 0x10440034009862e00440028009001a104402f800b0fea1dac001871e801b104400580050ed6035451a4001800200340058045012a007c0078019002900360068055000200241d38479000a066c5e88313004d00360058001012a016402b8005002e006c2a0800c803726340078034802f1e44040805b00ce2f92006c045001e0032000c00b00ae0164000800511321d0400f802b0ab210e417e83a311650006005805700de007c2af8005001201441d380950002308c00b853d026204fa000c09500ae00043a2401780ae1044000802c801f019c5f44003865a020c29c8002800b002c02b800f012a0184002801700c2015c00d8143040a06fc01f401b80d2018200bc061002e0254032807d082606d401a401785fa00fa00ac00b00821f7a005c01f0639001e02087dc80030004031841100ca00fc20982fd000e22dc0da88a6800f00fc00f803d0035000602b80e900b2000402a834c8003013c003800f0002002c3b9874101021e141c2808e8017013c003800f00160004250805d002a0074028807b0092023a00aca8b0023008c0424007800e021400f8024800f002c02e8007010e00fc0518a87150a00545454007807e013c0058aad006e2a1402e824d008e2a2a000c0950002005c02e802f0062004401488c100a22a2c0038aa48063000400b801f069a26340288a8b004a0212017c7790002005c008879100a2007c02140298022038c5308a4d000f02341464001809e002c045800100c2003c002c84f108a001401187a88003002c027808b00021db43a28779147a008c11d4001800e002c027808b005222a44aa819b01822f0c0008b2b08aa0084100803b009a021417240298016022c01488c1113e00e40988411005b05fc46440298016022c00b819b01c603c42a087df006200341d38001149a031c22a806b0075005e02e804f002e002c017808b12e223143ca854110e1005e04a801700ba1e5200bc05d012a2314017804f10e2038c078834d149a20040368a63006600a2003c035000e025403f4007800e025403c400780ba025402780e300ea01cc03e8077033603c41d38089018e001c00b80450016012c008802d14c1023e0cd820516d20584067406b811e01aa016cac705ea00b2019c37f071a00ca048c0410fb5016e02d809280032c5c000408f80b62ff2046c05b17e9022e60280008113016c3e0403580b600d2022c05b0089021602d811e8103016c3a7407f80b61d5203ec05b104901ee02d875080f3016c441407780b6242203ac05b121901ce02d890480a70f140294027800212fc013801a80df00044eb806e80e301043ec406f80821eb2036c05b0281) (ReplayFast.packedGroup 2 0x2a804f00b2008c005800700021fc4008800500e2178c38d80d5004228d40098002800f015c005800100e200140628007017e009a003c005018a025445988c109f6009a000c007010a002c0008091000a08d406a80531469001e00583170012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18652 : (runProg 6 (evenMask 217) (s18652,get4 s18652 0) p18652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h86 h93 h102 h107 h108 h112 h116 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u86 Z1535 86) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18652 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5050,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1553,(R Z6790 u16 16),Z1553,Z1553⟩,Z2674,Z4115⟩,⟨⟨(R u71 Z318 71),Z5439,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1788,(R (R Z7421 u16 16) u116 116),Z1788,Z1788⟩,(R u121 Z3048 121),(R Z4486 u112 112)⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5634 u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,(R u102 Z2057 102),Z3545,Z4695⟩,⟨⟨(R u7 Z1137 7),(R (R Z5796 u107 107) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2404,Z3859,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5347,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1597,(R Z7068 u16 16),Z1597,Z1597⟩,(R u120 Z2856 120),(R Z4286 u112 112)⟩,⟨⟨(R u71 Z365 71),(R Z5473 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1837,(R Z7738 u28 28),Z1837,Z1837⟩,Z3211,Z4567⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R (R Z5673 u107 107) u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,(R u121 Z2128 121),Z3616,(R Z4750 u76 76)⟩,⟨⟨(R u57 Z1251 57),(R Z5821 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R (R Z2479 u16 16) u44 44) u64 64),Z3911,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5378,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z1689 65),(R Z7156 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2945 57),(R Z4334 u107 107)⟩,⟨⟨Z456,Z5498,Z456,Z456⟩,(R u102 Z1952 102),(R u126 Z3303 126),(R Z4618 u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z5692 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z2210 u44 44),Z3715,(R Z4807 u76 76)⟩,⟨⟨(R Z1340 u94 94),(R Z5848 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2560,(R (R Z4014 u76 76) u107 107),Z4990⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5399 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1746,(R Z7250 u28 28),Z1746,Z1746⟩,(R u126 (R u121 Z2996 121) 126),Z4432⟩,⟨⟨Z500,Z5615,Z500,Z500⟩,(R u7 Z1993 7),Z3385,(R Z4651 u112 112)⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5768 u112 112),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,(R (R Z2319 u46 46) u61 61),Z3776,(R Z4847 u76 76)⟩,⟨⟨Z1424,Z6731,Z1424,Z1424⟩,Z2629,Z4074,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5315,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1563,(R Z6845 u28 28),Z1563,Z1563⟩,(R (R Z2766 u118 118) u125 125),Z4255⟩,⟨⟨(R u71 Z325 71),Z5446,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1814,(R (R Z7450 u16 16) u28 28),Z1814,Z1814⟩,(R Z3069 u107 107),Z4498⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5642,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u102 Z2069 102),Z3564,Z4706⟩,⟨⟨(R u7 Z1149 7),(R Z5802 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2409,Z3863,(R (R Z4885 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5354 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z7072 u16 16) u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u120 Z2860 120),Z4294⟩,⟨⟨(R u65 Z415 65),(R Z5480 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u108 Z1859 108),(R Z7830 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3246,Z4583⟩,⟨⟨(R u1 Z827 1),(R Z5678 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z2160 u44 44) u58 58),Z3642,(R Z4789 u76 76)⟩,⟨⟨(R u121 Z1271 121),Z5827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z2512 57),(R Z3947 u112 112),Z4951⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5383 u107 107) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1698 65),(R Z7189 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2949 121),(R Z4342 u112 112)⟩,⟨⟨Z476,Z5505,Z476,Z476⟩,(R u102 Z1959 102),Z3319,Z4626⟩,⟨⟨Z932,Z5703,Z932,Z932⟩,(R u108 Z2282 108),Z3722,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1358,Z5856,Z1358,Z1358⟩,(R u54 Z2579 54),(R (R Z4022 u76 76) u112 112),(R Z4995 u112 112)⟩⟩,⟨⟨⟨Z247,Z5406,Z247,Z247⟩,⟨Z1752,Z7269,Z1752,Z1752⟩,(R u57 Z3019 57),(R Z4442 u112 112)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5619 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,(R u71 Z2010 71),Z3434,(R Z4659 u112 112)⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5773 u112 112),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,(R Z2342 u125 125),Z3787,(R Z4863 u76 76)⟩,⟨⟨(R u84 Z1431 84),Z6740,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2651,(R Z4087 u107 107),(R Z5029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5321,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1580 93),(R Z6917 u16 16),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u62 (R u54 Z2777 54) 62),Z4266⟩,⟨⟨(R u71 Z332 71),Z5452,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1818,(R Z7471 u16 16),Z1818,Z1818⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4510⟩,⟨⟨(R Z701 u94 94),Z5649,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u57 Z2086 57),Z3572,Z4719⟩,⟨⟨(R u71 Z1174 71),(R Z5809 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2449 u79 79) u107 107) u112 112),Z3875,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5358,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z7076 u16 16),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4307⟩,⟨⟨(R u65 Z430 65),Z5487,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u102 Z1898 102),(R Z3258 u125 125),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨Z864,Z5682,Z864,Z864⟩,(R u108 Z2175 108),Z3663,(R Z4793 u76 76)⟩,⟨⟨(R u121 (R u93 Z1279 93) 121),Z5834,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u121 Z2541 121),(R Z3990 u76 76),(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5390 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1706,(R Z7195 u16 16),Z1706,Z1706⟩,(R u121 Z2955 121),Z4349⟩,⟨⟨(R Z487 u76 76),Z5594,(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R u102 Z1971 102) u118 118),Z3339,Z4635⟩,⟨⟨(R Z941 u20 20),(R (R Z5754 u107 107) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u108 (R (R Z2292 u76 76) u107 107) 108),Z3738,(R Z4833 u76 76)⟩,⟨⟨(R Z1364 u28 28),Z5868,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2611 u118 118),(R Z4042 u76 76),Z5000⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5411,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u102 Z1756 102),(R Z7285 u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u57 Z3029 57),Z4451⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5624 u107 107),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,(R u71 Z2018 71),Z3452,(R Z4671 u112 112)⟩,⟨⟨(R u93 Z1064 93),Z5782,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u126 Z2380 126),Z3806,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R Z1443 u76 76),(R Z6746 u116 116),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2660 u116 116),(R Z4096 u112 112),(R Z5036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5343 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1588,Z7040,Z1588,Z1588⟩,(R u120 Z2852 120),(R Z4278 u107 107)⟩,⟨⟨(R u7 Z340 7),Z5467,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1824,(R Z7590 u28 28),Z1824,Z1824⟩,(R Z3119 u116 116),Z4559⟩,⟨⟨(R u7 Z722 7),Z5667,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2115 121),Z3610,(R Z4743 u76 76)⟩,⟨⟨Z1235,(R Z5816 u107 107),Z1235,Z1235⟩,(R (R Z2453 u79 79) u107 107),Z3883,Z4937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5374,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z1663 1),(R Z7105 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),Z4322⟩,⟨⟨Z446,(R Z5492 u112 112),Z446,Z446⟩,(R u102 Z1903 102),(R u126 Z3291 126),(R Z4603 u107 107)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),(R Z5687 u112 112),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,Z2204,Z3708,(R Z4798 u76 76)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5842 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),(R Z4002 u76 76),Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5395,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1740,(R Z7217 u28 28),Z1740,Z1740⟩,(R u121 Z2962 121),Z4362⟩,⟨⟨Z491,(R Z5610 u112 112),Z491,Z491⟩,(R u7 Z1984 7),Z3357,Z4646⟩,⟨⟨Z969,Z5762,Z969,Z969⟩,Z2310,Z3759,(R Z4841 u76 76)⟩,⟨⟨Z1391,Z6002,Z1391,Z1391⟩,Z2619,Z4059,Z5015⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5434 u107 107),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1773,(R (R Z7409 u16 16) u116 116),Z1773,Z1773⟩,(R u57 Z3033 57),Z4474⟩,⟨⟨(R u93 Z635 93),Z5628,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u71 Z2023 71),Z3498,Z4687⟩,⟨⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z5791 u107 107),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,(R u126 Z2393 126),Z3835,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z6783 u16 16) u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R Z2664 u116 116),Z4103,(R Z5041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1558,(R (R Z6791 u16 16) u116 116),Z1558,Z1558⟩,Z2680,Z4118⟩,⟨⟨(R u71 Z319 71),Z5442,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1791,(R (R Z7437 u16 16) u88 88),Z1791,Z1791⟩,(R u121 Z3055 121),Z4490⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5636 u112 112),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u120 (R u102 Z2059 102) 120),Z3550,Z4702⟩,⟨⟨(R u7 Z1139 7),(R (R Z5797 u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2406,Z3860,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5348,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1604 u79 79),(R Z7069 u16 16),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u120 Z2857 120),(R Z4288 u112 112)⟩,⟨⟨(R u71 Z367 71),(R Z5475 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u108 Z1849 108),(R Z7751 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z3232 u61 61) u64 64),Z4570⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z5674 u107 107),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,Z2136,Z3618,(R Z4784 u76 76)⟩,⟨⟨(R u121 Z1265 121),(R Z5822 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z3915,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5380,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1692 65),(R Z7161 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2946 57),(R Z4335 u107 107)⟩,⟨⟨Z457,Z5501,Z457,Z457⟩,(R u102 Z1954 102),(R u126 (R u120 Z3305 120) 126),(R Z4619 u107 107)⟩,⟨⟨(R u84 Z906 84),Z5696,(R u84 Z906 84),(R u84 Z906 84)⟩,(R Z2212 u44 44),Z3716,(R Z4808 u76 76)⟩,⟨⟨Z1341,(R Z5849 u112 112),Z1341,Z1341⟩,(R u54 Z2572 54),(R (R Z4015 u76 76) u107 107),Z4992⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5401 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u102 Z1749 102),(R Z7254 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4434 u107 107)⟩,⟨⟨Z503,Z5616,Z503,Z503⟩,(R u7 Z1995 7),Z3386,(R Z4654 u112 112)⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5769 u112 112),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,(R (R Z2320 u46 46) u61 61),Z3780,(R Z4848 u76 76)⟩,⟨⟨(R u84 Z1425 84),Z6732,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2632,Z4082,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5318 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1571,(R Z6867 u116 116),Z1571,Z1571⟩,(R (R Z2767 u118 118) u125 125),Z4262⟩,⟨⟨(R u71 Z326 71),Z5448,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1815 u107 107),(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3071,Z4506⟩,⟨⟨Z683,Z5645,Z683,Z683⟩,(R u120 (R u102 Z2072 102) 120),Z3566,Z4707⟩,⟨⟨(R u71 Z1167 71),(R Z5805 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2411,Z3864,(R (R Z4887 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5355,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7073 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2862,Z4298⟩,⟨⟨(R u65 Z418 65),(R Z5481 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1867 u116 116),Z7831,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3254,Z4586⟩,⟨⟨(R u65 Z840 65),(R Z5679 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2161 u46 46) u58 58),Z3644,(R (R Z4790 u76 76) u107 107)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),Z5830,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u57 Z2518 57),(R Z3974 u76 76),Z4954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5385 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1700 65),(R (R Z7191 u16 16) u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2951 121),(R Z4343 u112 112)⟩,⟨⟨Z484,(R Z5589 u107 107),Z484,Z484⟩,(R u102 Z1961 102),Z3326,Z4627⟩,⟨⟨Z935,Z5704,Z935,Z935⟩,(R (R u108 (R Z2289 u107 107) 108) u112 112),Z3733,(R Z4830 u76 76)⟩,⟨⟨Z1361,Z5862,Z1361,Z1361⟩,(R Z2584 u58 58),(R (R Z4023 u76 76) u112 112),Z4996⟩⟩,⟨⟨⟨Z258,Z5407,Z258,Z258⟩,⟨Z1753,Z7275,Z1753,Z1753⟩,(R u57 Z3020 57),(R Z4443 u112 112)⟩,⟨⟨Z548,(R Z5620 u107 107),Z548,Z548⟩,(R u71 Z2012 71),Z3437,(R Z4666 u112 112)⟩,⟨⟨(R u93 (R u86 Z1051 86) 93),Z5777,(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,(R Z2344 u125 125),Z3789,(R Z4864 u76 76)⟩,⟨⟨Z1433,Z6741,Z1433,Z1433⟩,Z2652,Z4091,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1581 93),(R Z6972 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2825,Z4267⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5464 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1819,(R (R Z7472 u16 16) u116 116),Z1819,Z1819⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4554 u107 107)⟩,⟨⟨(R Z702 u94 94),(R Z5663 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u57 Z2089 57),Z3574,Z4730⟩,⟨⟨(R u71 Z1175 71),(R Z5810 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2450 u79 79) u107 107) u112 112),Z3880,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5359,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1655 u94 94),(R Z7079 u16 16),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),Z4310⟩,⟨⟨(R u65 Z431 65),(R Z5488 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z1899 102),(R Z3259 u125 125),(R Z4597 u107 107)⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5683,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,(R u108 Z2177 108),Z3689,(R Z4794 u76 76)⟩,⟨⟨(R u121 (R u93 Z1280 93) 121),Z5837,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 Z2542 121),(R Z3998 u76 76),Z4960⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5391,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1712,(R Z7199 u16 16),Z1712,Z1712⟩,(R u121 Z2956 121),Z4350⟩,⟨⟨(R Z488 u76 76),Z5596,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R u102 Z1974 102) u118 118),Z3341,Z4642⟩,⟨⟨Z943,(R Z5756 u107 107),Z943,Z943⟩,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),Z3741,(R Z4834 u76 76)⟩,⟨⟨(R Z1365 u28 28),Z5871,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2612 u116 116) u118 118),(R Z4043 u76 76),Z5001⟩⟩,⟨⟨⟨(R u102 (R u86 Z289 86) 102),Z5413,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u102 Z1757 102),(R Z7290 u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z3030 57),Z4462⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5625 u112 112),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,(R u71 Z2019 71),Z3454,Z4675⟩,⟨⟨(R u93 Z1067 93),Z5784,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u126 (R u102 Z2382 102) 126),Z3823,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u93 Z1485 93),(R Z6749 u16 16),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2661 u116 116),Z4098,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5344,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1590 93),Z7046,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2853 120),(R Z4279 u107 107)⟩,⟨⟨(R u7 Z341 7),Z5469,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1825,(R Z7594 u28 28),Z1825,Z1825⟩,(R u126 Z3200 126),(R Z4562 u112 112)⟩,⟨⟨(R u7 Z725 7),Z5668,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2117 121),Z3613,(R Z4745 u76 76)⟩,⟨⟨(R u57 Z1239 57),(R Z5817 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3885,Z4940⟩⟩,⟨⟨⟨Z88,(R Z5375 u112 112),Z88,Z88⟩,⟨(R u1 Z1672 1),Z7145,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2939 57),Z4323⟩,⟨⟨Z452,(R Z5493 u112 112),Z452,Z452⟩,(R u102 Z1905 102),(R u126 (R u120 Z3292 120) 126),(R Z4606 u107 107)⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z5688 u112 112),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,Z2206,Z3710,(R Z4801 u76 76)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5843 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2550 121),(R Z4003 u76 76),(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5396,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1741,Z7220,Z1741,Z1741⟩,(R u121 Z2963 121),Z4363⟩,⟨⟨(R Z492 u76 76),Z5611,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1986 7),Z3372,Z4647⟩,⟨⟨(R u84 Z998 84),Z5764,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2313,Z3760,(R (R Z4842 u76 76) u112 112)⟩,⟨⟨Z1392,Z6202,Z1392,Z1392⟩,Z2620,Z4062,Z5016⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),Z5435,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1779,(R (R Z7413 u16 16) u28 28),Z1779,Z1779⟩,(R u57 Z3034 57),(R Z4478 u107 107)⟩,⟨⟨(R u93 Z644 93),Z5630,(R u93 Z644 93),(R u93 Z644 93)⟩,Z2024,Z3500,Z4689⟩,⟨⟨(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R Z5792 u107 107),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1126 86) u88 88) u94 94) u118 118)⟩,(R u126 (R u102 Z2394 102) 126),Z3840,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6784 u16 16),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2665,Z4106,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5053,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1560,Z6815,Z1560,Z1560⟩,Z2719,Z4119⟩,⟨⟨(R u71 Z321 71),Z5444,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1794,(R (R Z7445 u16 16) u28 28),Z1794,Z1794⟩,(R u121 Z3057 121),Z4492⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5637 u112 112),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R u120 Z2062 120),Z3551,Z4703⟩,⟨⟨(R u7 Z1146 7),(R (R Z5800 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2407,Z3861,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1606,(R Z7070 u16 16),Z1606,Z1606⟩,(R u120 Z2858 120),Z4290⟩,⟨⟨(R u71 Z369 71),(R Z5476 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u108 Z1855 108),(R (R Z7752 u28 28) u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z3233 u61 61) u64 64),Z4574⟩,⟨⟨(R u1 Z814 1),(R Z5675 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3619,(R Z4786 u76 76)⟩,⟨⟨(R u121 (R u93 Z1268 93) 121),Z5824,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2507,Z3935,Z4948⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5381,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1694 65),(R Z7165 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2947 57),Z4338⟩,⟨⟨Z459,Z5502,Z459,Z459⟩,(R u102 Z1955 102),Z3317,(R Z4622 u112 112)⟩,⟨⟨(R u86 Z909 86),Z5697,(R u86 Z909 86),(R u86 Z909 86)⟩,(R Z2213 u44 44),Z3718,(R Z4812 u76 76)⟩,⟨⟨Z1352,(R Z5852 u112 112),Z1352,Z1352⟩,(R u54 Z2573 54),(R Z4018 u76 76),(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5402 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u102 Z1750 102),(R (R Z7255 u28 28) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4435 u107 107)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5617 u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,(R u7 Z1996 7),Z3388,(R Z4655 u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5770 u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2321 u61 61),Z3782,(R (R Z4861 u76 76) u112 112)⟩,⟨⟨Z1427,(R Z6733 u16 16),Z1427,Z1427⟩,Z2634,Z4083,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1577 u29 29),(R Z6881 u116 116),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R (R Z2769 u118 118) u125 125),Z4263⟩,⟨⟨(R u71 Z328 71),Z5449,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1816 u107 107),(R Z7461 u16 16),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4508⟩,⟨⟨Z691,Z5646,Z691,Z691⟩,(R u120 Z2075 120),Z3569,Z4715⟩,⟨⟨(R u71 Z1169 71),(R Z5806 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2413,Z3866,(R (R Z4888 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5356 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1638,(R Z7074 u16 16),Z1638,Z1638⟩,Z2877,Z4300⟩,⟨⟨(R u65 Z422 65),Z5482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1871,(R Z7852 u116 116),Z1871,Z1871⟩,Z3255,(R Z4590 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5680 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3647,(R Z4791 u76 76)⟩,⟨⟨(R u121 Z1276 121),Z5831,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2535 121),(R Z3975 u76 76),Z4956⟩⟩,⟨⟨⟨Z141,(R Z5386 u107 107),Z141,Z141⟩,⟨(R u65 Z1703 65),(R (R Z7192 u16 16) u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2952 121),Z4345⟩,⟨⟨Z485,Z5592,Z485,Z485⟩,(R u102 Z1963 102),Z3333,Z4630⟩,⟨⟨(R Z938 u20 20),Z5707,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),Z3735,(R (R Z4831 u76 76) u112 112)⟩,⟨⟨(R Z1362 u28 28),Z5864,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2607 u116 116) u118 118),(R Z4026 u76 76),Z4997⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5408,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1754,(R Z7276 u116 116),Z1754,Z1754⟩,(R u57 Z3021 57),Z4446⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5621 u107 107),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,(R u71 Z2013 71),Z3439,(R Z4667 u112 112)⟩,⟨⟨(R u93 (R u86 Z1054 86) 93),Z5778,(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,(R Z2345 u125 125),Z3803,(R Z4867 u76 76)⟩,⟨⟨(R u84 Z1435 84),Z6742,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2656,(R Z4094 u112 112),Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5326,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1583 93),Z6979,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2836,Z4274⟩,⟨⟨(R u7 Z335 7),Z5465,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1821,(R (R Z7486 u16 16) u116 116),Z1821,Z1821⟩,(R u108 Z3107 108),(R Z4555 u107 107)⟩,⟨⟨(R Z703 u94 94),(R Z5665 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u57 Z2095 57),Z3575,Z4731⟩,⟨⟨(R (R Z1203 u20 20) u22 22),(R Z5812 u107 107),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R (R Z2451 u79 79) u112 112),Z3881,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5361,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7080 u16 16) u116 116),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),Z4311⟩,⟨⟨Z440,(R Z5489 u112 112),Z440,Z440⟩,(R u102 Z1900 102),(R Z3260 u125 125),(R Z4598 u107 107)⟩,⟨⟨(R u84 Z892 84),Z5685,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2187,Z3696,(R Z4795 u76 76)⟩,⟨⟨Z1288,(R Z5838 u112 112),Z1288,Z1288⟩,(R u121 Z2544 121),(R Z3999 u76 76),Z4962⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5392,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1726,(R (R Z7200 u16 16) u116 116),Z1726,Z1726⟩,(R u121 Z2957 121),Z4351⟩,⟨⟨(R Z489 u76 76),Z5597,(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R u102 Z1975 102) u118 118),Z3351,Z4643⟩,⟨⟨(R u84 Z947 84),(R Z5760 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R u108 (R Z2294 u76 76) 108) u112 112),Z3756,(R Z4837 u76 76)⟩,⟨⟨(R Z1366 u28 28),Z5958,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2613,(R Z4046 u76 76),Z5013⟩⟩,⟨⟨⟨(R u86 Z290 86),Z5414,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1762,(R Z7292 u116 116),Z1762,Z1762⟩,(R u57 Z3031 57),Z4463⟩,⟨⟨Z599,Z5626,Z599,Z599⟩,(R u71 Z2021 71),Z3456,Z4678⟩,⟨⟨(R u86 Z1108 86),Z5788,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u126 Z2384 126),Z3830,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u93 Z1487 93),(R Z6762 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2662 u116 116),Z4099,(R Z5038 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5345 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1592 93),(R Z7051 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2854 120),Z4282⟩,⟨⟨(R u7 Z344 7),Z5471,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1828,Z7615,Z1828,Z1828⟩,(R u126 Z3202 126),(R Z4564 u112 112)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5670,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,(R u121 Z2119 121),Z3614,(R Z4746 u76 76)⟩,⟨⟨(R u57 Z1244 57),(R Z5818 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z3886,Z4944⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1674 1),(R Z7150 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2940 57),Z4330⟩,⟨⟨Z453,Z5494,Z453,Z453⟩,Z1923,(R u126 Z3294 126),(R Z4614 u107 107)⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R Z5689 u112 112),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,Z2207,Z3712,(R Z4805 u76 76)⟩,⟨⟨(R Z1336 u94 94),(R Z5845 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 Z2551 121),(R Z4010 u76 76),Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5397 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u102 Z1743 102),Z7224,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R (R u121 Z2964 121) u125 125),Z4366⟩,⟨⟨Z493,Z5612,Z493,Z493⟩,(R u7 Z1987 7),Z3373,(R Z4649 u112 112)⟩,⟨⟨(R u84 Z1010 84),Z5766,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2316 u46 46) u61 61),Z3762,(R Z4844 u76 76)⟩,⟨⟨Z1393,Z6602,Z1393,Z1393⟩,Z2623,Z4063,Z5017⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5436 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1782,(R Z7416 u16 16),Z1782,Z1782⟩,(R u121 Z3045 121),(R Z4480 u107 107)⟩,⟨⟨(R Z647 u79 79),Z5631,(R Z647 u79 79),(R Z647 u79 79)⟩,Z2030,Z3501,Z4690⟩,⟨⟨(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R Z5794 u107 107),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1128 86) u88 88) u94 94) u118 118)⟩,Z2401,Z3854,(R Z4877 u76 76)⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z6785 u16 16),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2668,Z4107,Z5046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1562,(R Z6841 u28 28),Z1562,Z1562⟩,(R Z2745 u61 61),Z4254⟩,⟨⟨(R u71 Z322 71),(R Z5445 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1813 u107 107),(R (R Z7446 u16 16) u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3059 121),Z4494⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5641,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u120 (R u102 Z2068 102) 120),Z3563,Z4704⟩,⟨⟨(R u7 Z1148 7),(R (R Z5801 u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2408,Z3862,(R (R Z4884 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5353,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7071 u16 16) u88 88),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 Z2859 120),Z4291⟩,⟨⟨(R Z386 u88 88),(R Z5477 u107 107),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1857,(R (R Z7766 u28 28) u116 116),Z1857,Z1857⟩,(R (R Z3234 u61 61) u64 64),Z4575⟩,⟨⟨(R u1 Z825 1),(R Z5676 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3620,(R Z4787 u76 76)⟩,⟨⟨(R u121 Z1270 121),Z5826,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2509 57),(R Z3939 u107 107),Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5382 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1695 65),(R Z7172 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4339⟩,⟨⟨Z473,Z5504,Z473,Z473⟩,(R u102 Z1957 102),Z3318,(R Z4623 u112 112)⟩,⟨⟨Z917,Z5701,Z917,Z917⟩,(R Z2214 u44 44),Z3719,(R Z4826 u76 76)⟩,⟨⟨Z1355,Z5855,Z1355,Z1355⟩,Z2576,(R Z4019 u76 76),Z4994⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5404,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u102 Z1751 102),(R Z7263 u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z3018,Z4439⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5618 u107 107) u112 112),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,(R u71 Z2007 71),Z3433,(R Z4658 u112 112)⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5772 u112 112),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,Z2336,Z3784,(R Z4862 u76 76)⟩,⟨⟨(R u84 Z1429 84),Z6735,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2635,(R Z4086 u107 107),(R Z5025 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5320 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1579 u29 29),(R Z6899 u116 116),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R (R Z2770 u118 118) u125 125),Z4265⟩,⟨⟨(R u71 Z329 71),Z5450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1817 u107 107),(R (R Z7466 u16 16) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4509⟩,⟨⟨(R Z699 u94 94),Z5648,(R Z699 u94 94),(R Z699 u94 94)⟩,Z2083,Z3570,Z4718⟩,⟨⟨(R u71 Z1171 71),(R Z5807 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2418,Z3868,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1651,(R Z7075 u16 16),Z1651,Z1651⟩,(R u120 Z2912 120),Z4306⟩,⟨⟨(R u65 Z424 65),Z5486,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1893 u38 38),Z3257,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z859,Z5681,Z859,Z859⟩,(R u108 Z2173 108),Z3649,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R u121 Z1277 121),Z5833,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2538 121),(R Z3986 u76 76),Z4958⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5389 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z1704 65),(R Z7193 u16 16),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2953 121),Z4347⟩,⟨⟨Z486,Z5593,Z486,Z486⟩,(R u102 Z1965 102),Z3337,Z4631⟩,⟨⟨(R Z940 u20 20),(R Z5753 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),Z3737,(R Z4832 u76 76)⟩,⟨⟨(R Z1363 u28 28),Z5865,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2608 u116 116) u118 118),(R Z4030 u76 76),Z4998⟩⟩,⟨⟨⟨(R u102 Z286 102),Z5410,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u102 Z1755 102),Z7277,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z3022 57),Z4450⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5623 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u71 Z2016 71),Z3451,(R Z4670 u112 112)⟩,⟨⟨(R u93 (R u86 Z1058 86) 93),Z5781,(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,(R Z2346 u125 125),Z3805,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u84 Z1438 84),Z6743,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2657,(R Z4095 u112 112),Z5035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5340,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1586,(R Z7038 u16 16),Z1586,Z1586⟩,Z2837,Z4275⟩,⟨⟨(R u7 Z338 7),(R Z5466 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1822,(R (R Z7488 u16 16) u116 116),Z1822,Z1822⟩,(R u108 Z3116 108),Z4558⟩,⟨⟨(R Z704 u94 94),Z5666,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u57 Z2099 57),Z3579,(R Z4739 u76 76)⟩,⟨⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z5813 u107 107),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,(R (R (R Z2452 u79 79) u107 107) u112 112),Z3882,(R Z4899 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1658 u88 88) u94 94),Z7104,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,(R u120 (R (R Z2928 u88 88) u118 118) 120),Z4318⟩,⟨⟨Z443,(R Z5490 u112 112),Z443,Z443⟩,(R u102 Z1902 102),(R Z3261 u125 125),(R Z4602 u107 107)⟩,⟨⟨(R u86 Z897 86),Z5686,(R u86 Z897 86),(R u86 Z897 86)⟩,Z2200,Z3707,(R Z4797 u76 76)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5841 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2547 121),(R Z4001 u76 76),(R Z4982 u107 107)⟩⟩,⟨⟨⟨Z194,Z5393,Z194,Z194⟩,⟨(R u102 Z1739 102),(R Z7201 u16 16),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u121 Z2961 121),Z4353⟩,⟨⟨(R Z490 u76 76),(R Z5608 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R u102 Z1976 102) u118 118),Z3352,Z4645⟩,⟨⟨(R u84 Z952 84),(R Z5761 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2295,Z3758,(R Z4839 u76 76)⟩,⟨⟨Z1388,Z5962,Z1388,Z1388⟩,Z2617,Z4058,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5417,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1765,(R (R Z7401 u16 16) u28 28),Z1765,Z1765⟩,(R u57 Z3032 57),Z4466⟩,⟨⟨(R u93 Z631 93),Z5627,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u71 Z2022 71),Z3458,Z4686⟩,⟨⟨(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R Z5790 u107 107),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1124 86) u88 88) u94 94) u118 118)⟩,(R u126 (R u102 Z2391 102) 126),Z3833,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u93 Z1490 93),(R Z6780 u16 16),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2663 u116 116),Z4102,(R Z5040 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5346,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1594 93),(R Z7053 u16 16),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 Z2855 120),Z4283⟩,⟨⟨(R u71 Z362 71),Z5472,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1834,(R (R Z7716 u88 88) u116 116),Z1834,Z1834⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z4566⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z5672 u107 107),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,(R u121 Z2126 121),Z3615,(R Z4747 u76 76)⟩,⟨⟨(R u57 Z1245 57),(R Z5819 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3899,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5377,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1675 1),Z7153,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2941 57),Z4331⟩,⟨⟨Z454,Z5497,Z454,Z454⟩,(R u102 Z1951 102),(R u126 (R u120 Z3301 120) 126),(R Z4615 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5691 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2209,Z3713,(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R Z1339 u94 94),(R Z5846 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2556,(R Z4011 u76 76),Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5398 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u102 Z1744 102),(R (R Z7246 u88 88) u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 (R u121 Z2992 121) 126),Z4422⟩,⟨⟨Z497,Z5613,Z497,Z497⟩,(R u7 Z1992 7),Z3382,(R Z4650 u112 112)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5767,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,(R (R Z2318 u46 46) u61 61),Z3763,(R Z4845 u76 76)⟩,⟨⟨(R u84 Z1422 84),(R Z6646 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2625,Z4071,Z5020⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5437,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1787,(R Z7420 u16 16),Z1787,Z1787⟩,(R u121 Z3046 121),Z4482⟩,⟨⟨Z652,(R Z5632 u112 112),Z652,Z652⟩,(R (R Z2053 u38 38) u56 56),Z3505,Z4691⟩,⟨⟨(R u7 Z1135 7),(R Z5795 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2402,Z3858,(R Z4879 u76 76)⟩,⟨⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6786 u16 16),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2669,Z4114,Z5049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18652 ok18652)
