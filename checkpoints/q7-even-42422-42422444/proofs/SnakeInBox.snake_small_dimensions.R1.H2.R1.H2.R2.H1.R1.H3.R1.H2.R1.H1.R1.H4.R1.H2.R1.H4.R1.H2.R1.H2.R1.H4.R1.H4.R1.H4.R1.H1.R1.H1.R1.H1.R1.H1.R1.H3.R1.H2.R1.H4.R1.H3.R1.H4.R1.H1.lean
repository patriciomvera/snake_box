import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s34730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 1144019866924613684) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 1103500669115629636) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2089199) (lf 7010501423015074758682) (lf 2089199) (lf 2089199))) (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 7046832137) (lf 9150566947541339553850) (lf 7046832137) (lf 7046832137)) (node (lf 5436465227) (lf 8560027915313891016712) (lf 5436465227) (lf 5436465227)) (node (lf 13872496543863466164312) (lf 8560036937906308562980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 909801899774525448) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350219) (lf 6051225687487578062860) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 8781559997477323096102) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 9150611967044938924060) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 1103500666699710496) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 6272613642368306118676) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 8781695118660283990078) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597573) (lf 85770966892555) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 1035953265466703924) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 1103509466014089296) (lf 15503843527) (lf 15503843527)) (node (lf 15638077617) (lf 999900282681540634) (lf 15638077617) (lf 15638077617))) (node (node (lf 774704907479523466) (lf 116557561364534) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816082649251) (lf 8486529200181396406336) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 7010555456314998652936) (lf 16040714443) (lf 16040714443)) (node (lf 958573) (lf 999900283352629284) (lf 958573) (lf 958573))) (node (node (lf 29139004465171) (lf 1144034160575987723) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1103490769752735756) (lf 12953460909) (lf 12953460909)) (node (lf 121510666338460) (lf 7305631306099873546252) (lf 121510666338460) (lf 121510666338460)) (node (lf 3391773) (lf 909828291610361904) (lf 3391773) (lf 3391773))) (node (node (lf 8043492070650799079562) (lf 981879282806997036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117039) (lf 1103512761596231716) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805324288167) (lf 8560081965106489327636) (lf 135805324288167) (lf 135805324288167)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 981870486713761803) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1116998268757737526) (lf 1351717) (lf 1351717)) (node (lf 14564237449) (lf 5903624711100845686792) (lf 14564237449) (lf 14564237449)) (node (lf 111830139851395718072385586) (lf 828753601639006240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302667) (lf 954865384644313146) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292772) (lf 126458467762266) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 7674755336560062316552) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 7453250308979743342630) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1252030385236402182) (lf 1026906483658752028) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 34638307680279) (lf 1103500665894404116) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376071249) (lf 7453250294686092181516) (lf 6376071249) (lf 6376071249)) (node (lf 3260715) (lf 8560289146082511536176) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 126455380754476) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 1103492970789290026) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032807) (lf 7453178242589612261398) (lf 8121032807) (lf 8121032807)) (lf 3318163))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 6912663591) (lf 1144050653250650166) (lf 6912663591) (lf 6912663591)) (node (lf 13893198019) (lf 7453178234893030866952) (lf 13893198019) (lf 13893198019)) (node (lf 958517) (lf 7453376406470775062560) (lf 958517) (lf 958517))) (node (node (lf 3288473609) (lf 1026926274868150283) (lf 3288473609) (lf 3288473609)) (node (lf 846771849111306380) (lf 134700912828448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 105563585773596) (lf 12416360585) (lf 12416360585)) (node (lf 105016045559979) (lf 765696607303057434) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 8560181039900245147660) (lf 1859779) (lf 1859779)) (node (lf 3359031) (lf 1044953873154637912) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 126450682740788) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 134703731900490) (lf 5033730115) (lf 5033730115)) (node (lf 15973761194) (lf 7969903249436533407766) (lf 15973761194) (lf 15973761194)) (lf 3162479)))) (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1035944469373550644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369674949) (lf 1103492972668338246) (lf 15369674949) (lf 15369674949)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 119852807651339) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 9372062984415078187066) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 7010510420318724866056) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 7453250307880231714852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570256915) (lf 15435874315) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 1103509461182251016) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 828747003226963980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 8560262118987189125158) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 94561624293420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 1103475378200330276) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457347) (lf 8191291228506517274698) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 1144050653250650164) (lf 2886000675) (lf 2886000675)) (node (lf 15637995717) (lf 1103512765085892696) (lf 15637995717) (lf 15637995717)) (node (lf 130857454665904) (lf 7453376403172240179226) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 385041) (lf 119855827861558) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 8191147077034557440008) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 8560181053094384680996) (lf 1810621) (lf 1810621))) (node (node (lf 10182836931262867980292) (lf 1117018061242564708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466419) (lf 1103509461450686476) (lf 1466419) (lf 1466419)) (node (lf 8523604047) (lf 6272631652368769122316) (lf 8523604047) (lf 8523604047)) (node (lf 3178785) (lf 7453340386469849055280) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 8412553061706957799468) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 101166210834470) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941351) (lf 999900282278887444) (lf 135805726941351) (lf 135805726941351)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 1116978478823964700) (lf 4630683653) (lf 4630683653)) (node (lf 6778429477) (lf 1035944469373550646) (lf 6778429477) (lf 6778429477)) (node (lf 15638077577) (lf 7453151213295266594824) (lf 15638077577) (lf 15638077577)) (node (lf 2007219) (lf 8560036935707285307424) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 12483387450) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 8781559980984648679432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 7010555472807673069606) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 837755296490635292) (lf 10134659209) (lf 10134659209)) (node (lf 11437512784544503578646) (lf 1103469879702585366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520355442768) (lf 8560081960708442816524) (lf 193520355442768) (lf 193520355442768)) (node (lf 3440941) (lf 972881985465417790) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682645) (lf 9150566939844758159404) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 1103490772168654896) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257893) (lf 7453223278585886048278) (lf 15638257893) (lf 15638257893)) (lf 3490145))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 126455045701766) (lf 9150449853951027707962) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436432453) (lf 6493974564656153624584) (lf 5436432453) (lf 5436432453)) (node (lf 2023543) (lf 8781559994178788212768) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1144019866924613643) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 1103466580228128776) (lf 3288719399) (lf 3288719399)) (node (lf 1777877) (lf 7231790286609372577804) (lf 1777877) (lf 1777877)) (node (lf 3178765) (lf 7453340380972290916390) (lf 3178765) (lf 3178765))) (node (node (lf 14563942537) (lf 9371810766343270563868) (lf 14563942537) (lf 14563942537)) (node (lf 105015911211163) (lf 1103489671180615706) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 8781559983183671934988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 7969885257028256448574) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 954865381221548084) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 134705745166440) (lf 13356277955) (lf 13356277955)) (node (lf 893029) (lf 6125039693076896153626) (lf 893029) (lf 893029)) (lf 3342703)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 4362346513) (lf 15301640244) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 1103509465343000646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114718439) (lf 7453250302382673575962) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020136461) (lf 136348502523956) (lf 3020136461) (lf 3020136461)) (node (lf 10994520702001000833034) (lf 119859653066816) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731143) (lf 7969741112153366380552) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933528) (lf 7453277329477995986980) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 720652914447876108) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253867210) (lf 7674539165976971395084) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 909828291207708714) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 11543150636) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216672799) (lf 1103486373316771876) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563847118569510) (lf 6493992585651732906004) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3211591) (lf 8560289160376162697290) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 85765531074571) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 981886979388424246) (lf 12013838499) (lf 12013838499)) (node (lf 14027382921) (lf 5682227753418909384712) (lf 14027382921) (lf 14027382921)) (node (lf 974931) (lf 8781559990880253329434) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 125351036895243) (lf 647199) (lf 647199)) (node (lf 59926672416811) (lf 8412697198885266473044) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712273) (lf 972878683709308936) (lf 1712273) (lf 1712273)) (node (lf 14093884496544902529118) (lf 8781559996377811468324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14295408787) (lf 1144050653250650123) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 1103473178103300116) (lf 3959873587) (lf 3959873587)) (node (lf 140202699612367) (lf 6272640659568023879692) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 7453376415266868084784) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 9150449846254446313516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287591070) (lf 909818392046288934) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 9076870068535266394278) (lf 7674755343157132083220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145))) (node (node (node (lf 13221568645) (lf 94561624227851) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 16643981366) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476048404616) (lf 6272568599774962565128) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1859795) (lf 8560081971703559094304) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 1144016568994218042) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8560262102494514708488) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 8191147093527231856678) (lf 3260675) (lf 3260675))) (node (node (lf 12416458903) (lf 1026906483658768412) (lf 12416458903) (lf 12416458903)) (node (lf 1531963) (lf 134702523662358) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 936849886958714892) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 936856486981271620) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 9371981911925203976236) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557105825) (lf 1103496269726875696) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712016101) (lf 7453232285785140805654) (lf 16712016101) (lf 16712016101)) (lf 3391845))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 2617548809) (lf 9150539925943575281722) (lf 2617548809) (lf 2617548809)) (node (lf 7315529797) (lf 6272631650169745866760) (lf 7315529797) (lf 7315529797)) (node (lf 8523800679) (lf 6272640672762163413028) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 981901273039798283) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905995) (lf 7969660049559096819724) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 8781505954281794551846) (lf 3293453) (lf 3293453))) (node (node (lf 972865490509791368) (lf 9150539909450900865052) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 855787295844155546) (lf 1103509462390210586) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678058756990325784612) (lf 6272586620770541846548) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 7969903271426765963326) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1035930175722176564) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1103490773108179006) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291535) (lf 7305631313796454940698) (lf 69826438291535) (lf 69826438291535)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 1026940568519524404) (lf 12953329823) (lf 12953329823)) (node (lf 12027736546106338197510) (lf 1103509465611436106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452463) (lf 8781415875692177211418) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 139647305891892) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 6494019600652427411464) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 882806693040783396) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 101164466003980) (lf 106114751783085) (lf 106114751783085)) (node (lf 999919527894007962) (lf 6125039685380314759180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 7674755355251759988778) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 1116987273641361452) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1103496268921569316) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726957799) (lf 7453232284685629177876) (lf 135805726957799) (lf 135805726957799)) (lf 3342663))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 12885426230) (lf 15235080355) (lf 15235080355)) (node (lf 14564335813) (lf 6493884492663606050824) (lf 14564335813) (lf 14564335813)) (node (lf 1007667) (lf 7453223284083444187168) (lf 1007667) (lf 1007667))) (node (node (lf 1187975) (lf 136347495350283) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 9371972926716181774420) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8560145008904202862600) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388959) (lf 8560289139485441769508) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 102266595197074) (lf 1103489670777962516) (lf 102266595197074) (lf 102266595197074)) (node (lf 139652943790238) (lf 8560036924712169029644) (lf 139652943790238) (lf 139652943790238)) (node (lf 3522857) (lf 8560199074089963962416) (lf 3522857) (lf 3522857))) (node (node (lf 88521223397517) (lf 8486457131592242069548) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 1103500667102363686) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 8191327227616722354196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 954857684640038923) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1117012562409111606) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 6051225685288554807304) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 7969849211738563002400) (lf 2007157) (lf 2007157))) (node (node (lf 2214731789) (lf 12885426187) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 9372063002007264231514) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 5682263784414951669772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 14564139159) (lf 102265050841116) (lf 14564139159) (lf 14564139159)) (node (lf 11585104751532957909034) (lf 1103500666028621846) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876195) (lf 8191210129628363997196) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 972888582535184458) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939724) (lf 116553870131252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305052832) (lf 1103512762401538096) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040878251) (lf 909828289865531414) (lf 16040878251) (lf 16040878251)) (lf 3539301))) (node (node (node (lf 1138699) (lf 9328574516) (lf 1138699) (lf 1138699)) (node (lf 7046750217) (lf 136351925076026) (lf 7046750217) (lf 7046750217)) (node (lf 1495254455284219916) (lf 7453223270889304653832) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16712130791) (lf 7453232293481722200100) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1144030862041055243) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 1103489669972656136) (lf 7449600047) (lf 7449600047)) (node (lf 12765696389844703002650) (lf 5682272791614206427148) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 7674755353052736733222) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320413320) (lf 139648446742556) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107373) (lf 1103486373048336416) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 7453178241490100633620) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 8191291221909447508030) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 981890277923356724) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1103503967247908926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1648386740299874350) (lf 6125057707475405668378) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 14227767348) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 1103503967650562116) (lf 14295802051) (lf 14295802051)) (node (lf 1958095) (lf 7453223280784909303834) (lf 1958095) (lf 1958095))) (node (node (lf 1155211) (lf 116557561364532) (lf 1155211) (lf 1155211)) (node (lf 1333122667527847972) (lf 8486529196882861523002) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5436465223) (lf 6272640657369000624136) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583272) (lf 6494019616045590200356) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1103496267042521096) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350171) (lf 6125012663782550487052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 8191291208715307974694) (lf 3227925) (lf 3227925))) (node (node (lf 85231410240267290920763402) (lf 9371972895929856196636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1103503965234642976) (lf 1564735) (lf 1564735)) (node (lf 1099005867796758692) (lf 828750302298767380) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506497) (lf 8560199085085080240196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138823) (lf 102263641554955) (lf 1138823) (lf 1138823)) (node (lf 864779649745649808) (lf 1117018059967332404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035941177349128326) (lf 1103512764549021776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973810384) (lf 7453340374375221149722) (lf 15973810384) (lf 15973810384))) (node (node (lf 774704907278172292) (lf 1105974) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745452195) (lf 9371972915721065496640) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (node (lf 208915397509228) (lf 1044936279626416164) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 46732801122323) (lf 1144034161448697946) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 1103492968776024076) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 7453205258689818394636) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 972878686393663536) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539877081226) (lf 1026915279751790636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 1103478676869480486) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108608413863) (lf 855785094202769428) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 1026906483658555403) (lf 2483134469) (lf 2483134469)) (node (lf 3557072931) (lf 14227767350) (lf 3557072931) (lf 3557072931)) (node (lf 15637979273) (lf 6051198663690790535176) (lf 15637979273) (lf 15637979273)) (node (lf 2023669) (lf 7010510433512864399392) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 954865381221548043) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292748) (lf 136354072559706) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 981901281160872082) (lf 7969903241739952013320) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204243271870) (lf 7674611237864660615206) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671546515) (lf 1035913683047710748) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 1103503964429336596) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376071201) (lf 8191120057635816423436) (lf 6376071201) (lf 6376071201)) (node (lf 3309867) (lf 891817192172601406) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230797) (lf 136350985551916) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 134702523875376) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032805) (lf 8191048005539336503318) (lf 8121032805) (lf 8121032805)) (lf 3342687))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 6051252706886319079432) (lf 14698537163) (lf 14698537163)) (node (lf 2040053) (lf 7674755349754201849888) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 1026926277485690944) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580074636) (lf 1103458883646619656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120901717) (lf 6493920523659648335884) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 1044936279760633894) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 8043645193033766928412) (lf 14563844233) (lf 14563844233)) (node (lf 103916399583387) (lf 1103478676064174106) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859747) (lf 7674755338759085572108) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 7453367415764194721854) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 136347495350324) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 134704134553680) (lf 5033746499) (lf 5033746499)) (node (lf 15973564586) (lf 8560199059796312801302) (lf 15973564586) (lf 15973564586)) (lf 3244399)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 1117009263874179124) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 1103496271203270726) (lf 14295801989) (lf 14295801989)) (node (lf 16040911023) (lf 7453232287984164061210) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 119856096297012) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 116561118134336) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 8560054952304818077732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 15436177510) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1103463281961631756) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 7010456379322219577356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 8560289140584953397286) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 837764092583641132) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 1103478676735262756) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 8191327257303536304202) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1204363) (lf 1204363)) (node (lf 6644129827) (lf 864793387331960886) (lf 6644129827) (lf 6644129827)) (node (lf 13356277897) (lf 1103509466953613406) (lf 13356277897) (lf 13356277897)) (node (lf 15570960560) (lf 7674755346455666966554) (lf 15570960560) (lf 15570960560))) (node (node (lf 647185) (lf 119852807667723) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 663631) (lf 8560081958509419560968) (lf 663631) (lf 663631)) (node (lf 16376365244) (lf 7674755351953225105444) (lf 16376365244) (lf 16376365244))) (node (node (lf 10182981046450943836164) (lf 1144039658134208523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 1103466581033435156) (lf 3691421747) (lf 3691421747)) (node (lf 8523603999) (lf 828752500785184780) (lf 8523603999) (lf 8523603999)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 9371783753541599313964) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287689390) (lf 1103486373450989606) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407143297191) (lf 7453340371076686266388) (lf 131407143297191) (lf 131407143297191)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 1144000075715018763) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 1117009263874179126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143113) (lf 8191020976244990836744) (lf 15638143113) (lf 15638143113)) (node (lf 2023651) (lf 7453250305681208459296) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 981886979388424203) (lf 1695879) (lf 1695879)) (node (lf 103915728511147) (lf 139653278580836) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308436063486623764) (lf 8191291192222633558024) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 7305703377987562766374) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 864776894657511452) (lf 12416376981) (lf 12416376981)) (node (lf 11437512780695877238806) (lf 1103472078725873686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520355442720) (lf 855785093665898508) (lf 193520355442720) (lf 193520355442720)) (node (lf 3457325) (lf 999903583229689918) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 8486529189186280128556) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 909823889604427824) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016103) (lf 8560027923010472411158) (lf 16712016103) (lf 16712016103)) (lf 3514795))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 1237127) (lf 1237127)) (node (lf 126455515504774) (lf 116560715481146) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315529803) (lf 7453205256490795139080) (lf 7315529803) (lf 7315529803)) (node (lf 8523817079) (lf 8560226086891635212320) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 14228185172) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 1103469878763061256) (lf 4228259887) (lf 4228259887)) (node (lf 16711885013) (lf 7305577262904345001996) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 7969849215037097885734) (lf 3195149) (lf 3195149))) (node (node (lf 14564139169) (lf 116558702215196) (lf 14564139169) (lf 14564139169)) (node (lf 102816351084699) (lf 909811794976522266) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162274341) (lf 8781695091172493295628) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 8560181067388035842110) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 12482723892) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 127555697860712) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 6272613645666841002010) (lf 7315693613) (lf 7315693613)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 15435874356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 1103512763877933126) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 7969759136447480545306) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 136347495333899) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 125357211287616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449862223) (lf 8191102041038283653128) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 7969786163542802956324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 1103472078054785036) (lf 35737416605713) (lf 35737416605713)) (node (lf 999920078253867162) (lf 7969687071156861091852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 999900283755282474) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 981879282806980652) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1103489671851704356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777123) (lf 7453223277486374420500) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227975) (lf 8560262142076933308496) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 85771235541020) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1026922976333217846) (lf 15235063971) (lf 15235063971)) (node (lf 15638143175) (lf 5903588682303826657288) (lf 15638143175) (lf 15638143175)) (node (lf 974899) (lf 6125057710773940551712) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 125353654517814) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 9371927890719907987540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1044936277747367944) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 8191291207615796346916) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670547) (lf 774704901304713244) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 1103478675661520916) (lf 3959840787) (lf 3959840787)) (node (lf 140202699612319) (lf 6494001588452941152268) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 8560181059691454447664) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 116559775957036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196232862) (lf 1103492970520854566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8781695141208057757862) (lf 8191264177221939052564) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 94567328563244) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642914) (lf 17046683702) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874094915720) (lf 7305586267904576503816) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1859763) (lf 909828290536620064) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 1144016568389681163) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511141) (lf 8486529214475047567450) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307415701) (lf 8560289124092278980616) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 8560081975002093977638) (lf 3285391) (lf 3285391))) (node (node (lf 14563942551) (lf 1116978477548355612) (lf 14563942551) (lf 14563942551)) (node (lf 34638576115739) (lf 1103489670912180246) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 999900281742016524) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 909835988728627270) (lf 3309873) (lf 3309873))) (node (node (lf 6936696433977169445004) (lf 9372062976718496792620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 1103500667773452336) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908965) (lf 7453250300183650320406) (lf 1908965) (lf 1908965)) (lf 3424613))) (node (node (node (lf 1188959098322862084) (lf 1144008872412823596) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7046750245) (lf 9371900854828492554298) (lf 7046750245) (lf 7046750245)) (node (lf 5436383245) (lf 6493992579054663139336) (lf 5436383245) (lf 5436383245)) (node (lf 8523800631) (lf 6494001601647080685604) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 1026937269984591883) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1103478674856214536) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905947) (lf 8191020978444014092300) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 7453367402570055188518) (lf 3162383) (lf 3162383))) (node (node (lf 972878685320429716) (lf 125354795368476) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 846779546229620890) (lf 1103472079396962336) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 828747003763834900) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162431) (lf 8560199081786545356862) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1116994970222805044) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1103492972131467326) (lf 15235342531) (lf 15235342531)) (node (lf 69826438291503) (lf 7453205266386399789082) (lf 69826438291503) (lf 69826438291503)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 1035947767908483124) (lf 10805813393) (lf 10805813393)) (node (lf 1468229558381068294) (lf 1103512764146368586) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040927441) (lf 7453277323980437848090) (lf 16040927441) (lf 16040927441))) (node (node (lf 6346382602072256233604) (lf 102258474139659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 8412697187890150195264) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 7010528434717234380808) (lf 16040730831) (lf 16040730831)) (node (lf 1007707) (lf 909828290805055524) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 1103486371706159116) (lf 11879702701) (lf 11879702701)) (node (lf 14832853205) (lf 6272613637970259607564) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7969903260431649685546) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 1144008871808237612) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 1103500666968145956) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777095) (lf 8560036929110215540756) (lf 131407277777095) (lf 131407277777095)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 981890277923356726) (lf 12013887651) (lf 12013887651)) (node (lf 15638077637) (lf 7453115184498247565320) (lf 15638077637) (lf 15638077637)) (node (lf 811091) (lf 8191093047033168429088) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 136348770959414) (lf 1302673) (lf 1302673)) (node (lf 59926672416805) (lf 9371981933915436531796) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 7453376393276635529224) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388927) (lf 6494019617145101828134) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954848892909928580) (lf 9371720694350722990108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703204) (lf 1103490770289606676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1144036915530023070) (lf 828755799320117260) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162411) (lf 8781560002974881234992) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 9150539918246993887276) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 1103503965637296166) (lf 175926223028256) (lf 175926223028256)) (node (lf 1908841) (lf 6051225692985136201750) (lf 1908841) (lf 1908841)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 954857688331354156) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 1035953265466703926) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107553867) (lf 6125012661583527231496) (lf 6107553867) (lf 6107553867)) (node (lf 991349) (lf 8191210140623480274976) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 12886040640) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123812) (lf 9150621013826612281444) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9002984002601856041108) (lf 5903624713299868942348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567))) (node (node (lf 10805747849) (lf 8043618171436002656284) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957909018) (lf 1103503964563554326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 8560145011103226118156) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 999910180299456586) (lf 3473717) (lf 3473717))) (node (node (lf 8117414155484147122316) (lf 442420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869298094524989600) (lf 134702926594110) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040681643) (lf 7453340372176197894166) (lf 16040681643) (lf 16040681643)) (lf 3359079))) (node (node (node (lf 106507) (lf 102258474123275) (lf 106507) (lf 106507)) (node (lf 3288637449) (lf 139650460008506) (lf 3288637449) (lf 3288637449)) (node (lf 1495254454881517580) (lf 7674584199774221926408) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17114783975) (lf 7674593222366639472676) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 14630838362) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 1103490769484300296) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844702937114) (lf 6272568601973985820684) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293455) (lf 7969903258232626429990) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1103489671583268896) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004484) (lf 7674539170375017906196) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3350935) (lf 8191327250706466537534) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 1026926274868150324) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1103509464806129726) (lf 1613893) (lf 1613893)) (node (lf 13503584176538181550126) (lf 6272631660065350516762) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 981901273039798324) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 1103509465208782916) (lf 15369543875) (lf 15369543875)) (node (lf 1958063) (lf 8560027925209495666714) (lf 1958063) (lf 1958063))) (node (node (lf 1269899) (lf 1105972) (lf 1269899) (lf 1269899)) (node (lf 1333122667527831560) (lf 9371972912422530613306) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6376005711) (lf 6494001586253917896712) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264583256) (lf 828755800930730020) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1103500665089097736) (lf 12819226795) (lf 12819226795)) (node (lf 121510733439179) (lf 6272586616372495335436) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077))) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1103509462792863776) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 7010483405318030360596) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8560199086184591867974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 1105931) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1144039658134208564) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 1103503968992739416) (lf 14027382981) (lf 14027382981)) (node (lf 15973810352) (lf 8191210137324945391642) (lf 15973810352) (lf 15973810352))) (node (node (lf 139275) (lf 442379) (lf 139275) (lf 139275)) (node (lf 12550791339) (lf 9371981922920320254016) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 7453277314084833198088) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 7453340379872779288612) (lf 2007261) (lf 2007261))) (node (node (lf 46732801187861) (lf 1035953267949748324) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 1103496267310956556) (lf 12953460881) (lf 12953460881)) (node (lf 6376087631) (lf 7674566187574735667212) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 999900284157935664) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1116987273641377836) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 101166210785318) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143526567) (lf 909828289731313684) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 4630618117) (lf 4630618117)) (node (lf 3557138469) (lf 981901273039798326) (lf 3557138469) (lf 3557138469)) (node (lf 15638143185) (lf 6124985639985762959368) (lf 15638143185) (lf 15638143185)) (node (lf 2007267) (lf 7453232291282698944544) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 11068532857727317475340) (lf 139652607492186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 8191264170624869285896) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 8560054953404329705510) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86871553228934) (lf 1116978477548339228) (lf 86871553228934) (lf 86871553228934)) (node (lf 65425170161687) (lf 1103509461987557396) (lf 65425170161687) (lf 65425170161687)) (node (lf 6376005665) (lf 7010555458514021908492) (lf 6376005665) (lf 6376005665)) (node (lf 3326251) (lf 909831590682116158) (lf 3326251) (lf 3326251))) (node (node (lf 88521223348365) (lf 139649520484396) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421857) (lf 1103486374122078256) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257893) (lf 7453205264187376533526) (lf 15638257893) (lf 15638257893)) (lf 3408225))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 319495) (lf 319495)) (node (lf 95668720124038) (lf 8412580091001303466042) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698504387) (lf 6125039683181291503624) (lf 14698504387) (lf 14698504387)) (node (lf 2007269) (lf 8191264183819008819232) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 1116998268757737483) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1103463281693196296) (lf 1433647) (lf 1433647)) (node (lf 189124053770324) (lf 828743704692031500) (lf 189124053770324) (lf 189124053770324)) (node (lf 3260681) (lf 1071957877524906022) (lf 3260681) (lf 3260681))) (node (node (lf 14564139157) (lf 8412580074508629049372) (lf 14564139157) (lf 14564139157)) (node (lf 105015911276715) (lf 134702523695130) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 8191264172823892541452) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 8191237178713918963774) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 139646432886836) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 134704671424600) (lf 6644359235) (lf 6644359235)) (node (lf 15168258218) (lf 8191327228716233981974) (lf 15168258218) (lf 15168258218)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 2214830097) (lf 1144030862041055284) (lf 2214830097) (lf 2214830097)) (node (lf 15369543813) (lf 1103500669249847366) (lf 15369543813) (lf 15369543813)) (node (lf 17114718415) (lf 6494019610548032061466) (lf 17114718415) (lf 17114718415))) (node (node (lf 3020038157) (lf 125351036878859) (lf 3020038157) (lf 3020038157)) (node (lf 90067113590792198824411146) (lf 8412670166292385923136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 828759099465662500) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1103466580496564236) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7453277332776530870314) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 864785690750517292) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 134702523777060) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 7969714097152671875092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 8560262138778398425162) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 85765396856843) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 954865381221548086) (lf 11208532131) (lf 11208532131)) (node (lf 14564335815) (lf 1103512766159634536) (lf 14564335815) (lf 14564335815)) (node (lf 1007735) (lf 8191264180520473935898) (lf 1007735) (lf 1007735))) (node (node (lf 385035) (lf 119856096297014) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 136353669906516) (lf 26941055131685) (lf 26941055131685)) (node (lf 663569) (lf 855785093397463048) (lf 663569) (lf 663569)) (node (lf 2089087) (lf 8191264186018032074788) (lf 2089087) (lf 2089087))) (node (node (lf 10182981059645553156100) (lf 1144039659006836836) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959857203) (lf 1103469879568367636) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451407) (lf 7010501415318493364236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 8560145030894435418160) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 105564659515436) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287689374) (lf 1103489671985922086) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805189808295) (lf 7453367392674450538516) (lf 135805189808295) (lf 135805189808295)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 94561490010123) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 15301640246) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874766020804) (lf 8559955857719852957704) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2023635) (lf 7010555469509138186272) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1026922976333217803) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 136354877866086) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308434414017740820) (lf 8560226073697495678984) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 7453277330577507614758) (lf 3227907) (lf 3227907))) (node (node (lf 14563860629) (lf 10469425180) (lf 14563860629) (lf 14563860629)) (node (lf 16711688377) (lf 1103473178237517846) (lf 16711688377) (lf 16711688377)) (node (lf 193520355377184) (lf 882806691430170636) (lf 193520355377184) (lf 193520355377184)) (node (lf 3522861) (lf 1044939579503476798) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682637) (lf 9150611975841031946284) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171377) (lf 1103492971191943216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908967) (lf 828753600967917590) (lf 1908967) (lf 1908967)) (lf 3539297))) (node (node (node (lf 1368199) (lf 1035922481624170540) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 8043735281518988918842) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432397) (lf 8560009900915381501960) (lf 5436432397) (lf 5436432397)) (node (lf 8121147495) (lf 8560262115688654241824) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 14227767307) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 720650715424620552) (lf 7449485359) (lf 7449485359)) (node (lf 2040025) (lf 7453151215494289850380) (lf 2040025) (lf 2040025)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301))) (node (node (lf 14564139145) (lf 8043735265026314502172) (lf 14564139145) (lf 14564139145)) (node (lf 855787295844221098) (lf 909811795379175450) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280644) (lf 7453160227091591118868) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 8781541996272953114686) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 981886979388424244) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 134706147819630) (lf 14161584323) (lf 14161584323)) (node (lf 892973) (lf 828750302701420570) (lf 892973) (lf 892973)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 16643981364) (lf 10805829789) (lf 10805829789)) (node (lf 56630151012419) (lf 936859781019861066) (lf 56630151012419) (lf 56630151012419)) (node (lf 17114718415) (lf 8191120065332397817882) (lf 17114718415) (lf 17114718415))) (node (node (lf 95117487743109) (lf 136348770959412) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218878664867) (lf 126456722931776) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 8560036922513145774088) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 8560081973902582349860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 17046683659) (lf 12013723795) (lf 12013723795)) (node (lf 4362477585) (lf 738667312957390860) (lf 4362477585) (lf 4362477585)) (node (lf 999920078253801626) (lf 8191048000041778364428) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 7453340383171314171946) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 1026915279751774252) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 1103490771363348516) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 128108608643271) (lf 6494001592850987663380) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 8560289163674697580624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 837755296490422283) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1035930175722176566) (lf 11476983971) (lf 11476983971)) (node (lf 14564253833) (lf 6124949611188743929864) (lf 14564253833) (lf 14564253833)) (node (lf 1007715) (lf 6272631663363885400096) (lf 1007715) (lf 1007715))) (node (node (lf 81605370723245044590002182) (lf 126452897726518) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 8486529211176512684116) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 8560226089090658467876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295474325) (lf 8412490002516081475612) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 134702523645972) (lf 12550824099) (lf 12550824099)) (node (lf 139652943790286) (lf 828753600296828940) (lf 139652943790286) (lf 139652943790286)) (node (lf 3309863) (lf 7674755358550294872112) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 8043735273822407524396) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 909818392448942118) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 8560199058696801173524) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 837764092583575563) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 1026940568519524406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766020744) (lf 7453160220494521352200) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1728691) (lf 7453340377673756033056) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 954868679756480523) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 9150612001129799385178) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 8781695088973470040072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 12416376969) (lf 1144000075715231772) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 1103490770423824406) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024067) (lf 1044936278015803404) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 1071965575314260038) (lf 3375413) (lf 3375413))) (node (node (lf 8117288054694580748428) (lf 102258474139700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118384) (lf 1103503966308384816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2040041) (lf 7453277321781414592534) (lf 2040041) (lf 2040041)) (lf 3457381))) (node (node (node (lf 1122437) (lf 1144008871808172043) (lf 1122437) (lf 1122437)) (node (lf 3288653833) (lf 125356808634426) (lf 3288653833) (lf 3288653833)) (node (lf 7315529741) (lf 828752500516749320) (lf 7315529741) (lf 7315529741)) (node (lf 7986798647) (lf 828753601907441700) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 134702523547656) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 8559955859918876213260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535))) (node (node (lf 972878684649324680) (lf 126454307012636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855786745484361882) (lf 1103478676466827296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304034852) (lf 7010456383720266088468) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211583) (lf 8781560010671462629438) (lf 3211583) (lf 3211583))) (node (node (lf 10805829787) (lf 1144016568389681204) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 1103496270666399806) (lf 14161633475) (lf 14161633475)) (node (lf 1648386740300070990) (lf 7674566195271317061658) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 1117012562409111604) (lf 12953329821) (lf 12953329821)) (node (lf 1468229558850871302) (lf 1103500669920936016) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040927409) (lf 855785094605422618) (lf 16040927409) (lf 16040927409))) (node (node (lf 702640716170477700) (lf 105557411676171) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11611234467) (lf 8486484164185122619456) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 7453250292487068925960) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 936849888569327652) (lf 1007675) (lf 1007675))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 855760903269236748) (lf 12953460911) (lf 12953460911)) (node (lf 14832853149) (lf 828750301761896460) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 8560199070791429079082) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 864785690750533676) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 1103503965503078436) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777063) (lf 7453250299084138692628) (lf 131407277777063) (lf 131407277777063)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 10469212171) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1026926274868150326) (lf 15235113123) (lf 15235113123)) (node (lf 14027366537) (lf 8559919828922833928200) (lf 14027366537) (lf 14027366537)) (node (lf 811059) (lf 8560027928508030550048) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 139646432886795) (lf 1433745) (lf 1433745)) (node (lf 59926672416781) (lf 9372062998708729348180) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (node (lf 140204310257855) (lf 828755801064947750) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 85765531271196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461703188) (lf 1103492969312894996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 139652943691934) (lf 7010528436916257636364) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195179) (lf 8191291214212866113584) (lf 3195179) (lf 3195179))) (node (node (lf 103914386186389) (lf 9371900847131911159852) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441187619047604256) (lf 1103509463195516966) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66527500755045) (lf 828747003898052630) (lf 66527500755045) (lf 66527500755045)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 11543830572) (lf 13221798021) (lf 13221798021)) (node (lf 3691307043) (lf 1144039658134208566) (lf 3691307043) (lf 3691307043)) (node (lf 6107521091) (lf 6272586614173472079880) (lf 6107521091) (lf 6107521091)) (node (lf 958565) (lf 8560145022098342395936) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 9371981942711529554020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 6051198665889813790732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707))) (node (node (lf 12416458901) (lf 8412553052910864777244) (lf 12416458901) (lf 12416458901)) (node (lf 11585104751532957843482) (lf 1103509462121775126) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 7453367388276404027404) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 1044946176573243466) (lf 3506485) (lf 3506485))) (node (node (lf 8117414157133615890572) (lf 119852807667764) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 134703329247300) (lf 1597507) (lf 1597507)) (node (lf 15235375275) (lf 8191210135125922136086) (lf 15235375275) (lf 15235375275)) (lf 3408231))) (node (node (node (lf 221195) (lf 105557411659787) (lf 221195) (lf 221195)) (node (lf 7046832165) (lf 8412697184591615311930) (lf 7046832165) (lf 7046832165)) (node (lf 1495254455284170764) (lf 7969732104954111623176) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 139654621749478) (lf 7969741127546529169444) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 909801899371872264) (lf 11879702695) (lf 11879702695)) (node (lf 12765696388194831515674) (lf 7453160222693544607756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 8191264187117543702566) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 1103490771094913056) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867797004452) (lf 7969687075554907602964) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 8560262132181328658494) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 1035933474257109044) (lf 10671579287) (lf 10671579287)) (node (lf 5704818755) (lf 1103492972534120516) (lf 5704818755) (lf 5704818755)) (node (lf 13503584176538181550126) (lf 6493992588950267789338) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1026937269984591924) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1103512763743715396) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114718439) (lf 6272640667264605274138) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400971) (lf 425995) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 9371981919621785370682) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 828753600028393480) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988130267224) (lf 7010528450110397169700) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1103503963624030216) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 6493947545257412608012) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162391) (lf 8191327237512327004198) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 9372062967922403770396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 1103473179177041956) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 7305631310497920057364) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 8191327255104513048646) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 136348770959367) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 1144040757645852724) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 1103509466550960216) (lf 14564253893) (lf 14564253893)) (node (lf 15973613744) (lf 8560145018799807512602) (lf 15973613744) (lf 15973613744))) (node (node (lf 253969) (lf 1138742) (lf 253969) (lf 253969)) (node (lf 12550758563) (lf 9372062987713613070400) (lf 12550758563) (lf 12550758563)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 8560145024297365651492) (lf 2007229) (lf 2007229))) (node (node (lf 46732801122309) (lf 1117018059967332363) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 1103503963892465676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8523604059) (lf 7969714092754625363980) (lf 8523604059) (lf 8523604059)) (node (lf 3522845) (lf 1044936280431722544) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 102266124582956) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 134702523793446) (lf 140200551866527) (lf 140200551866527)) (node (lf 127008828350631) (lf 936849887495585812) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 2483200005) (lf 2483200005)) (node (lf 6778363941) (lf 1026937269984591926) (lf 6778363941) (lf 6778363941)) (node (lf 14564335753) (lf 6493920521460625080328) (lf 14564335753) (lf 14564335753)) (node (lf 2007251) (lf 7674593220167616217120) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 12482723851) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786243596) (lf 126459138850916) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 8560199052099731406856) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203706269886) (lf 828759099599880230) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805764245) (lf 1144000075715215388) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 1103512760522489876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973352481) (lf 7453277316283856453644) (lf 5973352481) (lf 5973352481)) (node (lf 3391789) (lf 936853188446388286) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638229) (lf 8412697176895033917484) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389105) (lf 1103489672657010736) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835916005) (lf 6272631657866327261206) (lf 136904835916005) (lf 136904835916005)) (lf 3440993))) (node (node (node (lf 581639) (lf 1026915282100977708) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 8486367067296275890234) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 6272613635771236352008) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 8560199065293870940192) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 1116998270033264704) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1103464381204840456) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 7010429357724455305228) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 7305766428382346068006) (lf 3326217) (lf 3326217))) (node (node (lf 12416458889) (lf 9150449837458353291292) (lf 12416458889) (lf 12416458889)) (node (lf 105015911276699) (lf 1103486372645683226) (lf 105015911276699) (lf 105015911276699)) (node (lf 55531981545509) (lf 8560199054298754662412) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 7453376422963449479230) (lf 3522871) (lf 3522871))) (node (node (lf 6375612447) (lf 864793387331960884) (lf 6375612447) (lf 6375612447)) (node (lf 97322144410151951708749891) (lf 134705074077790) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130857051963562) (lf 6051252716781923729434) (lf 130857051963562) (lf 130857051963562)) (lf 3309935)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 4362346525) (lf 14630469684) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 1103503967784779846) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 7305676349792728727578) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020005381) (lf 125353654517812) (lf 3020005381) (lf 3020005381)) (node (lf 10994466657705893576714) (lf 9150539929242110165056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 136904835801273) (lf 7010555471708161441828) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 16643981323) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1103469879031496716) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 855785095679164458) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 954857684640104492) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 101166076616740) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 6125057704176870785044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 8781623067663315697738) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 85771235524636) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 12482723894) (lf 11476967587) (lf 11476967587)) (node (lf 15638077639) (lf 5460866824533992112136) (lf 15638077639) (lf 15638077639)) (node (lf 974947) (lf 8560199061995336056858) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 125353386082358) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 139652204838996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712335) (lf 909828288926007304) (lf 1712335) (lf 1712335)) (node (lf 69826438225983) (lf 8560199067492894195748) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537312403) (lf 1117019160754192486) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 1103472078591655956) (lf 3557187603) (lf 3557187603)) (node (lf 12913288357382577569822) (lf 8560027917512914272268) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277089) (lf 7453367408067613327408) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 8412580083304722071596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588751483038) (lf 1103490771497566246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394310) (lf 8191237155624174780436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 94567060127788) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 15435874358) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882010476680) (lf 6124994647185017716744) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023603) (lf 7453277327278972731424) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 1695903) (lf 1695903)) (node (lf 103915460059301) (lf 139653412798566) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486509076) (lf 8191327221019652587528) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 7969786164642314584102) (lf 3252619) (lf 3252619))) (node (node (lf 10805764233) (lf 981870486713974812) (lf 10805764233) (lf 10805764233)) (node (lf 16644571321) (lf 1103478675795738646) (lf 16644571321) (lf 16644571321)) (node (lf 193519952724000) (lf 909828289194442764) (lf 193519952724000) (lf 193519952724000)) (node (lf 3178801) (lf 909834889216999492) (lf 3178801) (lf 3178801))) (node (node (lf 103914386137229) (lf 9371972904725949218860) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 909823890007081008) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016103) (lf 7010510428015306260502) (lf 16712016103) (lf 16712016103)) (lf 3375461))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 1630343) (lf 1630343)) (node (lf 3288653861) (lf 8412670162993851039802) (lf 3288653861) (lf 3288653861)) (node (lf 5033730061) (lf 6125057697579801018376) (lf 5033730061) (lf 5033730061)) (node (lf 8121147447) (lf 8560289137286418513952) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 14228217940) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1103472077786349576) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8560145025396877279270) (lf 3260685) (lf 3260685))) (node (node (lf 828750302433935496) (lf 8412670146501176623132) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 855787295844221082) (lf 1103496268250480666) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280612) (lf 6125012668180596998164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 7674755366246876266558) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 1026922976333217844) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1103489673596534846) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 17046683700) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468216364241534982) (lf 1103496271471706186) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 17114718383) (lf 8560054946807259938842) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293082253) (lf 139646432870411) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 8781397851398063046664) (lf 14027448519) (lf 14027448519)) (node (lf 1121530463204868280) (lf 855785095276511268) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14161207443) (lf 17046790270) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 134702523580428) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990912328639266970) (lf 8559982881516640485388) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 7453367404769078444074) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 1035922479140732972) (lf 102815008776339) (lf 102815008776339)) (node (lf 96114251527134608588390430) (lf 1103492970386636836) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 128108608643239) (lf 828753600833699860) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 8560289168072744091736) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 1116994970222805046) (lf 12013854883) (lf 12013854883)) (node (lf 15637995657) (lf 6272523563778688778248) (lf 15637995657) (lf 15637995657)) (node (lf 1007699) (lf 828752502127362080) (lf 1007699) (lf 1007699))) (node (node (lf 1187979) (lf 136348502523958) (lf 1187979) (lf 1187979)) (node (lf 59926403964941) (lf 9150611997831264501844) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933443) (lf 7969849198544423469064) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544365527102) (lf 8560262117887677497380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408773) (lf 8486276978811053899804) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 1103486372243030036) (lf 12550824083) (lf 12550824083)) (node (lf 122610177917086) (lf 7453232280287582666764) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457321) (lf 7969903263730184568880) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 1103496269055787046) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 8781559987581718446100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 1035947767908483126) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874766004360) (lf 5903651732698609958920) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1108019663920054450) (lf 7674701306558673305632) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511117) (lf 9371972930014716657754) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406084) (lf 5534689831825006821388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 14563860617) (lf 7084387479601361141788) (lf 14563860617) (lf 14563860617)) (node (lf 32439015923739) (lf 1103496267982045206) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 7453340366678639755276) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 936859785516154954) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939732) (lf 105557411676212) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305118368) (lf 1103509463866605616) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040878283) (lf 855785094336987158) (lf 16040878283) (lf 16040878283)) (lf 3506533))) (node (node (node (lf 1187977) (lf 3624304651) (lf 1187977) (lf 1187977)) (node (lf 7046832167) (lf 126456320278586) (lf 7046832167) (lf 7046832167)) (node (lf 7315431437) (lf 7010501413119470108680) (lf 7315431437) (lf 7315431437)) (node (lf 17114800375) (lf 7010510435711887654948) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 1103486371437723656) (lf 7449468967) (lf 7449468967)) (node (lf 12765696389844703002698) (lf 8781316788803793485836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 8560181054193896308774) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320429704) (lf 136349911810076) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953559227) (lf 134702523744288) (lf 12953559227) (lf 12953559227)) (node (lf 125909316706469) (lf 7305604288900155785236) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 7969930293024530235454) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 12885426228) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1103500668712976446) (lf 15235375299) (lf 15235375299)) (node (lf 1648378493358686254) (lf 7969714100451206758426) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 1144034160575987764) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 1103503968455868496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040730801) (lf 909828290133966874) (lf 16040730801) (lf 16040730801))) (node (node (lf 774698310208405636) (lf 116553870131211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550774955) (lf 9150566950839874437184) (lf 12550774955) (lf 12550774955)) (node (lf 14966972619) (lf 828759097586614280) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 972878685588357156) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1103489670241091596) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832803997) (lf 7010483400919983849484) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 855785096081817648) (lf 3375389) (lf 3375389))) (node (node (lf 6862900449933387776138) (lf 11543167020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117051) (lf 1103509463061299236) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288199) (lf 7453277320681902964756) (lf 135805324288199) (lf 135805324288199)) (lf 3440973))) (node (node (node (lf 4630585349) (lf 10470121500) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1035933474257109046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143173) (lf 5682263782215928414216) (lf 15638143173) (lf 15638143173)) (node (lf 679987) (lf 6494001599448057430048) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 864793387331960843) (lf 1695889) (lf 1695889)) (node (lf 59926403915789) (lf 125358956118106) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 8781541966586139164680) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 7010528451209908797478) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1252017190627065862) (lf 981870486713958428) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1387172460461588500) (lf 1103496267847827476) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1144036915530023070) (lf 7305676342096147333132) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 125355869110316) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 134702523826218) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274597) (lf 7010456384819777716246) (lf 7047274597) (lf 7047274597)) (lf 3277151))) (node (node (node (lf 1105927) (lf 11543863340) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 1144040757645852726) (lf 6912598055) (lf 6912598055)) (node (lf 12175256455500754599946) (lf 6493947543058389352456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 958549) (lf 7453367399271520305184) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 1026926274868150279) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123788) (lf 134700510175258) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834291348) (lf 6124985642184786214924) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 972878685722574886) (lf 3178761) (lf 3178761))) (node (node (lf 14563942549) (lf 9371783744745506291740) (lf 14563942549) (lf 14563942549)) (node (lf 11585104749883086422042) (lf 1103472078994309146) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892579) (lf 7453376395475658784780) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 1071967774337515594) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 125351036895284) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 134703463465030) (lf 4765294659) (lf 4765294659)) (node (lf 15973761226) (lf 7674755344256643710998) (lf 15973761226) (lf 15973761226)) (lf 3457383))) (node (node (node (lf 352267) (lf 116557292929076) (lf 352267) (lf 352267)) (node (lf 7046733833) (lf 8486484160886587736122) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 8191093033839028895752) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 8191102056431446442020) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252833928) (lf 14630871130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350227) (lf 5903651734897633214476) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178773) (lf 8560199068592405823526) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 8486529180390187106332) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 1103496268653133856) (lf 12953559197) (lf 12953559197)) (node (lf 9003056068993060733092) (lf 6125039689778361270292) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 8560289153779092930622) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 1116998268757737524) (lf 12819095707) (lf 12819095707)) (node (lf 6778691653) (lf 1103496271069052996) (lf 6778691653) (lf 6778691653)) (node (lf 1958119) (lf 828752501724708890) (lf 1958119) (lf 1958119)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p34730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ac4ce912186f20dc288cc2f503d601f413a8311193a31541aa81072231447e30086c6a23b447470583431b81447603e81eb222e446e7668ec11ba234dc1758355020e0abc88cc189052242868508718a22f0d0c6ea827518a91de63e08778a22b3c84889c275195d444632985e4a21f3b6c1a18dd88f371dec3cd471390061c4a886c1030279442e0198410a213021410090faa20f09247d4510583ee034a881c035082144061168256a1ff161c56385c3159941c683882928df31be405a50c380ca430a87ec0fd092e034a87dc0fd21f31264069495792920e2c4ab47058fca1c1287bc3b7042543d603f86d2a1e7034c07780f903b943c63c786de8daf018404086d721bd43be8208790a1db069404e50eb87c6117a874c08705f6034a3c9c32301a51bde357852e8de702d437986f710061fcc36f879300e6002420b50e780da0bf406950e583d601f487250db80c2436a872c10706861b4a871c2930026060a37dc0b50df61f043f385faa1c31b8c39f50df8902018482d441980c2106286ec0f105c5436e00480728dfb1bf405a50d98d5e0e6286bc061027d43561c2821285630ac436e50d38de602d2868c5c504a51fbe40587ef0c81433e3f9870b2159433619083d8a1970d541c950c980c200fc03950c7876a43161558326a187041c0f4807f06aa0d0c0c190ad2183415438b503d87be120c365c017016a40f436550bf8f821d0a85ec1eb00fa42f23ccc77b0f3142f61c9818321771de43e0871aa17308bc12850b78dea02d281fc355016a40fc0c150b58602188a859c0ef064d42c619082dea15f018406b809300e61b8c37650ad820e04f2146c355051940a60369028a15707fc17f83aea11b196c84650a986220efa853c3890771429640c876b90161daa851d0550e5942863f28740a13f07fc18483aea13b1d0c3e086f0a13703bc16a8326a1330aac18b5097810603bc16a9064a12b1fe43c0426585fa0992849c68321231a8c3fb880b10111cde3ad87eb0e6d40c605a903100e540a617e9028a11f1f1c2a5508d8cd61a0a845c8190f6b202c3da50898cde1a0c1a382770771421e82a873ea10b17bc31247f98ff61fe2841c6fb01691e9e40587a6a0231984196833c8ed30ee48088768a1030cb419d507f83fe0eca83ec5bd1f5141ee198838f06b540be076902e902b205c40a901c8e031c0440286e0a0f3126c0695077894e14ea83ac0eb20c141ae330832d20d541ce1479071816a40f439e473b90061cea837c7f30e611b8e3f986e2a0db069c10946d380c61b4a835c33b20020d6a834c8170ed1419e330833b20361a0a7d6c083013d1bae40286ea8dbb19043518fad0fd91ad636e86b4a0cb015404d5063900a1cf2830c0830096026a36bc799016a1b5c37e505f8dee02d282ec7f30f25416e1f1841ea0b3022482bc49501a5414e82980b48da71b4c05a50558fe61c2a829c70b0fe61bda369c6d30df11d4e05a86fb062e1b5636a8752a0a30154128502f81060714817504f90061c1a81bc063206d413605a9031a0621b7a825c309209301b413250478fca1c62369c6d30e1a04f2822c0830139410e0f4813ca083201438a478f90061e3a81fc715207b201437a503b876a11fc10980b520621ca281cc0bb064d40de0839035816a1bdc367c6cf0e1604fa399c70d0fca1cca819c70710061b7a39ac8050e01096e36a873484a7094c00f825a8347021408981a2a063200c379502f80a6026a816c0bb017a0eca815c06d061240a61168264a04f3e8c3405025804200d412850238d661b7640a86dd100f201c3514fa5810a068a1d6c66b1f490eae1d680cd07551d9e30386c28db71b6c3b35001a0021da2810c2370472195a80fc4eb0cc60d3434a4ff78cc6139c7fb501d8cd640127fccff90ed1406e3fb875790161d5a36cc7f90db21e041dc5019861e0ee280bc0d10a794026351854d2012202280ac6631fed404e7e48036a0231b743be500f8ce61ad2806c77d0ec3205c3b0500b89da3fca804c80b0f89401e10783baa00b1a6435a47598eb20eec36c8780a0072054800c8170ea93ffe19e8fcb8d463f2c3ac46858cb61a123f8c7f10c811ea63fd87a88f671ecc40b871e9ffb19dc36147a58f4a3fee40b87b29ff3205c3fa4ff78b961a427fac0f9064d3fce33185d50d213fc636c876506913fbe3918fed8ff61d627f5c325063a034a7f4c37f0d553f9e18282a89fcb15243e3c7f90ff61f1a2bdc6650af53f8e339838b068d3f86118822f06e53f7e2518fbe9fbb0e7c1b74fb787e23eda7edc37906e53f6605d80bf0a6d3f5e25182050a6d1dce40187729fab0df43554001801200140008483082e04fc7e9c7951fa31f94386459f8b2a167c32b4fcf8cba15d47e6c6a30fa63f2e3fd880c9f9308c411986569f8f19dc29a4fc580de1a4433c84229f87129c0694fc189323efe0fd85369f7b02e406382228d2f198c34b4fbb8cc619dc34a4fb9819a088a7dbc089093a119a29cc08907d63eda29ac539019e14d27dbc49508cd3ed635183b91012202c3bf4fb387021aaa7d8c4f71f5f1a8c3d98fad902e201a7d5c23505513ea632d86830ade3e9e3fb87d190161f427d2c6830d663e8e3fa8fa1902e20527cfc65b0cde1a127cec4bb097a00da7cdc69d06620e141ac426d846a0c0c1364f9984c20a0a340c65b0d01) (ReplayFast.packedGroup 6 0x1f6e40b87da8ef71dec3f447c38ef61f0a3e0c7c10fcd1efe3f287be8f631f943d8472f8fca1cba3c6c8050f191a8e40986a29013204435147ed90121a8a3c4c80f0d451b4640686a28c831fb432043e78f120f9a00bc6d1002d1b3636680168d931b2400b439386aa07ac1788392a087041c031904284570784115426580da099280ac66121013fde33c8ff69fcf021c7f344678112119a051c083014515f6332857c84d301b4134426780da099a135c06d04d50aa604382a89f57021c7d546918cc61a4226cc66709b1051603581448137020c04d40a1810602822c1c6650b0515fe332857e8b0319942c044df8cce137a26dc66709b5135e33384d689bb199c26e46938cc61a4a34ac6630d29068604281a0833f02140cf4f298cf24052136c06d04d90e56186907883ab01a423f80d3061a3c042438491072902d605a81d51dd23ca489190ad82aa3d12851c1511e8942661558250a0cb31240d58c3a8e8701fc69b8d99055e04140d582912142060a0eac0b503aa386c7668f0d00fa07ac1aa82f504520a4c3a187c10e363c840a88e4f0456052c6cf422b80fa04140d3818283ab07541159051a24e3b023a5c561006d1c563f5874a8457075405a871504564144830c27518c14146830905102964452115c2eb191a382c72280e103d60d541db822b1b32052c76d506185d608a4082872b034e09d4635505184ea3122115c1a70456084a38ac1d5016a1c540a891128ea30df416d4715816a054476d41d5816a07540aa8f2083ab02d438a875120a1074e0ea86a903a541460aa8f108ea3053c3a84a2b945606a40d38cec9457348c0d58d88933b01fc1aa82930e861f04378872b000a024a3a8c7510eef055470f475184520bac3a8872b020a1dd60aa81491b491d460aa81490e7b394c0d38da48e5701fc0f583551456060a38ac1551db508ae03f872f0e561f9440287410e2a438a05ac0b504563ba47948e231e2a376c174807d04520c5c72a80e50e7a355c15781a9051e1d0c3e086f1012601046d5874f82c23d1239ece230452041c0f4807d05d2019438c86cf051d1c6602580eb013d0c5e0b38f44845708ac70d8ecd1e1a375403e835505ea08a43a7422b84561c6418b8e111ba6350406d870d1c960edc0d481eb0626428c109431785d601fc11483171b8233f40f5835501b60abc14987430f821bc438d8dd902ce37140d48093000a060a18bc22900fe0bac3bb87751a1e37cc06d82af076e0a3c39e88050ea20c5a3bbc3990eeb08a403f82eb06aa1d3e14987318e7e1c2e3f9870b06251c661758ec11c16374469b807f03d60d5408382af05221d0c3e0871b030606a40d58e4502b63662383c48f072b3be42188ef4845708ac1ca8e111ba607ac07582eb06261c1c40187290e9e1c3472580e5076e084c0d2909920c11c360b38f10872b0e546e083990e1a03946f9470d868607bc11482eb073237cc1db87190fe61c3470f471980fe03ac396873f04260a3c0d282ab20c11c36032870b221a1bd60b08d788733059c70f4395845201fc17581eb06aa0a4c39f873d0fe62014385872b0eea0e54072839906860c5486543999bb2059c6e2439583d60c4c6ec81671b8a0edc10981a702c235b2189c1eb00ca0d0c856422b9d82382c6e881eb04560d140728e451ba2041c1aa807f01d60bac14887190626069485e8167221d0d16083834180c61b3a115cec1009603ac04190ed04550ac61db831684573744083806303d60d5403f81830e2e1c543f988050e161cac856910f02ce43dc72240b5816a449204ec08301da027204fc0830556027a05ac0b507323b347608c8d1c163744175807f06aa01840f581070dea0d141a0870d0312060c27787311c8a0edc0d38d9904563bf4158873d100a1dd41ca86ad0a690ac6029807f05d60a4c1488225044e0aac1288e788457041c03f8bb1176a13cc3678293052208ac1584731834a018417580ed0d9e1c6603f808305260a4411382ab20ca39e2367c6cf0e7d1c361aa807f05d61c643f2874105260a4411282270556414473c46f583d601841aa807f05d642b4386870b0fca1fcc3a0877705220c448654399a22e0e62296c1051ad90e6688d82f500ca01f40f5873106aa08a4149873f0e7a1d0c3f988050f821c2c37a87750e36432c1cc899d0a5a42b46ea452d89de1ab40f5807d05ea019413a8315076e14b24cec1eb00fa062488c81071ba91cc68938f0c816b449405a910f222e3b347608c8d1c1634dc175807f06aa038401c82af05221d0c3e086f1012606a40d58e4502ba366205ad11d224a267403e81eb016a3b347608c8d1ba234dc175835500c20abc14890cf0e7d02d60f5807d00ca0bd48948ca51e1a37546a383550452041c06b803905261cfc39e87f3100a1b3439886f5002e098c05a83dd082a161423f8f31084701bc211512985ea01940f5807d09de449c1aa822905261cf440286f50eea432c1cc8275062a0edc356852d98aa02d4635852d08fe33140fd853ea24f09d464e452d85ea14b487251259dd23ca4891c275196926764ce911d9c16446e63082751c35267688e807d03d6446c0f5807d05ea26747868dd506aa08a4083818914574284149499d85ea26741da8275145542ee0fd853c945707ac03e8c9d18aa0d548658107217606224ced11904ea327461d8355055e)) (q (ReplayFast.packedGroup 6 0x41b23f5c6630d551c663f581288e0b38a438c8ecd1c363c34032822900fa059c727816102da367c79b81a7020a10f479784310092131c3828f308e3338a438c8e1102ce392c0f0816102da05546ce8f1b1ba6069c0828f83887a3c5c02484c7025604fc82786fe8e330b9c89a82291f06059c6f9816102aa35e438c8dc102060a3c0f183409f0744d4114806500fe38a404e8277087a05840b68449086236d47c68f831f0a069c83d5151898e012438251358016382a714ce291e6a059c0b68e4f225f151c79b4e299c523c640b3816d1c96151c78d4e2980fe0b9c8978e0b1c56019411480e902ce05546f98dc103c61c64147906304ee42dc7178483086e38a2897c2e700fe012c0758069010602d4005809d00ca08a4072816102da44fc88ac1e10e82418c8238db3216d3e3e263812a83ab11fc2428483090e331465d8cc9040e01bc0ea4f8b9cbe44fa7c4c13f2182061272fc1e10e82418c82390b7030a11fc2778525198a081c29b4db78e82418c39790b7042612142438e5e9b6707846d981a7020a061427785251b6e081c7c485471f1536de23f80d3061a36dc24385471f1d36de29b8f889b6711fc6d88485090e36cc6db820703a941ee02484c7020a1c161ef812b0e0a005a72fccc519920ed435f83aa813b002c11482e704ea027472f8d2318d6394c15780db051e42fc3788161225d397e13b8275045241ec72f4e6187d2108a72fc2e71cbe353c6d282af01b606ac020909c9cbf0b9c730828f217e1bc488a80e901b6397c61d84491acd44560b391349cc30abc0b38c3a9cbf059c660409d84ee09d4114806505ce01fc04e8c6b1ca6399c0b081550892110c21b8d891b8a398c72f8e61020a07a48a8409d813a09dc114806505ce01fc88a8f5d02b6053c22484431b4a376421b8f571e9e04140f48f5322a303a4024903c813b09d4137816715fe027463c514f804e09428a6c29322970d441d451498b0a108a8a3c6bf0a7d45160c190a10525450e02a9044a2833f2412c513f813e0a3a89ec5f9199144ee24b8422a2732f84355513780964112897cd23145644bc6c45135987641948978c48a267154c7d45131808206ac049512f8082024a896c25104661792895c37f03ad44a602a80ed05b2072c04d51198d7e14f2872c6bf061a0ec22b9cfcd0ae5434e0768fac83ab0c34069400b816a434c72281d5191a3b6c07291191a6e002c15781a90072052c0498dd121ca1ba288cc1d5191a0a0477f827b1cf203945d982e700aa446415583112252366405181cf03a21aaa894c1e1034e00ec892c21322471cb488ec6e300e5446676d91191b32052c6e8911d02ca3bea88ed0e50dbe151c77c8073007e10ec77951199cf2446476d911d1df61a3c01d81e100e61b943978213076a0d3a88ec055223a1cec14782250076041403986e10e6a095c0958579098e3bca88ec03b22371b7c03951199db6069c6cc814b1ba2041c87286df00e6001c147873f20aa1fb288bc0f1208907560ea8edaa21b024c003828e83ab07540b0800aa1fb041c0f086e90dde1c4c397818304260d443a1c3b50751002e17380e51a6e0abc0d4804303c201fc6cc8743020a010404986ed0dd21c0c389873b025604a40c2828f096a405400587550f9643b67fd852509ed075604180eb03a943ae2bc8252a1cb041c82787eca1c703c47d640438086089c84ec093213a0a3a0eac0e503c20b9c03f81551ba2018c08381d520691c1e82a813e83ab07541038efd090a1c1a869d0d31a6e0abc8408c8d00723b6c0ae8d990356200a1f7c6a30f0a0eea1f6c3ef07da195a86bc1ed0f95434e5d99081191a09ec73c809d813a433e0e590cb839a1aaa04ec055013942f60d29044a15f0d1c3b08754a103059c76d507b82b6057488a506b8356267282dc1551ba5403e0ae90649f8b014c0e2809c933b0414395481782ba3b6a409c1a501451b3e0f886ce902307b481b480f85e2267235ac6990d691b5e24486d68e570bc4395428d80fe0a32406c08121d51bde24986f690170bd487248058916416a401c07b215d0eb634c83ac8ff7198c7e247f383c644323f8c06f21f91fb60f190d68833120c20c47eb8d3a41aa3f4c69d20f51f9e34c900e80e7018403944fb8d3613ea27bc69b09ed15c632e85708ae719742b9418380fa060a147c07f051d061603e8184831301f40c4441b80ce106a049c07b0125105e0338416883f019c20f441d80ce10720c3c07d030d098e0328262827f018c09f414180c6050209ec06302790cf6330833c867f198419f44cf8cbe133a266c65f0999132e32f84ca8677198419d429380fe0a4a22fc08108bd1a0e32d86828d631a6435843598d3a0d6227ec69b09f913e634d84f886bf1a741af435d8d3a0d721adc69d06b51a1e32d86868993197c26446b38d321aca35bc6990d6d0a4603f82908aeb19742ba456d8cba15b22b7c65d0add1f963fd87f08ecb1fec3b247d38ff61f4a3f0c80b0fd91e76405879c8e8f202c3a3472190161c82366c7f30d991c0e3f987028f97200c86946c990061b223c3c8030fc11e163c387848ee31e1c3b8475f8f0e1d7a3a6c7870e991ce63c387388e4f1e1c39347c98f961f223ddc7cb0f751eae3e587aa8f471f2c3d147258f961c921f3c7eb07cd1f7e3f587de8f431fac3d047d58fd61f52320c8170c81) (q (ReplayFast.packedGroup 6 0xc9c15580930dd21cec8a582909deb1b7c37087130dd6060c14480929dd31b8437590c50125205e0d481ab1c8a205c6cc4e7985e6417a5d9c0b5191a001c69b80d700723b047058ee91dea382c76080b5191a001c69b80d70072002c03981a91c8a03e40d58d991dd207ac1aa82f101ae018403e86df0e261cec3b987cb05260a4400982ab031213bc5d98327076a0f4c1c98147221d2ece23f83011e02124c7df8efc800f02d46468e0b00fa3b0400580ef176639140f080df000e3bfc7488e789dff0bfc030822704fe3b6c77f83c71e720c9a003cf3b1d82382c77480071c163b045d98e451dd23cec05a8c8d01be3bd677a911a97672ecc8678f309e77002c07780b5191a0184705807d1d82069484b8e79044e09fc77f8f311c8a078406f81a71b32014c04d8f39855618743108f011df20bcc24390729e6302d4646800b212e39e413f8eff1db63b0411380ef1c160f4c3108ef901c63cc477482ff02a20c9c6e8861d055607a40838f0105e63e3279ac01920893cc684b8e79044e0bc41aa82930e7e1b8c84b8e791e4300f40394f0d890e1f2a77dc2070751001e00280070e553bd61aa82f10e261cec727801305253bce02990449d9b03bc748c0551ab9393e1aa81eb030502d6705800b016a42047228edb1a6e03640d480f51d82393c77483c705fe0c9c155816102da05546cc8efb1ba201042a180931dfa081c87e4e4f9c9e05846cc4e4f83560414178835503d641ac0c18225044e1c6c73c90bf009e42641484bcd87020b8205ac00b1c163b048408e451db602d45e68ee8873b0e740694e1b8bca08cc2ac82569bab0bfc10390fa9b6f012c07a8d5d85aa3eb26a3c207013d330e2af85e48e871d0c1094ca587be105a5e7c60301a52f361e380f505fe0c9c155807d0106426c0b0816d02aa39e46cc8dd1044e011c0828063179a02a4073828f1df21cfc218843d0d9a3bd41ef8ef2979b37440318efb05fe03d4034807d0a863bf410390fb013e3c041799115051d02d61aa82f103c2012c0b08d99020a069c8a28225044e39e416a8250801702d40058f20872b042c0a24345840601ac1ca400b816a002c78842d98946108a04fc30d1f8502762ac85e4801702d470f800b04520ba404f82af051e42fc06d807f00ca02d404e81e103523a448418705008a12ac7a78caf087a3d5a04fc0b51c3e02d46a7800b016a444c04e81e1001602d404f82d904ee05246ec8f5d089210dc7ab80011ea50b6600580b505b209dc0248f5d08863d3a04fc0b5179a2f2c02580eb013a002c04f8344979b02740f080e5001608a403f82e900ca02d416c8277020a3d742248443086e3d5c7a7903d1ea52f2e0a48dd8868b07841748229068a0a3a37ac107027d0b666d280b5816a0e0c16c86f51d9a386c7868bcb179e351c1778229179a393c0f081a901b2330c65280390e0a0adc6ae4d9f8e2606126aec07301b21b943978fb50425330e0b08d471d9a0bbc70d8e4f035203640218d9f00823b3417781e1045204148a2835707063e14827813f02aa3752021c2b300852f367868e1b1a8e059c6528bcd02ba367a5e6c2ef0452041401c80d700fa019413c8f3902a237540f48db719863cd2382c03901ae427237ac2d9016a002c3828d5d20c20ba47088d0f04521bd407281ad00822f326aec2751ab93cbe19683589abb357464e905b1aba35040d48c9d02c205b46ce8db59e36041c0f08f830a8e3c626aec22903c201f407282e900ca09dc7c58d5d1e763cc41578041051e418c85b84ab02c236c42248db49abb0194174822904ee3e2c00281e11e5e35741578f8d86820a3a6aecd6702c233b402484431ab93e2e0728e911876359c79884491ac6078403e8107088610dc6ae903d1abd3cee61d8c550082052c6244f3182aa33f2797c10700fa039461d82af0352397c1474e9181ca06a45e6c2af21391c1600587051be6059c8304705801602747258167224d002e705800b1d810b6605a838301061c1416c8ecd1c363c34652806504520bbc03e8bcd1c9e078406f8e911e6a03c413882791e723cbc7c58dd500d6080c0a58d9f020a069c8a283571f0a1f2c23f80d3061a3cec248842f1e613cbe01f843b1e5d3e2e08381e100fa330a7c2c6ff0e5204a41098f3786761d5c3bf83b89d23037c0f08e911baa05648974e9180fa0bbc1148065020e09c413c8e911e7236dc01f8f2f0af2094c155828f20c642dc24184291e6136de03986df0f961b2423f8483090e0f747988f3b198f166c2114bcd979a03b41388e9100aa44a48659044998710bc21d8f311e5e0f7c63cc13f1fa2005a16cc70505b24142409c1cf0d550b6638280b500fe0b9c89a80650452204c078826f04ea31e46308055013a039466181d1198e0b641474cc780aa03c404f42d998c2052c62a810700aa2bfc16c809b034a397a16cc2d90d55074607881d12089330e1738c611892069c08280e518f20154078807f1f15204e89a822900ca1c1405a8cc3017e0354076826f04ea09dc63c8c61198231ac66381e100aa0b9c03f8f37051e0a4c1558351102636da79bd063216e120c2438cbb1992166c21183f30bc936de173807f1b6e0a3c155912c9c531dec2fc4cc3a26a08a403282e700fe1c1404180b504ea3184660809d03c203a40ea85470f96420c6618729217e05941478c490622) (ReplayFast.packedGroup 6 0x7840848c55195e052c3678c4906a204148a2410983c20bfc1778229020e45141a883a9078e32ba057c2ef045202bc08486f198aa07546574555a0c6121c85b41d582961b3c624835105261d04823822b02a231aa084ccaf020e0bfc177822900fe01941e381d518760c5c63581a902110c5e80783e683ab0f1c08382ff05de08a403f8065062e31ac0ea81099cbe04220eac3c7062e31ac04181e915fe0bbc114807f00ca02d40d382ab05ae3124147805320c642dc0ea841599820744355431783d20bfc177822900fe01941f381a5082a0c5c85b410982120c9a20ac1f901060bfc23f8f3501a502be05784150aaa055437882ef00863a6c0278e1a8de305543ba4555882a0bbc114806507fa1bc42aa82071bb2394c3a18f590a863d6a3a1c2ef00fe10d47ad8f53091e20422aac41500ca08a417783fd0de21dd402180690aaa376400d802d05fe0bbc1148107228a0d4474d8e5304a20aac14787410e5e1d0a2aac3fd05fe0bbc114807f00ca034c23f90b720c60a4c1a885548eef15642bd47758352394a378c08b05fe01fc1e38161064e28ac155828f20c642fc85b86f10126010402284ab1b5a10f46d8441582ce0f2c17f82ef0452056c19382ab051e42fc37891311b490d5e0d5815b1b4902be177822906ae10540578d2303c205245158ced020a45141a88d4f0d9f080c17f83c7075112de30085e2815f080c03482ff05de08a403f806501060554069847f1ca6078405790830df2069485f872f0426431c147441585de08a403283fd082a33f46a7810705fe0f1c19382ab051e05845159145096e0d4477d8d64882b0ff420a86cf1bb2012c041806905fe0bbc1148065020e45141a88555040e3d6c25b913e8aab0bbc03f80650aaa394a367c41507fa0bbc11480b505560a3c39f90550dea37622aac0d320760ea220ac08307fa01a417f82ef045201fc03283c702c20c9c84d816d05560a3c3a09063208e42dc23f80d3040e105425b8dc50a86378225bc1070d9d105604180691cca3ab46d9827308923e421fec1e103d237121abc14f06ae06941f381671bb10f9e0fc83cb05fe0bbc11481e9020e452c8a2435783f20bfc0b38dd905de08a403281e9015e353a18bc32720c60426155828e815f01a403f808320ea034c155847f20e5005e00382ef045201fc032800b002e03d407c80fd18c232d440b8cc106aa0a4c83184ab216d005e003800b015e388c630874f062e343c1cc8df303ca2db45b582ef045201fc0328343021235e402081ad0fe6040c384870f1fa2005c375873520c6096c37c910d0256098c15b83fd096e155420a83e70f110c5e3a783991be60c5c701804b1ab90c5e1a18357034a0c5c177822900ca1fcc02381030e121cd48318129048a0a3a1abc2ef045241d4155828f0e7e41541ab874f8eee37021abc06506861fcc18bcd790213058470f40af800e0bbc114807f00ca002c0578317102e0d041ab8afd160232d41aa872b101e0a4c08482b70e82418c82390b7100e43b40c34357861e1dd485682ef0086205c1148ddb020e45141ab874f1bb6041c72a88171b5601047c2904f027d1dd6114906b21861dd21a0c08b05de08a40d48a2b18d639541aa82930e7e415418981491b890c5e1148c8d062e32d483590c31b310c5e18b822920d6430c1a04c8d81160bbc11481ab176632d4832835505261cfc82a8313028e31525d9c31705de08a41aa82930e7e41541898341829e056c6b640af800e0bbc114807f00ca002c0578bb3102e0d0465a8c3b06aa430c041829318aa1d04831806b208e42dc0c3847f09de149466282051fae034c65d8301092233221a0c007045232340038e0b215a382c6ed82ef04520d02722c44b02e50d06083804b102e0d0489f4e0b84521cac86181050eeb1dd46b681611bb12ece057800704522ecc65a872b218604146cccc55028e31225d9c0af000e08a45d98c8d9aae1cac861810519fa05246764bb3815e001c0b38bb3038a1cc67a282290e5604146d240af8016001c177822900fe01940578c8d102e1cc465a8c3b06aa020c149873f20c6415485b831308fe315403580d3040a331424284931982187c664473185de08a439881a5226d323605781a5000e0bbc114807f00ca2ecc65a8c3b06aa07ac04182930e7e418c82a90b7062611fc62a8bb580d644125d9c00705de08a45d98d5706aa0a4c39f90550626053c67e4bb385de08a483a82ab051e1cfc82a814f02ce3d141898dd8976307ac0f48dda8e631cc46ab481783d6078472a473194560d540a482930e6233f205ac1a520ea026c6358053034e3122057c00b0602178a003c00b1c163b0405a8c8d000e34dc40b80af1c8a2ecc1798f0103c2035c01c8bb5176201cc36f86e10e261bac04982b70512060c0c388070c3e04247fd8ef90a8a13da5d9c00b1c1602d464680071a6e02bc72281e101ae00e4030807d176603f477c80730dbe12ac3e54bb38016382c05a8c8d000e34dc5d9881701ae366417f80391dd23bd606b8dd1807201ca6ccc3c71db502be0058e0b1d8202d464680071a6e2ecc40b80d70072366477a80af00e61b7c37087130dd6024c1448183020e051c6e84ef580163b0405a80071a6e3bf45d94d999c16323440b80d7007236640828efd015e3bd40394efd9c16323440b80d703f20f2c07c82ff0072)))) (q (q (ReplayFast.packedGroup 6 0x10c63080a51b6e380c1cc8df301ce38ac13984491c5d029668780d90e85010e00b80070016010c05280b5039e30ec06c8c6b195e052c18b8c54839f05840ad8340816b029405a8caf00a6052c62a815d18d6039c6608107078e08a405380a901aa42f48a2835105ad02d60a480d5015202d40b080a71ca6039c7ab816100a607441148dd9020e1c1c39f828f055641d40e79138816b071489b40a5845202a405280b520ca30ec06c8c6b07ce1bc205ac0b503aa0d066a780d91ca5075605a814f1a9e0d5c1f38dd8816b08a405380a9078e059c515852d020a45141a885e30c020eaa052c0d5014a312405a8705195e035405480a7016a31ac0738cc1020a08a48a28351078e075462a82d787561ab438380ab01521f8c30f913c816b32bc0fc83cb02a231543a083e6814b020c17f80d5014a02d472980e705ae05cc3ba84af1ca6039c7ab42d7888e3d5a05ac2ff0452029c05480d5078e055484d832705560a3c39f9055016a039c16b86210dea37241398de285af1bd46ef40b5a0aa36246e28105027d02960b39137034a0f9c0a78dd8808702940218007002e02a405a8caf0296205a05ac1611e8a430c5e540a58086047c0038017015202941a080b5187605846a740b58016001c00b80a90086047c05280b5195e02a408f80a5068206940a4870a816b035405a82d700a6058457f8c6b01ce1052052cbb316d632ba021c0070452005c054804309561cf405287308a5b362406c8cec814b08a4052806502aa05b42968dab1caa3dc408280e71ede10f42188f6322a23d9a296c229218614b4395473d800e005c05480430e62001c11480170152010c0b384ab996a2674624404384522ec4021835505261cfc82a831309561c140aa873c976306946468b6b0e16053c657470b84521c2c40b4b6b82a2059c40bc229196a31541aa8313210e0a4a385cd4f20ea0aac147873f1e8a1c2c6ec47059892069c63544ab9b8a069c6b640439b56069c72a4017800e002c00b804309561c147884803896a13da382c2ff1c220f1c13882791d123c7484d86211a823c6401c88171b3a1c142398f170af2094c15588029603447438b481784e23a2413c8f1d078e0bfc84d8d410c423c6470881ab08e63c5c2bc86cf0556094a3a7c1f9044512ae00b8f11002e3c540038043001609c413c84ab1e391c160d4815d1c9512ae7448ecd1a82384425583131ba6054472586211e32151c0ac8f1a8d9f00e440144ab80720ff67e882b78dca01ca021c0171c22327478881611b3a059c72581a702aa374c0b68db4802f001c032800b00fe08a4177801700860bfc15b83fd1a1e00e413c8e2f1c3e0f1c2558df30c4238ac03986df0e760a4c1a886cf0c3a370471881e31e1912ae687803901f20c9c155828f21c201ca1fec2b71c3e0bfc1e3909b04e2380a15bc2ff05de08a415b81df03c207a413884ab07fa394c6a780f907960c9c15587050e83069411143fd856e07840f680b103be0bfc1778229078e1d041fe8e650d9e0ec41a886ad0d7e0a4c7348e290e891d061e382b703c207a413884ab05fe03e419382ab02a208a41778cfd0e9e1c140d58d6c895712ac3a045559d9a3aaa255c3c705fe426c6e481511c710ade177822900fe01942aa8279056e353c7ae8039095603f47ab84731e9e40c424184291ea512ae17f807f0956420c37c90bf0e5e0a3c1558327076a0f2c72981a9042512ae310861d1eae121c7af42b787060c3c58080bb01fa2ec440b8b6b007206a43828073056e1b7c372873b0e5e0a4c109869d095630547da4bb1878e0bfc03f9083217e45325b5c0fd01f2399c73184870c3a39a2580c3c705fe01fc19382ab051e1cfc83186e3216e374440bcd670c4218746b184871ad11dd6035820301a5155607782ff04e215541e38e911d351d067668e9a8aab03bc177822900fe019413c909b064e3abc15586210c3a0a3c75585551d61010e0218e230e8207940f78df31b82054470f4741802e010c0058007021209e47178d0f00720bbc03f806500e61b7c3e586210c3a38ac2438e3083970f34355410981de09c47488e028087005c003800b021203bc07c80fd0396355c72a8f6f035211cc7b1822905de1c1415580431d4a09e48758f7283970bbc114835505261cfc3a086e320aa411c1898774821304240f5881721462ec2084c017000e09e413882ef00ca002c08481cb1ee6355c01c807f0c3a18847ba8f6f090e40c20e5c00b000e005c138810905de08a41aa82930e7e1d043719055208e0c4c0e5877596d632ec580814b0eea353a65dcdd119f92dae5158b008397001c177822906aa0a4c39f90550626002c00b82710212072c0a3874f82ba37620e5c1cb02a21d3c6a741cb99fa41ac6b6410982120bbc114835505261cfc3a086e320aa411c1898b6b03962c040d290971c72069c7798d92839732ec0d281cd0396393c08281c5167a1aaa65dd09702a23a6a5b5cdc9212e0694580ce4f15fb00140394811a01a0ee23a7d06b1b4904267488ea4815f014c7d64017800e002c00b80af18c204243a7480f8c2a1b02084c80f01ea0bfc177822900fe0194084832705560a3c83190b715fa38b4103881095fb124c2428e310c3e38aa408c3a922223f6a407c1e30e870e646f94109878e387a057c2ef045202bc05d80f501de03e461d8c6b0352) (ReplayFast.packedGroup 6 0x21e634e865b1f1621e41228fa79f96405267dc083010e02446988cfb068634f21e6d03f069a244444183cc9c6b371c69488329aeb1fdc3ab9014879b0f348384c779a0e094468043cd8106021c04283cd1c6a31dc82d8d078106021415982ad1a0d31de1e083cd1b0205f463b8d751a3538d61e083cd1b020aac00d802d04a234040be8d2918ee35d61aa8d749b030aac00d802d04a2030c8248083010e20cc41782451a02371c1aa8d2d9a5a0abc7474c778556006c0168251079a0f0406190491f4e058482988ad18ee222a6b8c245048e223a68dc0871ae2346c0d481ab1b01346e6b88083010e33840d38d1a9a53020c0438d29035238d2838c089010e1aac73bc6450bc9220e1bf8083010a08740e981d9023e04d428e87a920221d7c34e865b20d91ea634e865b1106222c2f687a898ef021c1228d011b8e0d5473b8c7704ea3a3a6e3ce871b8e0d0c738506d8bda1a8a835c4b50995419626584b51159414e04480850a36414a830c4cb067a1eb63af87aca0b7341415c8e0c9a03020c04380851a0237ec1578dfca0a712e428b5051843a07627ebcfd72075411e041808705c136ee6fc83431b7540fe060802b028940f62c98656a0770df4041801b010e00b47ea9035882a0b82817c7890faa15b26b8c083010e02146828deb035a35c2491c923071e22b2807c01b005a095a7f8cfc30d053f5e3548083010e42c27b3c69d0fc136160448087096d35d604180851a3f347c6ba43498cde0d2268fcf671b0a06ac68f4def9fe2206a6bacd751bdd3dbe3af8f6e86930d243428fc38db620027d3c02b003604ea7c8c77106b53e2e04480870bd63e2a7c7c32d1ffd3e3629384f89f1702744594f85843a0f5a7c1c4e311413dd60d681a71a211f963f2881a8f53138c25a87a90da13dc630086269edf20043414d759aea06b46854f67834e06a46734d278356349a7b1ce1d1a9606ac6d14f5f85fa3d4a7aec6610eae1f8415f833e9eb708ec11e86569eb301fc17390829ea708b41334f45a1c60e048224f3b81f20f4c1934f39891a0f8c2c6841e9e6b163420e4f3185023b8a78ec0531e3703bc1668fac9e3307fc1b4819e9e2f19c43594f1581f23c460fc80d29e1b03e4780c1fb01a53bfe17d82c91dfb08bc1544ef983f20bfc1e583a8902b20543fa4ee99f4e1a0a758ce5501a602141b94ead88da3aae2348ce89d4b42447cf43998732105a748c4670bcd3a260f48107030539a617f83a89ccf0bfc1934e658f922022731c0e3090238ba72fc0491f1d3956043830501a51c06263870100e5394e081810719b11c06380812a9c9707341114e3182323e92717c063206938b60f48183218204fa715c57904ad38a602e80369c4b0b9c11382ad051d387e2488587083d386e0fe81130289382e0f190530281380e0ff8369060a0ea26f1c3691fcd37867f687808fb7154c2b747cf8fb61f3a6efc57b07f613226d9c07b0bd236ca6eec3050761376e25c84d69bb31c9c0d94dd38cc63eca6e4c6910c9615f26e2c5d11829370e195875f067537063d588089b7f15642e8857a9b6f146c25c84d89b6b1e9c3e8856d0c7613226d9c3ff08f536b625c84dc9b570e241ae4da58cca1aaa6cec5591b33174c2bd4d93853e3f6a6c4c5590bbd35e632486aa9adb0e0c1b74d658a3a35926b4c725101135960ca85129ac710242bd4d5f8a4e13ea3d4c7a90995357631f835e9a4719ac3424cfd8fee1a12664c55d0ab600da3c9c31b0f2533161bc86aa9983183c0694cbb8c021b0265ad095077532be09a84d8993b04940d94c8d87060eea635d0690e3d318632285e098ab0a7c2f04c4982ca075a61dc6a30c5a1a1260ac5590af92f2e403832d20d20d7a5e0c29f06d92ece190862697630e0c5b5c6010d8528ae196835e933b139c7f94817a1221a1235ec6bd06dd1d2e03e807b0e87083c0d84741896a13f239ec30506d241fa398c081091a1f2a395c08301da034a386c01d04a11c2e02b90448e0b1c2c0f487048e171c2c6df81f11c491c2e0f781eb03e6370a383c0fb04451c160f681eb1bb91bc625181f50a1614da2aac1fb01f643e2296c063100a3f4c09e44ab835a024a20ac66504ad0f9e2af85de87a300fc20f8399a1e201ca1abcd690b1a357a1a0c01d20890c5e0fe8113033d0c4e0f7834302790b5e08681f5036e067a0eac2ef045242720e7c0571f5904262b1874a814b126429e40438a3e1aaa00bc07f05e240fa005c07f05e20d5483840078016001c00b80430212327406f80d71c9635045e08271014a3a22084c043002e029c0848e4b01ce3c640e781611e21073e7258e111b3a04140d38f1102aa374c0b68f831e3504263868043802e001c005804301ae073c0848d0e839f005c02180d701c6001c00581cf1ac609e43108d66839f005c02180e301be001c00581cf04e209e4189902f05aa075475541cf802e010c07180df000e002c0e7827104f20b5c189cecd1c710b5e17f83cb0aaa426c0eac6211d5d073e00b804301be001c11480a70152002c0e78e551b120d540829145034a425c1388e38839f010c0038229002e029c054800b04e2073c7a28da51d360d540829097034a45120e7c1cf020a07547668ea483ab08a41aa82930e7e4154189872b034a425c0a88dc8839f3b346c940b587a21aaa052d0cf212d010e00b80070016)) (q (ReplayFast.packedGroup 6 0x356e35390349aa71b943ca90db082d35162ed85dd0b5d34ee1bc836e9a5b14740ee4d2b8a3e135a694c5a31ea5346e72882751c91341e1f5846681b70bb406d905e8a17142c7d24d01a0424122661c4f5031131de0f982f921b1248e07681b90135245e1fb8656921714347db490585de098a47fc05b0822134c22a477b83d2041c0d38f888e8b0a3c3a2877b0bed211e42385f6919332d434348bb80da099c01680d2912b1fdc3e8856c91071ecc0d8487986ee1aaa42fc6070cf61b02424c4532276115a422c6310c66418241fc1f91ca9209e3358680815f02bc0eb45c98aae17223d1c7a30fad13c62ac82990bc111763c487a108f9103629384f6880b10142068036879b007488542c78bd6091c18882c6856b0e2c1dd428980ae028a0c0c089010e330a0bfc6611f4d023e7eb8006811b1b447f6833a800f232415a8007079a13c4829891f10e2209c044808300f2006c043802d010a0274494889504b2092c6ff8d2b1d363a140bf8181011e0234144828b08b917262e4857a90730e0c3b3c67b0ecd164e44a8125109113c61e682b5000e0224043809d11ee21c4017801b005a24a4208825507fe091c74c4007879a001c278859306fe1a7442f88ef0bda20fc32f8083010a20e442284b5041623fc28e81d8907f0dfc1e680c30182138434a867718ed20e632f8083010a2114404820b0f56074c08f84ca8b270dfc06280c10106021c04290530a3e076442f85371aa638847898355055e3d2c1e58f2489e320fc00383cd11060314060808511fe14dc4914007879a21e41e688bb107202240438085013a178c2f28007122e1a4c2c9885f0bda0cc434e88ff12162414278867519f7154c32e86dc922f19dc47f8527122d326e04480850a3a145263bc3b31f09248e0be8e209177030c016904890f321e4419488390f2220a450c6510bc9220e1e6883290f303140608089010a193433b853d0a3120e615a83cd107222ea422ce650a9520e6417883389da1a52417c089010e192c2f2482b8f5613223d4c37f057f199c02142b59056020c0428879056a0afc1bf8882857f20ac43c865b0d3a0afc351875f10a62114417824b20290afe04480870bd6027442242b590661ea41e688330cde196c34e8083010e20e4271882f0d0a1fdc3ab87e1202a0afc15a8d3a8f530cc432d869d010602141bf821d03b2074c28e811f0f520cf43af906c9067196c34e8083010a3e2c419837f12463e0c45088090f5608740ec81d30a3a047c832492386fe020c04288838a3e414243cc8a7110623bc415865b0d3a31dc2f586a30ee20cc4829887906b605f447f4879a0a60e0c43c817d124603140608537223d21e61c7838320a640fc41580c501860304041802d010a245c29b86c50cf6099c0488878993314dc3634c778112021c04e8904910720ac32d869d0112021c2718853114e19bc34287f70fea1f847d085eb1b0a178c4968cfb10c717bc359485b8bfe1892429c089010e0272415c8531056216c337869d10c521b66c18d7303523392431c65b09c61a143fb886b0fc120ae42983cd207e030c041802d010a414c43190491056220c429903f018603040448087010a05f46de8e0904c20d0c4368e1d0766181c2f1482ba0a6218c198865b0d3a021428f882b02fa21ac6de8e090d460d0c7c8488390560dfc44143cd879a3f5c42f486b8112021c4354c71867a319e3af88010d0921ae2f4809d10d53176041801b010e00b412b82e098a3020c04382de986f15bc492c7d50eb522ce195833c879b0f344644883826a076a423c7c12105117622d845d0d950f361a68911207e220c1e68847005a0aac00d82511166030c01690490556021c73889251d0609dc2e98e8a924b02140438dfb018600b482483c71e7638d2459c0c3005a412415580890106021c12288b3124a30dc6418ec11a6209fc13d8ec51d7618842368ec2986f030c041808704e232646288c37078e3cec64d8c67068606a4419492582ce058468d882e9167021c0428e0704e6174c70b4847908e021c04485e2908f0aac016801b04aa0f3481f834d1222220c32d80c30182021c2f78c5d18e2211c1d683b3125a091c7434847855600b400d82550186412404380851166091c6fd8e871ce20f2469488330c0e098442348b3916619bc19883590eda1d941a382610c0e2492638c2ab005a006c12a83831ae2030c0169049010e02146fd8dc71d1620cc30e8d2902ce31c262ec2ab005a006c12a80c32092030463b83b318ba170c67dc8b3071e24b263bc60719f131760438e8704e63afa1e6d03f069a244401682ab0112020c00d8087079a0f1c04e85e304aa18742ff8c5d06aa31dc67cc5c10b86249263bcd5b05663a9a62ec2ab005a006c12a80c32092020c0428c5d1166170c1238e0498bb21e41598dbb1c0121e667c8d030686342a1e7cdd90d450f361e686a9018603041e783d91b0a0eca1e7c2ab0106006c01683c9079e0d5467d82511a590f3e155801b005a31da1e6d03f069a244400d802d079a0f4c0b3887918ba341c6808415079d3176061802d2092021c0428e071c1a09d462e4879910621e264cc27104de3262638c0c3005a41240438e711d0609d46384cfb85660ab46a243cf879e1aaa43cc3c907a6030c016904905560224041801b010e09446c0887919f60d5404e8d711a59) (q (ReplayFast.packedGroup 6 0x471633689e0a0330e0c80c50b5a16a18aa61fcc3f1f3d470e33b86c0a33b19b48ce51c1849646fe195833a922f0fd448b4eed9dda1a8a8dec17b0a253e2e01a80211f1546ee07e8326a3730dec0ca85130c8e1aaa6e1cdc30d453e2e1fb83eb1f1546de2e9857ca36b138c8d9c12522cd469e19591a6a363083c1f751af87160fba8d6c30f05b546ae2719167908a459a8b2c38b22c90ef63938785041e0de47ed836d02f60e0c3a183bd01160c3c16f51a98b9a16ca8d3c241067546962ab85c50af9455624a9154a34713040ce8512a34309243ed519f8c9e3f728cec5bd0d051eae3ae875f0f561a8c31b84cc912b17a444a519b8cc2205a8ccca4507162aca8cbc4b5157d46567ed836d03fe06828c9c7210efd46461a7816e9f9b3f342b74c3f865630fa8c7c0891f3a135c26c83eb026600da8c6c0cf0761462e2a587c70d01462632d865d1445461e1c591469123196c3308890a30b0c148c1c1ff075d460608f833ca2ff18fc19d517d8ce60e2c359517b8cde1a0a8bcc21501a545de0bd81daa2eb03ec0ec5001a0023cba7c7c69d0cc23e3a8b9c389211a3fe479751718f561f5a7d7cfaf0e8145be33d85b8a2db0fdc1f5857aa2d708f4117857ca28b451440d5169a0061aca8b3c685223b1fdc3ab87a7223945963ac88b2a2731a6489c4e9b8fc21b443fb8fed1d361a0a8b1c20f036937066e084cca2c31d5419d45b78b6e1fda206c4b50819457e33b880ea2bb149c760515b80ba095a883c5c3220d45660108256a2af190c35551558942189a8a9d0ad02ed454618f82e2a29f28ac8009014a29b20543425147996a3e7a8a2c7f9211944fe32d865f141544f60fa80d2a2773fb445951398fc21fdc8464e0b80c6382a813c58b204d36a634c87e10fee209a6d3c7f70d01360e6d38d830a8a36a289bc173088205ba89ac20f035d44c6222842d0b6544be33b86c4a25b043409d512983ea088a888d0a50d652e0e88885410a8e2e0a893c38307b14476265863f06792f2e34e8bca879f197c09283cea2371a643358816a123424434351158cd619bc4f2511389c62852888cb810a8a30926fdc34f17c9005e0f58016801707ac00548958b7a22526a9c0e31aa5346e6fd8d1a81b701ec06d452d83e214b236bc0e30dad42f607c90bc813f020c04f4f13820a3c4a661c1ed19853cd62488f349c9707ec7254f1585fe3c52716c1071c5912ae02084aa851b0bc414646f783e61bda402c06710090eb632d83ac846f08dc134509580ba425283dc20120f5443e1008fa6a21b0e2c3f350e5840e43927a2c0f11e891c1e0fd87068fe7018c3f94fdd86ee3f72285c2010a1541b62cb906c90d717b443541d180a607427d5c3031f55442e289865506e5441603e807f145543f6253830701a543b634c8788a1d71a6434d8920a1c3092c16250d9845a4122865c64d0d21431e2df82470bd61f6a861c2fd04d54306018801d04ad1bce379800300220e6285ec3d3044542c6116826888370f7c20d50ad872a05e2851c0f1014137de2538207228d241611489049a4f016409d49b58bda26d2689cd131a4e37da285c11b0a15027e03480eb013d42760759136a1331aa414e82e0a12b0b242bc8255845e0952843c4b90a25409e33590270d6142061d983b106ee0dca83fc11b0a1e3e9283dc49f0a1a14ea499d07b1266092449a507b848a091c4a0507584060ec2838c29f05b541b632586450ca2408417e8266a0cb17a42b648958cda154c44a8682a0c3138c475505b86561b72828c5e91f5140fe25a84c8a06f1ac47d18684a06b1b64343501b8bfe16ca7d3c50d03413e460f180e51c5d3e2e12885809e4b17ec1e38f249a2706b40d38d129f1301ac0ba4f8583e204fa7c1c1f102793d2e32885e09e7b02e400c8fac9e7713140954f378032453a792c6ad07613c4e02081ab02553c0e0dc90449ddb1d7c19f4ec58d06406c19e4ec3850e3e6a760c81521193afe33b86909d7716e44834c6798ce404274dc63306793a663ab88b29be31e5482e8fd120be003409f4cab99563252690c5530ad916de3ab833e8b6716dc32585b29a1b34346f881ab1a4134360d681a71a193a2e33586b09ae719ec6b94e858712407262bc1e9206d310609d816e987f1fdc619c757067530c66188c41185e06a461f4c31986230cc0d58c56986306b40d38c309cf70c9c3154e718cee1a4a700c37b1c0139461be832107b51a562768695095201bc0348e509ccb0cac79b43d187be0f42728c5d508a91a5634a8ccb201538fe1378271194d3886492833a9997032c0638e208d2b13b434a8ccb1c7e244c06480c700da0d3446b83b111460e2c7764ccb89da01b433b86c10d22332c30d8f02999713b433b8ccb0d221b0413a861d0cee13b434886c10c363cf2665c67709da1a4436080690c36332a34ac4ed0d2a01b47708e3f9fe619e471ac90704c2228a34ac0cb018e1a54710c6770a79385e1318733027938361c587e71c0b0ee440fc785103d32ae1378caa9c0314740ca81d698d3319413b8c689bff01b40348dff1a3631b26ffc06d00d237ec632827318c537ee13c82811c7d376616483269b8f0ddc1ec4dbd8a6e1b12433c2450492219a6ddc51d0d5536866d08c4704f2365263dce7b04f231ea6c0c27504e23a326b9c06f00da181c2db4ccd84e233326b8c50708cd) (ReplayFast.packedGroup 6 0x2249765303840e0dba980c38906b54bfe05b80c3064d4a660c99298a5fb14f428a52ef81a24bba97dc2fb0602178297cc559234a17fc97bceff0bc14bd617d82a8a57715642be92bb25e701742bd485b8b8a216a978c0cd20714bbe05f8326a49b194c118924c9e7f07fc7d2470d80621c32667cccf1e0e09d479f52ed87d600da975c65b1b514ba6081813ea5cf0c8417143f587ea119a972c37b25c515e62ac8578a5c7147c6d252e18a4e2b0a3acc759067532c66588f2304ea3b7a96fc1c30d554b7602a92d8a5b717bc2f052d98ab21602279c76b0fde13cc1ad513f8cc244fa96bc30904cd4b560dc81bb02f14b4e544838514c14b461c483baa007400c80a52cf9f26378480a52cd8ab236242f2822f25814b2e93c8ac2a593063c28952ab8b1a0f42520d2ab14814b1e17e85b09b0300ec0394c9f993e31d46c08e748507091414152c5848a4052547ca8f071229c2961c0bd01760eba960c5e50c0a0aa295dc5590bca42e42be4f2d80ae438a768c20502ed327e95d8c9e8af315e42f04cb99e5a32e413a8eee995332a47688281192532a613b827919514afe18582669f4719ac7d150378cd640da520ca69071e29021aec389200a42941ae52bd8a6a4ae429e52bb84f609bc64352b9831e08540eb52b799663c9c13a8ee28317062c097821503a54ad628f8f9d006e04cc26c52b383ba076c10a8fa4a56308541045111871244441ae4bcb8cc22f2a517c389071628ba957c38906b14ab63458689028a05d264fcec71b02327a379c0670de54aae1c58389146d4aa63b2881aa54f043c0888656a50313b434851798cd64a0210dc21b22f14a5e94b8ec704f2327a952c51d0a21400680a8389200115e61c085590cca179425085790af60fac6dd8466a5470e2446252a19aea423292ed25d22f94a7e3f5851d08cd4a761308fe28af30e042bc861d05b515e62bc8d9c801708a4005529b812e076294cc4c10a2547a6341908d23d139961c28e64a52f09dc1408c8693cf275c1c789e6a21709844ea4fd58702156414f85e11faa4a5c0ca851d221643941b852978ab20a7c2f085e50942119c1f58d98a4db0e2c9365145a28a3a2a94ac09705bd3f563328fd5053e15642f285e1094202242338029053e0e04949839d06e2063430280d2873b0e6c1ce4fd58a3a3f52949c381012e0c7c16f529189461152923c4b5248d48061259200a51f065428b528d8c9a135a945c67115994a2605e80bb07614a1e17f83b0a50b0e2c1dc4a91896a2a42941c75f22fd491e9238806a50319cc528527f903e1aca93ec3a524f7183c3615279896a2ab290fc3a5243e0db293bc51f09b149ce195920b09c249cc26c527587060d22939c11f1ffd3886710856ea4d71974935514d8cd64532938c4e3136549be18782c0a4db149c7c6908b0fcd49ae1258632a44b181c42f86251baa188a869cffb21a533f63378cfc8f5b1fdc91246938cf2172c34944cd8f5a1332934d12f24a614da933c24b24c549962ea9216a4c709244cd52618c6213e292fd10d24bb400c8df525b826a13ac26c52598ce21ad292bcde106794956130858ea4a73ff4253912ea4a3127c29b4c8d8a463234897524f8cee402a8b8c3ff207e45c42ba4d0186163402926c57b249701741284fa38d0a3e8c359511b8cb6446a924c7350f21491e7fd84f8a42f13b490b52459876490e02b81daa48310142bd523f9ef6145a6eec3731bba0dba624c16b189148f61888e0ca47702fc29e52398fc22064358520f82f6483a91bc60d095e188a91ac32b1ffd15fe2ab857ea467148c3624fe59fca1a12869c4b509f130ee0eb90d303b5205e30685368c6730ec3af833b0c7218cc40b4f8d896a3e32046c24501193e5e195866f068d3e4e18883b8804702140118e5a9cdb3e4c73685451f2d48c6914836ca45f386c0bb522d8cd647a222ec1dd01161172915c49f0942470a848c66f13b53dee24f853c9ef3285c2938a0e9eef196c8484e5b86de0dc404392289caf395c7bc85471cb5395e2a185411cad396672c8f770a8a3dea914c335066e00da913c0850106076a731c0811cc54896342866f14713ffe3308ffea33f467c90d5223873e0f5a910c3830d8930ee4008c3aa43f0c1c361521d8bb2195a90dc39f0d8948663358c70a42f0d3434b51fb8a3e47ea90ac51f026a13a426f5213843e0f628c0c4b30c7e4602702ce050d654846122833aa303460426e50678482419a8fdc4eb23f5483e10581d6a41b09148df520b8cde466a904c7e1240f1dfc1df5205841e06d68fa81b4a4070ae419f5201a11a30ce7d487f70c7a30ca710c6331c4147fe2f48808a3fb20047cf51fb826a137a8fcc11f23ef13ac6db51f58cc21c8c3938fed0d4618e419e51f3924a1f6a8f6c5eb23d947c62938abea3df0bf431251ed8496370a6b6c64f1ad93a9632d8ea514b947ae32d8816a3d319b456751e78ca60db2847d08f0d09479608f88b2a3c713a426c51e1841e0ad28efc51b0972017402c84dc9adb149c3db881b1abe40740bd8d6c9b8719846e151dd86223ed236cc6d90d05476e1878626a3b30e2c732482b8bd61f823ebc82b0fad475e3e08796a3ab41242dc4cfd86561fbc67e51d387fe36d28e8c20f22c9473e2ea8696a39b17a43f051cb8cc202328e4c5eb049641f62a9866d20f9471e19586750c81))))) (q (q (q (ReplayFast.packedGroup 6 0x150c1f288d711461d7480f890c8ebb1af441d88b31fde06ba2b5c32b11450f962a184b90a36144c0bd8ddb07ca0cb42048873120244d42f491f487cb495c19e88730eba1c9489a40c98ffa19dc34a93390c9a332c064851d0a2605ec6b288a30ad6150c1f288d7122623143f4876b0efe4b42064c3e50ad6138403580691f7a05c41f28fbd0ffa19dc34a93390ad6150c66584e10c86193406480c7017201ac03480250032009c09d81771bb6146c3458513033e102412b8cc5064e37fa3fec3e511ae0f9444a8fbd0ad62434270806b00d2221441d87fd02e2083c489811f1153459445148958ad6243432686bd89c2219c830458f8c9e19340ca8d6506f61af22c0c51d032a0dec624456b87ca15ac46b80c9018e01bc036890d0cee19e41d888a3120e244c1c584ed1e923da4775868b0b163df22b5c3e511ae22bc334864b0c9a221434287f70eae1e9c2c793390cf622a434d919b1146241c8df8895048223ac81f83fb0ad6160448048a98b1e2214334868510021e143fb87570cfe0f94454832b237e31c4120811f069e01b4035806902de082c1df830f193d163e1f2858f0a3614747de867f004a006409d88d08b1f221433483e50b1e228c1958c71023e082c33f88d180d601a48c8458f915e22141f2858e90e720ec6b288c48b1f19a434288010f0a0efc3ff87c90a9e03a402f83bb05d607cc242864d0a461fdc390876b0b1e1f2c36f851302f601a44398fbd10761d0c89a804108ea01cc576919a90e719a434288010f0a0eec1c18523223e19a434288010f0a0eec3fb87570c9a148c6b292a310e5163e3a5858e916b193c32685130d520dba439c6430c9a359428e88d1258a3ecc43948af87ca19a434287ff0f9219fc0358069110a228c1958c71023e152c105919090bb235c1c588a2909f06541bd836e904311642ef43e5909e221489284e120c2208448980cb018e14f41f2867f20a2241c451832b10ba047c19e87551f4217349a1485d8c9a006405c8867208a19a4036806b00d2009c26c84db02ea05c4354840907a6240412b82e30bd232a4900885c90cf147c657484f90420f9489289130cfe19f4037806d206e17bc8d448238a9212a45d9482187ca221489287fd10421ae4334867b0d0a1ffc3e487f70fa215242548823187e2ecc31185d310cd208e25488b50c462ecc2e9884f218e22ba410d125110a1ff4334867b0d0a1fd488f838311461d84195834704c2241a3fec67b20a2241a3efc61d08a10f9644291251fe20f948de463b824a22ca2c8c51f026a478a2c7c821220a359441143e58cf619a4326890711460cac82886850fee1ff43fa87570f4e1f7c3b0889511d6228c48381f10a4638d42e0834707061b1c2f785910b1e123c31d83e50996105c7e992e8912b13a444a91e509b54146334864b00de01a42709061112a114c2dd8d99120209242a99050912b0fec204889512014cee196835aa37b3fc40f88523110a449499c8913237a231419684ef0cd2193499d868518e21fdc08192e926921dac3849041030a1fa4451533b818e009427090610a3636dc99e8512a37b4ce42918885224a19a43268d651076228c1959349116631c43ae90610a861c9428d91bd035d3fc689288851fe2228c48993390a4619a4326832b26761a141a487f7071e1d5c4628d65107622cc9a4c125023e23ac9a3c4e91b6d4cee48993390cb613848308ddb081224042e185e922713fc644291250cd219ec4518907065638d42e08ff106954ab61988346a04f16348135125a6764ab44864daf86fe36ea625c0df22491be617c85490a96121c07381e50df21f2c39786df04260694092813b189643246d7534582f61fa29a1c66900de01b435885ef0b6619f2956c4ed25594ce6489852711f54ab60638069004a006490b834d22a64ce4956533b921a1a5433b8ccb0c861934489852711f6146c99d8512a68313a476f533f8812366299ec135033d4cee063802510f21aac1bf819ea11f138c8475339843a04ea99bc331070a0d1a99ac241050e0b6a999c3210c492f061bc8bc0a66314042ef532f98aa0a7c8f345c98812172294cc5ab257d354e2418d52a51f1474947525b8a3e496a04fc207013d41c61bc90709c9703b472544ab81b212aa903c51d2531376e28d8ddaa31319848c4505b8cc2416a844c65b211137c60318df08fdb078c97443999aa63f443f68015000a0e62901c07d18ad3d7690182bd8d3e0af47ae9206a4071f84368877f1fda480c1df482b8cba20aa996c31f0632034a995c6770d820c3489746198cf61864361532990be181c3b385c51baa1892993d2250ecd4c960929010a64703ec83c53219fde404265accb50d0533063068cc0a63f0c04786531d87460e84069522386ee488a92bd25725a1209e107854a902b2054413531b8a4e1f9a8a8c09722a13eae2f08fab0b714c6604280890a2d4c5e3058628a62b1934327811c80470dec06080c30762008a2adc0eb1f59101e2ad84070af54a2e335928aa62716a432b52d3840e0eba784c55d049a15f275bd2d3154d064601b81911cb5334675b8cd104e23c226eec1f91bb945a61c4916920294c4630292fb0c4d4c061969300a59f0914967530f8b9246942ab840f21724c362ff85e0a6170ab479753098bda1b42983c2871e5d4b6e14392daa60b02140438372a5db) (ReplayFast.packedGroup 6 0x2c1c1e490bd17f22f540f780e10de52c8633186671637244427188ee9247190c0fd82231246034429e83a124f5248e0fd822318124c0c081855501a611fc253849f1642248c0f7813f0e223f443cc8ca5083a219c5fe8c171836354c2c38aff08863062491cbf517e611a45f7846d0e162c6a1cbd3030206303c5be81fb072e30242aa892325d207bc5f88c130446351c5904c1383f602fc07c853d0d7e189a491d0551fa21b9449180d501e6360457d492383f630240819303072e248c1114c098d4a191c06293190a6d248e0fd80d30aaa11fc253849f1816248c5f88b218796189a491cc090102304c08180630d4a190c323838303de0be4361905f1cc614d406e80e915f6145c5908bc900ea0c84491439783f6190c06180bd01a20b94111853d076a4c743568bf10d8607bc185813f175e1c3c1a18779072d4c0e33388eb1076049444252ad8cce2a2c4fb812512c127ae33389eb12b2049453552a38abe178292ac67524a949867109233a1861892141c7370505467e0fd81f5233d48662af86110bc146b61c28f9b07720a1c8d65201812e0b8a8fac69d1f690f9e22c83e68087199c1c08042a3cb092c6194da79b6a369a810c5b92042412a14dc29b1fb5478e1248c32a3af181c2e293290c4546f6253931ea3530e3c33785c11da63f0c846519b894e127c1f3519184024c0a8b3c67b0c2216c2769c26125593a5633290ce99573a546558c809d2b3b4c13a82711d293b4e740827b1da5314e030806300ce314a8b2c6670a361aaa745c5271d1536a628f8da88ab7012c2ad498b935209244c5515580b6135a6f6c38f06620d62684c55f26192a965528ded1a11453602990e2a267043408885129e4f147c26e4e8d8bfe0f9a681c6a70d4a075a552c1ad1a11299e0d681a71a0528fe5528a67071e28fa6c6c67504c24cda3b4cf9b070a1da26c3cd7f1d463c9c1378ee29aff35fc13e82731d8d35fe74682771ce935f62938fa11ff64984358481fa63a1b1215ac81f056935be6b78cea9a3b347466f4d7799e235f40d48d8c9adf361c0d48d769a3b35bc0d48d7e9a1334740d38d089bdb06ac6f6512b848a091c5115125a24a277c12289a2a24b09241238988a1f309d469c50cd8072024a309c55921990a8e30982a30bc1433697d90faa10f0dfc0ec50579eb60aa2828c49f1a0d40de0f18c4aa04f08d42ce8266a03f13bc0d0501d9eb63f9a1e1c3c30d553fc62cb86569fdf0cc41ad4fbd80fe01f46824def8aee37ba72cc04f0af6095a72bce571cb1171e2ab85c70af93e1e11a830320912b6e55a84e315b53da624e83f108453c1e8eb85f69d77124c2fe4e99a0aa4ba2710c30b04d530ce619862f1c4130ce61986829c6b19b48994dff80ba440c12c4def80ba09626f2c67725011f963f290049bbf127c2334db98abe16c26d4cf9d09ad33f68aa86030bbd332e2328510995f0df4866474386621d0c1c2871f20d20d6a638c05d25d9313e3398def0fcd31260fa808501f6415a580c1f5033d2bb68108268922700ec08281a701be241e58081849203108c01a826891a307c497448af891e3292454c4831949225607b8069040e43e2439c0870606034a433c48910bb0f8c20b4825820a07840c2423d855208f42ef47fd8226443a380c03b0e011fce0f4813e8f8f0f1435546f981e21254822802108cd1a562ac85e08ad71804312454f8c0217821fec51b210d0f9610583cb2466152a108c51d0fd5049e06f87f300760ff202fc54f07ca1384442805f023e15ac48941238abe315202fc3e50a9e221434a891309c2235c69188010f0a2094037806d00d601a402f84e911d6459c09181270df214ac294885d07763e8c1dc821105da38bc82f905d0dc601cc6278f3518a51be669187f51f424434451469581920f942a78885104a244c27080cb018e14f4034805f004a00641da87c709d21a5447588fb1a4640dc8a687f70ffe1e9c3e4903f07f61be23e3c9130196031c29e93390d2b19ac34c84e109d223ac3e387fd1a46459c3fb93490ed620ec34a851d043a44aa3fec06f00da12cc32885b5120e196c451868519fa1fdc2a987a71bbe24023e3c5bb0cb636a42f485d312011a560bd88a30fd2459c9a488728a9f243427683e58d2a244c3e383e50196031c29e88850ffa4ce46db88eb1a4620043c287ff0f921fdc3d3806f00d601a40b8820b0a9e459c2549349089e20ec1fd821d0992235c25992d110e51ff6037806d00d63e1c7838de51b7240dc8a690270922107408181ef0f2a3f4409f47c792261a54335865b0d320f94037806b00d241846db933902e2082c3e38409120217a48049139095216ec22a47c788a6113c2dd84a90d061f1c2a6469581921ff21f2c91307ca047c064888511d646ac3fe43e581920f9499c8695110a24344518867023e407474c881890cf228c335811f018e01bc036802507060e3c42e88c506ee04d40d088b306de1d543af86531f42200474586830bde170475d48218bde20821f2c0cb018e14f41f286950972047c442890d10ce20ec43986bd065a4862433c4b9110a146c289811f018e00940d2819f0eba235c10788a88ebb199c43c43e5823e032444283e50eba24342b5c66b0ad631c23aed01f0eba228a3fecff312191d7625c88d722ca083c433883a87cb12e406580c70a7a146c289817b023e)) (q (ReplayFast.packedGroup 6 0x38cc13c8c6298cb09fc1398c6486cb195c1b285e498df14ec71a80d2989b36846378c4d04ea366a637cd6f04ee3112619ccab190a30cc6378cab190a30cc6394a7b94f6294c1c28a98990b32ac13e827f04e63212637c27718dd43562f682c48ddf4bec30286248dd3041c37686e90dde4154389872f208643540c151138a024142877c4250af53fe6429900e905f214c4174e738112021c042837106ea1aa432a8516905f021c684882e9aef3e7c7fc8f9a9a27344c6bb4d539aa6194c5a64cf98cb648225e6c083010e2f32417ccf9105d0ad615a910c9143022404380851142146271ac0c50182022404292fc9adf09e41408d949aa70ddc9824d198c9e194c2d74d0d812211f265fc32d24ad30ce13c828104fe39ca417c853105d302e2c58cbe97f306ac68c4bf19a1a35ba494c0c301822fc2417c82f12512fc600383a8905f20bc805492f99ba15a467449299252021c2df8d09125d2d3604480870bc92c8682e841e95c7021c0428ae295d3021c042912095c70ddc1b84805900a43bc66145b78b8609242db908c9447170c8f149eb8ab200cc14f833718aa02747ed84a1033a119a491c29f06f241c4477c2e10f1b03bc822432f871249fc9684121865e048419e46bd8cca4c3232cc30d0bc1182e1ff8a0a88bb1924353808701064c1416f8006854708b494c412d8c161174270811f025a0a8c5f48a23098e1962305c6630c8e4c0c35e890c8547182c3c686630cce0a8c1cbd11314050a8e151864519f90a8e305845d0c8619243538667072e0a8c0fd81f503f20854362836f17e227ac27192bd25422aba1cbd1e50c16059c096842f08760e5c38487111fa21cd43cc86e511de040c4918af9098e397c0d28b20924700ec03980ab01c22f246528bc691df2b9c5a7803b0fe703840394397a3ca10ec217860b02ce04b43228667072e2b8c5738b4f164223bc13a821b169a0c2c18185e0854747943058167054600ec5e880730dbe413c3f9842915d11fce01d8bd100e61b7c827878f025a1fcc1cb8b55090610742c292c70c4d0e5e305820b0cc623446a9834f043a08841e4839712462fe23f9c12d0c16302c5ab886702063e143f98c17183e2dbc609c50d1f7d2ba6096845d0cca198c3338ae318662ab2571c60b0cc6131c5a98d5318262fba32cc6650cc6199c5568aa9257a17a471a85cd15550a8e5798b0301d20a8c571865908e62be232ccb03025a2b9c214865915f62bcc305811f0cca1a9c3338541160e3efc574892317e2088427192ad257a0c4457789b300ba2df612b8aff853a0b7a574c6a50d4e076c0c98afe85472c0c0968ae70c16138408f80ed0e560b94151842915f6120c9018ae9037244a4491854116f90a8e27086650c8a113c57c84c7257a2bbc02a8257006a0a8c21152c78c16198c1a78e2107924c7c9634bd181c603845e8531f8dbe413c6a98b4d04ea2d3a963cbc504ea2eaa8f2c60b02ce04b422e866316122d745eb803b01c201cc36f904f1aa62fec609c3c9069d1e3633183d3069d0c665cc8621171504b6305812d044205440a78af503ee01ac27086650cce304c5f1878d07f6131c2a08be7089e128c47792bd01a62e3418c82528f1b182c0a8814f15ea00ec6098be301c601cc36f878f03ee01ac22e878c9827182c22e815117d2304c263843b17b9304e305812d043a2c8218cc6a706320f545e1830904ea2e9a590c45d0cca199c5f88c33140504b63058151029e2bd422e8be903ee199459080fb0876088c5ee84c7257a04b45c680d701c2094c58b82d517852c863058151029e2bd401d81f700d611745f180e300e61b7c3c7878d098e04b411180ed08e62c5a3c6cbe30c8a304c5ef886717c22c842a08be7093e14f498886011e1a189a096c1a50c1605440a78af500761174270870100e6005408286e10dca2d943c687350f624b54200812d09ca2c5c2f491e50d9d30ce55492bd18653f3e24f84a70bbd2b863378f6f237d288e0ba8bdd08862fa23d1ca23048e2662305c60b258e198c889460ba58e11743d18bf10c16092461947a3823e4b1c263845d0d4a1994353866303ba022c2718ac9049217a42ba8fcf0a8e2b822bac5e908fa1e8c2ba4c338bd230ca986c2d504a518f631e833aa58f199c52186671406198c3338aad08ba19bc34187f70eae46fc95ec6650cce2aa41248a028f5f1e3c3d7498f848e263a93dd10304ad487e783841ca1e343c443350f38bd6479285ec4e117062dfc2a18547183d398e212842f18092bfe571846d15fe127c10d86a70d4a076c321864920f6143490f92b29aa707bc9744c1b8aa640ba609cbe908522f725f9c0e321912fc63318bf08c1719943058a108cb300bc32c4bf1942a198c3338aad024a25da488c66f196923de830890c8b27047c35286a70cc6199c913859311ed1966332866700361042305c12512e51176331866708ba131c5f8445d982616ec270811f0d4a1994353866309c628544888ac9121a04942df8977159a4c9c568845d17e642d4311862b0c124af45fe8b8325724b8460f445d8cc62434488932715a21a643228643095212bc22e82150c16086c963862488bb19943318ac90bd21a94353865908b9304e331866717e32fc45564c0f896218aa5fec6a50d4e43ca305c60b26452fce85a86230c12086a5f8c6650cce170c5544b7d82ea) (q (ReplayFast.packedGroup 6 0x2c7e0b6844b0c462c7c5f1854517cd2c7e6a3820718112c4e2ff8622961b12945864b0f8cca4402586d2990b5600d4211490782b22bd20a0c1e302811d3e2398bdc8e0f040c369438d8cc60c841a7866722421c1c3a78907059a0e34324831b06420aac5df8227166a2c340d281b9042a3f6c5b2810507522f6c14690a11c9d2c36383838d06460c6c93f801f2089241e0e28df68e9f2ddc06f838d0e0e0b345df822704fe2fa430e8bed0e9e1b7c790474f85e60aac39d828e8e0f0c843839257162d1c1e383838d09521a9c12082e100e2448415586cf08e611b43a7832124ad1d3e0d286650cce2f745f083eb08220a7c2ed805b0c462cd421f81ab02f22c045b247078d4e0e3412082e12242199c191831b06420aac383874f120e04ec00c805b161a035c3678dd10dbe2c3c78c8b130c422c7c0d4827f17092c7e13f8b7096272dfc0d48b6e961f035c03d8061161e2fd45bf8b1303ca06a45b785db221e308c60f82f909261f2a587c0d700f60184310861f161e11bc13f8c19170a30b45fd849503520be40f290e916e21f2c100849318552c3e03d8bef180e2dec0f282f903521f2c5b484932212300a586cb250c4209fc59449078cc60694367834f162d1d3e0ae8f8724111c1e353838d04820b84030912106460c841558907167e2c2c30f807b01ae1b3c6e88b47034a1b7c5868b2d0e0e2d0c2499129165607b43e582f90e9e2cda586c1a500f606a45958f19166e079417c87cb0e62124c59e910f1685241e331832306420aac1a78b170d9e06940d681ab16ee44a45b2438d961e0e3448382c91a922c343328667252e12a40388b1f08d22c8c630861d094211446848422961b2c3c1c689070592352458691210cce0c8c19082ab256e11cc36781a51a4e2ce40d5912916d12c4e60b8bfe961f241c16486451a1217847af861d0c3e2edc13c8c20920f0e3458680610d4e0c8c18d832105560b84589808700f6035c01c80730d9e1b7c0d289071732187c8ad870717422e4c5ce846f09262e5c24a8bb5169607c43e582f905ee2e445c381f900da3952483c38d16260c8415586cf034a2c343328667064611b42398b9717260fac208805b165e06ac8948b5e871b241c5878b2705aa0b345c4807f161a0c8c18d8da1034a06e40e28b5f165e0e3430e8c60871b00ec082806f0952020c0308623094a46f4039872b176a3c545ce86df03be2d2c5c88485209e1c4c3e58183071a04f26d0c90700de2c3c59382d5059a2e2403f8083161a01848908667063637dc597803b1b42007c63084a5237a4a643958b9d170e01cc0ef848505de41326d0c3232089241e58784a9164e2c3403883231b42187448384509bef014c09d490785aa020c332866700ae366c5cb84110e1600a40d281b9038a46f45af8b2f173a041401d84f503da241a6cdc0570cca199c6fb4b0f85aa0b343228b0e964f0b54166864501c62c3e5cc861f0bc12c3618d8321161a037c06b8b7321362c3a586cb0d1b361994333831b06422c9c5cc8bff21360b2402e8d4908212c9e58691210cce0aac593924d257a2dec58f86cf034a06b46938b38a57b0b246a492b78cca199c94bc05d082149363338b7317262c4c36781a5035a2cbc881c05b02752c9e58686650cce0b545c98057164e37de1f58410964f2c3416a8b9300ae0b345c4807f16e6018489086a50cca199c323831b172e12045938073000a00ec597813b037606945af8517002e440c20881e117220fa4926871d0dfa061417984f5174237dc5ce524d972a1e6486f85470b0a2e6c133843f24992c9e36f878f0a8e2e6c2139103172a10fc86f8b9f0b0a162c1338b86961b366c18d8321007e4a5c58682d5173201cc3738b2708d22e5a593c2d517320b34890831b0f3215145ce849f164e191495b85e10c3a2e7a593c4ef0a1a2c9c5af52b788ce3edc01a83dd172a34241338483083e4ab62c58b86964f0784333807312261b7c597871300a604ec0d28547030a2e6c083814d16952c36190831b1b364a5c89086a50d4e199c9568b2516260b246a48545164e318425384691646119c277850d161a07640f089131a4e2c2a956d12105564ab260bc46f182d4ab6956847317314ab633386cf034a06b46938473167d4a5e5b98b7f213611cc5874d9b8c42187c3228643252e16c43228d9b20521a9c7c382e0a52f187c322929704da178294bc61f0c8a188492682c90bc1456e310861f0cca1914321831b084a16bc881826722b649365cf8279170d440e3328667003e440a890c66306420d3c890831b00621994860924ca4ff4124904524da0922e34904c271174d37ee3318dfaa2431994860803106360c8489092090c3a10dc2e68267249a495e331834ea49b19945c68bed17be2e9c2c68a1304922b1a904c3210cca43043318d6f23ca0d3c5c68273174d47960188264967730340968b3aa3c712942115121864243e6331834f15e93a8e0b28af49c67050c08e4db984da3d7c1704da18c8a366e16685e09adf198c1a78be89a9300d40108d5a9a6717fc6dc4d1b9c5e37c4659c015082d32ae63a8ea31dc609c46594c75995609e41398c74995739d413f8c86987b430c7c38d0898733f6c0ff836c986b30f46558c3904ee30d2655c279050234ca61ecd4921f230f2642d297256d31a668d8c6918d931ce926825298c7) (ReplayFast.packedGroup 6 0x1d3a83cc30120f11fce3f98cdf16862dee5af8ce28fe700fc1ef84910b0a107c3cc86e716f61fcc6714b7b85fa18845bd8cf499e3037c0394b43882617bc31085b28aff15fc0f881e719ae336c0a9854119e115fe24882f300fe2d0c2bf8df18b1a430c66f457f80fe0bcc24880671d061bf43cc87cb0dbe15fa5a1c0671d061bf43cc87cb0dbe16142bfd0db0831106e179828e84bf37c420b4235815a0b941768c1719c5050612d8904815b050467780ad083633ac2408ced07e2121c67b85ff23c502b60a08cef0afe336c0568ce7040e202a056c14119de3a0c12f857f19b602b45a18cd6815b08d466f8065028233bc74180ad03be0bd482f906f0686098c00986d2815b05046778e83046a337c03e80ad19b207f40ff8cd71b42339a813d0c91d0f10a4674457f828233bc741823519be077c0fb81f503f215fc66b4e8381c6039c741425f8b0a106c675825f185e10ac674841b19d63da40a0874e84bf097c7434f199d5a33b212fc23504be337a743c41b19d608d466f8e8719d210a47294e87846a337c03281df21921b7c130904f0f9601f40068cd9027a07f466b4e5384f233d25dbc0730012107a20dc14119de106c66b81f719b62d0e102880b8a8a33ca2bfcce719b2394c17a83431d0d106e0a08cef0afe336c24180e7073230bc20d8b428aff05046778483046a15fc66f441b828233bc241823519be106c66d857f96d207d40fc8c2f19b2339c071880a883715fc0a0cf19185e2da466d841b0e22426c66b823519be05045db9026a1373c64821caa5185d106e3cc904319ea3c64617823519be10c421e8ceb19d2162c20d50439e321124617503d84ea337a78cc23519be40f467a82751e3140f611a827919bd409e1a18ce69eb3176c6764f2181ca0384741ccdb16d230ba5dbc1df040607fc66b8e53027d08d611a8cd7154a2eda11acbb716d2336c11a8435086224be678857f8a8e33ba11ac0cd20922edc5b48cdb1f0e338403f822d19ba09ac2c281df19d608d42ce8cf504fa338c30f8cef01ce120c20e8d1b0f2a0bc47e88ce7027e07fc729423599d6033482480bb176e2da466d8f8719c201fc116823904d616140ef8cf7046a12441798ce71e4233d42d7867b1a361074073879519de3f4421e813f125e15fc7298e8315953c865b48cdb089233bc0738d1a9e3318846714eb7892233da5dbc0cd04d62edc67a80cd209208b466e8ce51d6e172c1a74eb7985e339413d8ce307a60f1c75b8cda8f7f1efc3ca4e838d5e3a0a75bcbb719ea30bc06f8ce703be033403090d91f0e09ac66e8ce10b4616746758cf709223a3e60186e31e413a1e03e86d2976f2edc6174e83840233ca727c61f19c52ede5db827f045a33725dbc0cd209108d611a8bb719d508d611a8ce119ee0bcc018802d0b0a124420e8e4f1c52335a727c7951fa22da466d81e31be204fc07280e71ca6338c67781ff1a9312bc8734b7f85e633dc1738ce316fe3522714c2030289385e70b8ce3205209fc66e4e1785ce37ee7c38ce0860716141818ce105fa338c1858cf700c60b947ac87c10bf6034406686ad0d5e374629e8cf29b630c0c670807f05fa338c1858cf700c60b940748487108d36860f780630686003c82f86d320de004c131400f801a003c70b4d6f84c61ccc8214b7f8b3a33d405f80bb017a02dc6b78c2f182e2dfa6b7c59d04fe33d26a4c0fd19de352407a8c2f04e2337c05e8da119d635bc1334da181f2336c07a8c2f01fa33bc06a83989adf00d405f84229a9312042418c3999da3da46754c2d890e33ba611c207223130868158cdc983f188467a4c19886233ba60bc06901ea034a603c1e505d61f2a601c07f05e2417a5ffc49b22310fb61f68e2897eb110c7564bef8c3a33da5f6c2e505ce0ba41768ce119be409c67b4be181e609ec6174bbf890e33da5dbc43708622c343114b9799ba2dfe13e8ce296f709e413f8cdf16e3436466e474585e61d125b7cce11c0633625b4c16719c92d7e13b827519ea30bc5af844919dd2d7e13a8c2f168f33940b6816719e2151c66d4b4399e205b46724b3f8c3633d259eccd716732cac6724b2d84f63372595c15119b6078470d8cd8954b055467245998b3240f2546cf931bc24842543c5470a8238ea52fc4e3151921b6552886c947f28fc543838514bd2ca652e8aa3070a2a12593cb27147a0e3c5324b2787160e245194a35947e0e2c1c48a349483290475b4b259f3e2972591c37918712c7e28e92c88e9f1d3c6d8846f19dd1d3e239846919d90e361c68e8305d63a1a1c6c2e705e23a3a0abc035047246dc2084047871a011c0ab8aeb0e9e05740b58ae5025a2c123a7c38d15ea055e023866306420d3c5bb815702d237ea0abc3210cc60d3c0ab86ed825a2cd2255cb9b025a2cba0abc04702c2056c5bb4047871a198c190834f21f2011c0b18dfb02ae151c5f141578cc60d3c33286450c86188430f84311ade2fb45ef85af21fd011e190838d21f2198c1a782ab166a011c58b84ab0dda41740ab86210c3e10f46b78bed17ba10c45ef86cb87be387a0abc3210cc60d3c0238b17071a43e45f18663069e151c6fd84410e9d011e1908663069e2cd41c690f900d20c8c16682d5177e2e3403f8227025a011c6fd8157088e10d42208b51163e2f8c5ef8bdd00c6078c0818bdb01ce120c1ef82f10d95)))) (q (q (ReplayFast.packedGroup 6 0x9e413a8cf519c6166c86d8cf68527002c66b8025005602b414940ab806602ac21142939baa03f467390e70686337a055c00b19ae02cc080847f0946127424b8cf319da33bc0f880811d0638ba001c003094633cc0058cd708fe07c424b8cef1d060404059849d19da0204369400385263f443728599185e02ac66f800319c63c8486482810bf5000e01880ad00060bf41c940ab8b3230bc1498fd10dca09d41898ce30156000a2cccb69086210d44978cda862709e48138cf48527002c66b829319ce0c4c05881e30006336c6718b69185e40f418485988627002c66b810102790a4e0058cd7020207bc09e40038016335c03180b3020200cc001830105fa0bfc17d8cf719be339c67081ef00fe0a4c82f8e8319de10bc67a8589120a096c3878312856f1ccc48240038016335c0598101004a00ac05680d3182e035407c8c2f19b6078c09e86d31fa2000c15b45998016335c0188b0b03e2078c0f48cf319b6336437881190b4e099a1c9d0db19ee16ac1334293a0de4524482428d8e361de485f822906860a3418883928017002c1498cf70602338c1858cdf04ea410a149c5990016044c66c807d022e04540598b0b0b42338c17e8cdf052617f45528c2f04f233d435d859f19d51aee66f8065092242dc7418b4319dd17f6149800b0b42338c17e8cdf00ca044c66c859900fa02cc2fe90b7154a339461780df16410a4e0898cd90016168467182ff19ce0bec670835505fa337c11480b3052516865af8cdf154a30bc0188115022e2c2c1408cf504d216847f845fb9d0e33d22ccc00b01a2044c66c8025005607840f58cdb19ce2da478a8309185e40f4671445f8b0a3da2005c02b004a02b422f80d301aa002c6738cc319be01940898cd900fa02cc5db8cf50b3233ac214842f086e33a46778c2f007e09d46728ce3078e3c549448cdb03c233c488c86df19e61f2c35f8bbe8b3300ac01280ad08be034c06a800b19ce330c66f80650226336403e80b30b3233dc2c68b5f0922338c78a8cdb03c2339484183c70f8217ec94445998056330c66f845f176e33d42cc8ce10c3a186c2ed8ce319de33b413a8bf5185d16660198113022a045c22f802b004a02b40698b0b1986337c5db8cf50b321efc06a800b19ce019466c807d01660a1c35d865716721afc67981ed0dfa1e6c40685d719d92ce605690808d771aec840445f88be330c66f8e8319de2d7c67190430b5b09e460f445f967211fc6618cdf00ca044c66c807d0166420c37e87c10f3616b467b845f093a30e222fc11319b201f4059847f1986337c03286fd0f3616b46768cf708fe01f405980650dfa1e6c84187c108be13d467984a3187333ac2c685f688bf11fc22f83e307c233ac674842b0852394c61745ad88fe129425384a119d633cc4068cec8017330c66f80650226336403e80b303d616b437b800b08fe129425384a10dfa33ac6798ced0f36203627a880c801716b46618cdf022e04540158b0b001616645db8cf48527418c1494bb7815a09dc13c8ce3182e30ba005c5ad0dee044c66c8cc319be00cc3df800b187233b2005c0330b5a2edc8f18ceb0dee044c66c807d016607ac6618cdf00ca045408b87bf0dfa1e6c1f18065015a2c2c22f84ef1ba2195c2ec800a9ba31ae429f4bb78b5a1bdc0898cd900fa02cc0f58cc319be019401987bf0dfa1e6c6798dd119da13d422f83e3176d374666c8c3980ca176c005c00b19c11efe3df8cf3091e2ede8f18cea8f7f02b4300853c8def009401580ad01aa3a0c069849b19dd16b60898cd91986337c012802b015a33dc2d680d51d06034c6778497093212546758cf319da13d479c87bf0ded16b667b85ad0226336403e80b303d6330c66f80650bfa420c3e08bb719e630e42c6858919d633d47b4842f19da10a47558cee98731abc0598eba976f17f401982d919d633946618cdf0b1a01940898cd900fa02cc0f5905f0dc641740aa8bb7185d17f6248848d187116b667b8cc319be019408980ad0b5a19ec2fe847f092637422fec58519ee33640f5807d0166420c3e085fd0d5e33cc8cd80ad0a7916b608b81151616157c32b45a78b4e16b432b40b385ca00c482480b2998700c4824471d998633b22d2c5a5262502ce66f82f519ce493417b8cf70166308c67940b399be0bbc67082f719ee176c67682f519ce3f9c1b48cd906a20ba467180ad00560b949268c17185e009478a8cdb0166040427a8cc30e2e1c74371879b08be00246784fe799be0ba467180ad00560b9492682f519ce009406982ef19c200c47f3831f0751493666f82f519ce0b94056924d07660bdc67b84a119da129467583e3094e33cc1778ce105ea339c059810106a20da466c84f519861c743cd845ea49b0bdc30a8cf6a43b1aec90e515b8d82448632585dea23301842428e8320be1b8c86450ff8a8a336a2fdc6ad0bf535be17b858d1add436e2438491091a33bc6758ced01121fc2850ce8300e5426e24382f920bd37c667381ef19ae0794590c15119b51f7e6748ceb07be120c03380891d0602b424f87df19ee426c66d8df100d203d460b90e721d20bfc66f8ce119ce16340f28b21180537c604487df19ee33ac6748c2f214216146f850a189063a0c1e8509b99d6120c6748e83015a2da407c8c2f21ce4aac66f47df893e12a40568301182e1f7a3a7c5851ed2) (ReplayFast.packedGroup 6 0xf7c20f879704b608d466f82b701ee20bc03480ad16be338c5528cd70686339c17f84af01a50ade07b801119ea01a4056890504ee338467184af21d108d611a8263802233d486190b1172d08d60328ceb092200445a38cef087a33a41ef841f20ba019c2f78b6919b6000c05685b3046a051466b90291f0e40ac0f18ce319c2339c7908c02846b17bc0088065046a16ca12fc2ed20bd08d60088cf5168e33bc07b882f015a35245cb40658bde019424b80110c4501960088cf5105e01a4001806519c609dc13e8cdf19ba013c116803707d20fcc72c4065802233d4417823516d2336c03480ad01ea43a460b90e719c20bfc66f807f04522a94673806519ae0794218834319de098c741906f21350046008843719d5004615b8ce317da2a9466b844919de2da466d8e830906078c12f80111a350ade221844919de2da466d84370a8a2fd467987df19d90a4e2508301182d097e0f1825e851b2da466d8265894e202a0c4c4a308460fa41f88f18828342c4059cb5f19bd02ae185859d117500ae07e9078801730bc005802b1c9d002e05580ad00160c0487d40ab811220bc6768cf5091210bc675402b80da40f2005cc2f19c609d466f8c2f0016003e86c8b2c80170c2c81e40038066000c67580ab19b2002c23f848f091233cc15b8cec80170a4c67b826519be003c67980250056002c66d8b69237a1684617400b82820a4c67b8189001e33cc146800b19ae02cc08081e31c5d0a4e1328cdf0166000c675858d1e0e3cd20a0c26519be000c675800b19ae02cc0a0830319ee16346d082fd19cd0506068826519be003c679800319d6002c66b8101014e3a0c7908cef19c60a4c18082fb027a33dc670870f0b1a0502181c26519be002c66b80b302020c341838ce719c207bc1a190f485fb0bfc5bd42659986099417e8ce31e42002c66b830919ce07bc181452d893e304a189c49f056f1434233428d804a00ac05680d51d06034c24c8cee801f00c40078cdf2096339c0078cdf23ca338c790800b19ae07c4018826906064122007c00b19ae003c1a1831319cd003e5af8ce3000633ac1468cf70b1a0adc0058cd703e202cc080852d001e1b4a189cb5f19c6000c675828d19ee163415b80ab19b2002c66b80b30202009401580ad19ca0f1c7018ce100fe0c4c06a8e8301a612bc677431383e238ba15bc00b19ae040417d82ff19c2339c1a182b71f050a365af8ce30016335c0f880b302020c0437b8e2f031301fc0408f5919c102ae055859519ee002c66b807d000633ac0598025005602b418086f70312034c07e8cef0906315a0c4c59519ee002c66b81e900fa000c6758063016611fc25086fd19da1e6442e40ab8b2a33dc0058cd703d201f40018ceb00c602cc6718f210a7e1bf43cc80ab0942217467640ab99c63c840058cd703d202cc03e80630a7e1bf43e180ab19be0a341a18ce70312165467b817b00660074012802b015a308c67985970626002c66b81e900661ab429784ef09ea119c67645978016335c2ca8cf719c6062414680ab19be0d0c6738c2319e63c840f480b300fa018c29f86fd0f8642dc82081010b2e1ab429784f51eb1165e05683b30bb60d4438e453f8016335c0558cdf051a0d0c6738ce30312165467b817b000633ac019801d004a00ac056848f091233cc67686bf0bb60c4e1d9922921010a3667181891e4202ac66f8313000633ac012802b015a11fc24180d319de03dc2d641899e42165467b80ab19be002c66b81e9000633ac08080ad01a20c341838ce719c20d0c1aa828d0626062424784ef19e6185c29f45958156337c5bd8595000633ac0558cdf0016335c17d82ff19c2339c11483431add16560018ceb0156337c2c6800b19ae0404012802b015a165406a8e831e4214b40698cef19c60d0c24c849519ce33946798ced078e452c40245958156337c5bd800b19ae02ac66f859519ca0d0c673800319d612440f480b300fa018c84187c10b1a02b4792459580061654675452d800633ac0058cd70202009401580ad01aa3a0c0698cef09321254679852d19d902ae0558265806209a2055c0312096339c0558cf50b2e1674132459589220c4e0058cd700fa07a408080b30da509960018ceb19ee12440058cd703d201f403180b3020200cc01891e519c63c848248f87216e0344670904106aa06242778e908157002c001817b0b7602ac1858cc281574c5468c85af0ca20472001c59f185e000c0058cd7004a00ac1328cdf0686339c05581f103c633cc66d84a31e2a1682055c00b19ae000c1328cdf19ca0d0c673859f185e0c4c055858500c602cc019801d004a00ac0568b0b0b4e17ec67187f1078e33bc1d883a91d061ab433d922904f233d42ca859b0cae33dc08d8cd900fa1bea2fdc59f0b5b09d461745a785fe168613a8ce284cb167c61780ab0062168c1328cf50502338a2cfc0ab0b0a000c0058cd700622da466d81e30b42167c67345a18156009401580ad084210dc03b8cf501a60bfc1848ce3072709dc66f431386260e4c6734313862630bc05880ab0b0a000c0058cd70062167e1a18cdf209236c460c4393862630bc23f8025005602b403b80d3061a33dc2188c2c862711fc055802b006202b418980bd072633d4140827919c6439c66f43938b46166c66f8cf704ea121c67185ad19dd0c4e056904919be)) (q (ReplayFast.packedGroup 6 0x3cc41f4609892a119a2fec1050e0117ee0ec805303ad076e02c805503b515b636886350ad916be1bc829f13d63f548ca45ad86fa45922d5c053222d169e5178a388b4717b42f489c68b4317b44e4459f8bca16662508d068b2f06547008f1d210d0e4e1248393067d16562e5932685c30a7c1bc82e08aff19847da45718ae215fc63185950a8a31ea2cace7f04f231fa2bfcc6504fe09cc6498545191d15c62b88e3d1d72151475a45718ae215fc1388e490a8a3c2a2bfcc6d0a8a334a2b8cccd1e0914fe50c8993218e286a297c5ff0245125e190862a884718145e7441987fe41921f9c6351f510fb61c081d6872724942b843038112127c78042fd8402494217bd2bf0bc10bbe19083d4815701b405542e98812136c3288d988597192c6b142b788ca177a146cfcb241908a61bd822884fb0a9c202877684cb3e1c7db85b284c71734999425f87163e4a114cd65251e46447bd4189840e14f20a0c29f0bc902ce1bd82be815b1a6c32f924680230c34788400f9fd20c9a005c0e504bd00261bf83d8800b015c97640038016337c0018cd7000a003c004902919ba2dfc6fd40098016337c0088c2f001200140078ce301fe0bb467b8e17167d002e0058ce4801b0d3c34781708017001417a8ce705d2338c1e382f719ee003c05e80ad0c020ec2004c00f01f2338c00282eb19ce0ba466f8be1184100160058ce3002230bc13a8cdf0016338c0028011185e0024596400b800a002c675800f017e02f405b80ad01fa436c6778cf7090200346768cdf07e22edc6638cf4801b002c6758485090e33cc67b85ab0311002e00884830922123c6778cf7001633ca004c22d001e02f40088c2f04ce0024671828119ea34a42ce8eb719d5002600780bd015a03f486d8cef19ee120c2d58cea800b00340028cdf0006335c00780d5017a0044617826b2056337413d827f19c633d407e80f90b4633bc66d839919d50016006800319ae003c06a80bf017a02dc0088c2f00c209d45db8ce319ea339407e80f9078e33bc66d81e302821f2c82f86df20ba43240598ce9001200143698261083210a4675414180fe01f45b740b3801e03540088073185d00360018cd7001e03540088c2f00c2339c0f780b319c6050466f834304f209c467a800d19b905060598ce319ce0044617902919ba00f4007800319ae03f467781ef01aa01847c38ce118061b8c85040b3802230bc13d8275016633741168cde8167003c05e8011185e09d48248cde815708b41f6400d801a1f2c36986df15f90036007800319ae03540088c2f00fe0034670813d212a3f4467486e5219101962718a8a8007000c0568144801f01940598065001e0c2c8ed800f061633dc0328011185e09ec66e828119ea10bc21d8ceb19d21fcc0a0400f80ca00440078c2e80cb338c0328cf5015608a466f85a3218508a61328cef19c602ac03780ad056e08a4243848119ee33b4180808901a508a6671806519ea2fbc671826304fa3384177826519de3a0c0088c2f00c20a3413e8ce104523394671826300ca33d40588df105fe0f1c30e832719ee0aac3a242b784fa33841778011185e33941328cef1d06338c055826300c211fc25184a519e633dc1468b2b03e2335a146c07f108d09f60088c2f19ca09c466e826519de338c055806f015a43a414684a307a643fc679426584ca338a055c06519ea188413e806519ea004461780ad19de0adc67680ab19c2021c8738cdf1d5a42541388cdc815733ac1318011185e33bc15b8ced05fa02ac66f82ef05962cf436b40ab850e0adc13e806519ea02b405542fd850e0adc6768ceb19de09f40328cf5015a0bf466f80aba0da02ac2f342fd84c6004461790df0f22418c0328cf504520bbc36b861d19ca33dc6f8841b05fe4312165c483002230bc741806119ca0f1c6738df10686300c8378904856f09f4056808921ce337c6758011185e09c466e82b706423cdc7f542b7802230bc0328cf50c3a33dc677827119ba2c2c14682b70d560b4c34a8252856f0044617827119ba0a34670857f19e6120c741826322260f44674428d85f6376213ecceb04c6019467a827d0d520a3430e8cf7056e337c2e68db8856f0aac23f8011185e09c466e82c919c208a43a2428d80ca098c67a861d19ee0044617862119de3a0c977847f00c20adc66f828d19ba33941e983c719b6339c0f28f871d1e338215bc011185e0bdc67283d3078e336c67381e50dae33b424f880a851b43447af427d96160a3413e92ee851b0aac032826308fe33d4585861d19ee1aac16582d319c23374113874484fb072c672426580ca307a131c06519ea187467b825b19be1634675806519ea10bc214874f19d1096e2c290c280cb0044617827904fe337c8148cdc802302b4034801119ea20bc0328cf704c6099412d8ce306021824069425b84ca019467b801119ea20bc03480ad04b633bc24d80d306160e4a12dc26500ca33dc0088cf5105e01a4056825b06160a340694265802233d405e80f519c6099466f827d16e109960088cf5017e02f44178bb684c7004467a882f04c6337c13280bd017e2eda132c01119ea098c0328cf7105e2da466d8069015a096c671802b060233bc13280d284b7337c008827719e908d602790b880cb004467a80650b0e16646754065968e33bc0328ceb0922004467a843d19d2) (q (ReplayFast.packedGroup 6 0x39ae7c08ef10b163db272cc5e91445394e1c082da9c9f0e0c5e04e498d361b42672c32b19c90e4e2a98392983711143134b2d814e01ca46bd0330de922de2f48b2c817302e41a780c920151f162f48c1a81731f1447580c7017201ac03484e91b9205dc09a82228f8b221470088d700d601a4727811f019205d40b784e10416017c3e285231c92346434288010f0a48841dd47c580da01a42a587c50f9a1d5c3c283bf061e394c45b91bf0482327a729cd19211d393e8d58e499c02243270bc523223d38062ea8e7100bd37ee0368069193d333e0368069199d37c62af861122dd324613d8c909bdf087c94d4dd9854e0dca6e8c05b248535e66bc8d9286d7195c1b590569a3319bc4514d018ca6193c32a85b51a0234626e4c0691f1137062ef85e5060e415a3d5c7ab067a18e431f8dc09b8716fc7cc4db98ba213ac6e442e989d20ba26c5c3851da63f0c66f47ef865a1d5c80a87ef048215442be4d259a4a06ac0d48d8a9a4b000c0d38d249b63021489e4da79cde151c7ca4d0f80f602046874d6f8a12127c1fa4ab786f20db23f8c5d304ad155e32e865f156d13c67ce84dc809f1fc46b7822d0aae08b413392bf009e094427882569adf174c6b74da1826e136a200c4c7009210026bac6571ae7130425f80368aaf013c12b85571cb11d4e1db87528fe308b40278257087a40a43f84d6f809e4402088c1111a4d35a60a084a118a9359602a82569ac71a6434e8a889a9317a45e54d3f8ac60a742f04c6186f20a7c16f4c51833a130408e4985810e43f24aac07d21ad24a64aa894b12bd22866ba86808c2f0ddc1b646158b7e170c4c245e78d32370a27fc4ff1cd6150473644ff8a8639b21e2c24724c50146028841086cb05ec30b8365060a0c341e2856108ca179a1e2c17b0c2e0d9407981f90446056c182830d0186053c0348c610bc2178c28286530ac635921b2c0f303f201a411183cb078a0d9427f80d318a224a227fc069018a118c30a83b286cb01a41b284ff0ca233f227fc4630a3212641cdc4a70c4d0d96069839b1d620224450845d09fe193c329836487370e6c0698eb10caa4c62630c30d060a31843e3461781e601a40bd851d0c2e34fc6a480890022358c7a585129ac705ec30b806901e6352404484650a12358c32986450ac61474034817b0d56053c0e38d65823a01d401b4d6382f601a407986171a92147469f8089002217826a4c51d1a7e145428b86510bce004435f8e349a7f031423185150a2e351c32885e68c2f14740798069010e185c23185150a2e351c694c6510bbd074e0e981dd0a3a3cfa68dc07f05ce417a39bc07f00f634fa142c7370509330e2e98cc31e12101267bcd69226933d632786530b6133ce2f485ed139933be2df91f299db0e044bb4ceb8ab24cfa674c6710a4e401238ec71d077506be0be81af264a150c869875493db1a6c34e89ec90230e144088d8c99cf18048e1435b8ed61ed41ad863f09f133963378ec499c7196c74d4b7f8b9a2dfa670c6c50f92148c4134cdf8cda1704341477b9d3e3c8c1378ede8a4b0d3c0b94349870a0cc47cf914706921fdc40081030ed61e147cd8fef077201fc173877b0a4a3e4266ec4a108cd336e18683ae9987330c2bd4cd9850e4a8a66bc033004204ea666c2871a1106be0be8125035d330e664824f0b0532fe784924092d310bc877494993aa25240928a2c92af27d44af812514e525564ab894b92aa25a41c7894a99270e2c1c489d4991f0e147f7495587120e144aa4c7f841e4b4263dcfa11e2d31b6107832e98cb250410789fa835f4c840d74b29824a2ca2631c5bb1d89315e89d872285e30bd41788ebc987309b4133830b0d2930be0d392d09653083c65f4b27964e2ca2616c6250892189a610c1151c51307e1c787e6983319bc3358a52826f04c409b8036982717a48e947f381f61fca489c1e112252ffe1038bfe981f0dfc9094c0986fe45425bfcb7f0ecd2fd613a8f308c2f01a430b429381120a4a5f7c55f22cd2fb61198dee8ea30c843a8487381823022412c1a7104900be0368872804700bc0114be180f63ef20d1c1fd03452f3e078870a89e71a742794bbf8d3246ba0c8c37b032118ce33086328f57197c3d54bb78bd245c25cbc5eb21c12dfe6b9922496fb147c8c740238036008a5bdc37d25cd2dc628e92b896df14748dc4b6986ee396a5afc0ed0e152d1e32d866114392d0e0768f0285fb143417e4b3f80b2404a37ac1e90de92cf615790cc967307fc72a46fb83e61abc37d4309861209aa35dc85f0d761d9a596c3ff09c6369a36bc6d705c52cae27590cb24b52c863b28346961719d47694afd884a16ca552c325125f174c607490580ee025c07f48bb88ae398422a485d89721642423c20f0569205609b840b09b5203620184d69017196c89c48058aa649523f9c49b00211fc62e9862a8fbf477c8a042ef86fa0bba0d7c125035d1f5693387da8f87079c0f288148c2b034c298861522b51f06298880e8f7f0dec108479b822a0ce23cbc5ed0fc11e4603f90728ef31c34693474f84c216fc77747339d7a0d5476a44198aa6106238ed00d068d1c6e337870f8cb6424a380c2490adf19843c486a30faa1d7c31e856e8def35d469146f19fd6002236bcb7d04a51b4e08485e48733120c1cc46bb86123bea347c5d3182908d616482348c2f) (ReplayFast.packedGroup 6 0x42147d1455d8b76101c417857b0ca215746a34f258846188a2c1c82f0b76160c2be840f19913c8e728882f0b763c8699984970fe60bba78ec55d026d3c6605f80cf04453c5e69188010f0a1fdc3b583890dee4c2c8534f158bde3ac2700c4e91b6e38046ed4f1188062df2786cd730a313c1e6db83fd0a3644cc18b8b0102ed3c162e08ad295b7170456d4f038b822a82780c26d1ea60b6a778c49b0c3e12c46bc83d89da7170c2e08adc815f085c1bf851d031e02ba75dc23d0bc502be05790869a5b0dfc6964eb9817648ea74bccad04fe3a5a26ec4dd0a3614d275bc4af0962034a75ac5110d4a195a482c21b01a61e4c4824eb1861e189247fc8ff08a13ab62e189ce9d57228c3114e9f8a7a3a6e10085169acb0b6c6b282de9d23011c9784e87a2aa1362738c66b0a4e3f9272dcb3f09b91f7e25c87de9cab1bdc5314e17840e034a701c69d1055380620181368fbf199c3ef4019826600626fdc699204537561bc932e9b930cac8334dc3823e3c9a665c39d19950d6e1c7931b0a4e05f41ad8818899b12d426690109b7b17a43514db18a4e1ad215ac5270569336666c8f2e9b533d9c3fb4da185be3f246b24d918cba40ba1f2c60107ca2daa02fc60116d6447c327864b00be0dba6a8ccaf0c02447c7e08bb29a9f18043114883910613f21f2c3e500d1353605e8fb89933147c6db84d9097a4aca607cc0f193211b42348d4c99333d3c2398d4e981f35447ab846f1ea12b8e00f82a8842b05e40ba82150289205e1cf8ae30012303c40b82170b1e319c3614817873e2b8c0048c0f042e319c40b8c990c9633f240bc39f102e486a39cc0ef014113c612390c706221f6439c8dc2803300642784985803226126bcc0191b6135d600c8d749ae700646b94d478032368259fc019167d04de00c8136998700646614b6980322da265fc019197d1fce00c87f29673006459c46d380321b4a13ec01904f90c0e00c83028b2b00642ca46f180321bc2211c0190845346600c9058800b00640024c71803231c2015c0190055004600c8010999300646644c6f803231ba5fec01917f9207e00c881e9a0700648eb46138032184a667c0191b51332e00c9230998300649964cb180324c72624c0191891319e00c8cc098c700648de41918032064210dc0190435310600c92ec873b00641ce4b7d80324ad2587c0192451249600c8e5a921b00645be44058032101241fc019107d23ee00c90e891ef006478648eb80323952462c0191d61230600c8f148f2700643c9472b80321caa2aac0190aa922de00c8d46914700646ea48a180324422448c0191fd5034e00c80d2806f006401b488580323e7243fc601053e21fa25bc60118aa0a7c329864b096e3f6c17e86c0902f205c361487f80d21b0242fc06f18a920ee1828b6a901f00641bf851d0c02361435586430c8a1f045b586c10bbe4c742868325043e340c6f79087229a189a3f8c601223e1b04326864b0a26380c2a747d787fe22dc31786310fae41923b3c2490aa60cac8e391608c0f249486343e5860a08f41f2901c89e703bc0ec4069896e01a42a744c38032217c3b382070c0e19ec2af8e8d1a12466c7db83e508ce39548b78fab204200841918b0f0d4e4374313446b8abe3a348cd8fb708ce00d48ea441580321804311856b1b0a456c2ef8dd50c962daa1f2c64d07ea35bc407433986f235e2091c29f23ce0502051c0a305124b72084c37b1b75032e00c8d73199600da064c06f0cad031e80388270706385a05cc5590a9d01be00c810880db184409140698ac2377a02fc2fd0bbd00a634d8fb0803302e400c834d1c020062013c5e91c91009612086f68033105400c851b11ee147441d401980be00640648415004e009444240278196031c037806909d236f429b84d50d82114c30d844e804b243420a86a5112201b402f80c9017200a401280270a464184362921b098634641c183390d0a195c3fb855111f6231419684f280db02e420a8521043a017c00c80c90d52032c063806d00d2009429b88f71a321b1490d868507060f1c3fb8ccf19521dac0b281d31e7a23141968359266a2282035c46b1fc9006620a890d0172017c064806d00d2346445186850ffe1f241f284e900d6082c00c854b190a148c1e586c480d702e402f8d190d0a1fdc3d3806b00d231040b792230a3a047c738887f18ce230200cc0b90032009c105854b0a461b141e587f11bf50f9605c806d00d601a40bb83e51961228e68c806f00d213848308dc909aa2214451811f08a60cac631441580da01ac0348019004e10547438d9104ae37ec65584e911d605da6c8c4150812174c6c885829d0f105433380b90192017c5b583c187821aaa6dec0b90196031c035806902e236dc1e48dbc91d702e41e5861d016a190c361805e882b105447b883b9076243447591b311093a0e1378af0988301ac03480250032310220ac0b9043a243402f8d911d0e418420a81651d363a440368069186611147414e9b81720dfc79e81dc9d230c8405c441581720dfc20a86aa9b2300640138d9104a1105603680690032009c20a8e8f960a2ee41388b9a9d0f02e41bf806d00d2006401386ab082a36565c6920915e9364605c837d0032009c20a86aa988f365462382711b213a0e05c8601176539fe2df8d209ce341ac47d4dad8a3636b2737c4ef08cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29241ed886b015d0f6e91686810fee1f447bb869b0c6a14fc8838ad6815f02bc1bf821d07b6002418484c90a3a1aac3228c130b02111498883b298272ee45e9826f1735132610e8c3302da1322524c471101521ae28e8e35182513267b08cd11f22156c69644718d1e211456c8471043a2922238c86b15b2211460984c90b4611c47384c13864a02bc6d788910846191486e4a4986fe00241ed83831a8e3e8c2f78627088a11241848c7c908b21147698adb21ce446a422d22d108a1f564dc8ee91492280c40587d51f11211691686810fee439c97587d12142304c4c18845144936d604280890a291ce639c90a30c55292680686830fee1d5c7d4920d212526e62718b1c899348b434087f70fa21d5c3d390e9099234846da8a49141247044dc44c989923a92874c6810fee1e9c58e903f0b45439e2f48b1d0bda26548da89348b3315642f285990d29438686692d8a1bf147c00e813925650e6e29e80a50735437623185dea0470e0481150db8bda202a1afc33106bd43660978170908b0494422911d0d01435e848870ea1a73d9c4f450d18d061fdc3ab92110c721c3a7b7cf6f24192ace1cf837700bd18de1c18f2e899318dc2648ab28b3f0a7c2cf50cd9246015c17050cb8402034a863c24515c1332e0bc817503ee0512150c2a1199524ee2f6893a9d8319ac34c870f218a09743a2c5ed134509761c7908d0fea1d843fb876b075a3b04249866b23520cc46f6834704ba17b43a250c58bda26a281ec033006240f42f0860926220aa2850cabb21422ae2132c5ff1a12099474650bf8bfe157c31286ef23762c4a850d0c71379426e04b9174a12b0a742cf509389c626da843c49b09321b1a830c6011d6e189a43fc29f20c221fa0d0cb230341076e0ed8c3a9b1b1f843b18d8c8c330e8430c4e7f8fa239fa53fc26114fd421614384590139420605e831b060a3d5a83cc2471f9941ce3008b6b223e192c99847c587fe1f12837c20f0e3935466a8860120db0e841d190679d6e2eca832c09113853e460b08cd0847309a47c382390a9d33266648f90907720ec5904efba52222ea648c30d192115ce32e85729643180477d8b6a87cb10541f28b2120c3192c2a750598bc2178c2b08466a0af14cc58f504b9246014c1704efb9df61b026efc6b91bbe177a773c4230bc12b662f48ad89923460c9698512856f3244043806f056e00da4d5c60113560f94313864b25ea153a4d5c3e50c1226aa761c62f1f9929ae2718a6a964318042b5862325ea00d430443e58c020f943604ad98bda273a53dc6990d362b62197d2d1065e1dfc2f7876b1d861a521d8c36d07620db40ff837294c73b448a94a2f832a147425f84650a2d206e068918c8b0f16242c38ee687f3193432583f88b4f169c53d46b38ce61acc590881a8b4f169c1c78a2f14c5410e34c923895671a6434d8ab2963b17a458e48ef91de0b6a58ec5ed136d26ae325903c92bf1a6434e8b1d12be02444d54fcd8cba3f3281ed2c10bbd40ce34d869d1501409e91f85129eab1a745424f2195822b3a767d2e115a1311601a92f49887310c1378c449d27074c1ec4e7d9e4239420eac1ab03a9325e64b85890b163d5264bced90b0e3b92605cc0b1916161c64b4e3f8432034a648c5e10bc602240374c7d992238fc63e82751d2532467678c911cf93c867eb8f209817162460542b39cea34d41598ebc800700ec01c8002a04714746d24c2fa60230bc80850218bd2202a809d015146140362718a46a00f290c7bb456d8d061fdc3fc87d10ad9401634e871a9fe31a7438749059d6e24127f5cbcd0f2648040694fe981c601ca488c385191e069c4884a9195222a2a7f3c249237d3f6e8618e210c4d263612482471319065e19b81968faf138c3eb4def86fa37ba6c5c66d1b152cf606b8b3c87e718b41f94157845a055a1ccc0df073138068298e0082470de40914d0f80fa343a2abc65b0aad3d763308f5c8b3f167c2f0456d8cba15b23f2c6990fc9165e28e85969847129c61146e983d61ba213ec08704f90fce34f83f2980f03946034157803e055a0bfc69d02fd184e4298612918b138c4b5440f87163d321d2c3a7074a231200cc82f0b76102428f8407081e006401b4fcb910a16427e1d06b157d02be05d80ae9487138c5214a0389c6280a7dec66f14993ee60bc810b02ed3ec645186c09f570864657480d89d21364274880d026d3ea62718a069f3b19bc3368a5a9e6340548df8a329bd3138c5574d1d8caa4642680c37d1e621d4251fc79305922c8a51aca35147d2fe63248d0094cf34745338bf91bd13e662718aa89f2b19bc8e24f6d8cda3db2560c52715813e462028d989e07170c7814f8989c62aea7c0c4e31411314619b8c5095b7170c33f8ada842b04d42748591097a0852752d11b1d491bc605e80bb017e087c1d986f08df7124c37d4ccb86ee332a7bdc4e91bb53db63378a4e9eb317b490548178642205a7abcf3105b538ce07682de832f065c7194f518eaa1d847f14afd95fa188a7a7c0fb1af13c5e78b89a29cb71d5c90641dd80aa01640ee458384360772207c01d081e160c2dd84070cca20bc2bd86510c96396a17bc26d05ed3d2e20492149e7b099c95f91ee8abb1024274855c9e7316ec60a4f378b761dda79ac4af1e4924de2f6893699b707fc66d4f31a2860b7a6a3c383078e) (ReplayFast.packedGroup 6 0xe0c56d8fa30a9921ae01a9158908b0a242b28845074701a4415900f06420f6c1d083a320c121162b2828906fe20ec62e832100d20f6c1c186f1108a17bc1d68e59142d2116860837f18ba0c845d98d3f095e095c6b2839d0132016441f8e928de31bc414f929290771594415c25300d1203e41d854e901717ac83c480582fa3e323ebcd390b1a35823eacf6b0b1a3bba3d4d2191f0e2fba3b6c29f0761098e2ff82628ebb19bc6e481208513170c14445839fae2dfa144c5e90242090416242739aa2094a0dac5cd04c9048634781210eda09cc32d8973149a28448da820f15522efc56585830b7606d455f869b19f20c3c2b541b58d1e04844b982730a3612e4939869d14ea06844df8091036a047c6db8dad05122c440b58b188b071a3c0908973149a46d455482730e36160c34d811f268e2afa139c76d0bda0484347875d04e606844df42738d1e04843d48973149a28441398a748f531a3c0908fbd0d061fd43b087a9149a3ef434187f70ed62844672891114e91ea67de894112a225745708385266e09bc36c47978816137a3aec0690d1e04843b68f990eba25cc8d98aa88edb01a4347812115251d9e34c8f5484e7083c195866f070a1c7413987588ebb281c4ef8c651f5219bc8479147230e148c1c1911f14491c565e0901920e1091e2778fb6824317a42e1856d07fe0b14123880b144601a433f834f0ece1c6c5f587150d3a173411c8ba904c204843ae89968e2b17a42e18715078a068450647678d1e44944ec81a113aa1a7486b456d8cb615b4317862d205d1d760d089f08e2b196c4fa91151b521a0a37dc0cd060a3b9a31ac69d1f99160e671862d0c723b1227fc5bf100911ae2ff846a88c3489c2c143e585f21bea198c3211a0108f63308766819736d406541d38a4613fa057c64d254901a60578359066201a41908fd718120f6c1d18c6720d901a605786010d1e02bc1ac83311b0a0c7440787a907ca0e0c1d183a1073e130c83083c71df21884448806903a6047c230823d049214fe123899088c338dc74e85451d4108f67b68f990d021fdc3fa87a70ec214fa034c069093e08f20e9c3a31b0a22441cf880f06fe456c36084610c86192c4d5854f207a007c78d81d28a7f3e647e18ac7148e2c2c53743e5901e0dfc1ed86c3223e017c3258ddf188a01a21acc5bb063b10542b5860106420c7419286231a320e8c361911f0c9e190c45085331fba0f92198c3311cb202bc31a8b7b213a14fc300868f1fae2ecc3a88f870642306c63e906d1f3232bc36385ad1f810cc6057863516f61d4434783310bd21c5484886830fee1c3c32d89ed0b5a1f5c86943318e2a0a1c7eb832113de277c198866f0d061fdc3b583591ee20a641c180f1195e421c71f4715873e0a5c657919f0e5618348438bb28c6b18d472c80af0d1e18d455985e90e2a1d6e12382c48e2b2624337870f058a1a74123898a8c6b02bc559868f0e2a18d433789a3224a28cc2f6817e8c6b1a3c38a875b0e1e434431a475b8e2a4314341832d0fee1d5c90889be8e2b26544ef89ef0bda401231ac69d135109766c28b7e815f1a3c057825d0a9a18d42dd8f2306424ccc3d483db0bfe2b6c6a34635815e09742dd853f86421d445bd8f87213a30ca12ec53f1cb2097229fc53f04ba02bc34783210ea22dec838828701162a1431a89830f522ae4271868707b61fdc1c1876b1e5d18d68da8ab90b5a2b5c0be8a2b0eda1dbc3fc87250f761a1c34181b10c62150c27c4597960a2f4c13d8b9a83430a7c49190cd209600740108dad0b02194c0d08d928b0305046b484668a7f202c2f4853f211a1fdc3b5868f015e1d441438a4d1bda29d22a6c5bb1da617fc999425d84ba285a29fc0af064241c2238cef302e10fce8c8853c84bb09742e1902104bb02bc347825d0b76170499985ff14410976057868f13be202c347825d064241c44f742c587e63b0c387412187fe2822057c68f015e04841628ad90b863ab42dd8a2514ba0914906875b0bfe342438a828724de18921a5c5ff1a1209947bd8f8715f90b1616285c30d32196c2f686a30ebe29349068a10858b19ac34c85bb0bfe342458982651f0e189457e913110d6376c873927123d5048634780af02420d2c32d847115b20f141f9853f058a1e5c3fb453f87e615bc4cd44ada11a1fdc34c882a88e31a3c057812120420d2e238866b0d320d2c2f6870e86973b0484687f906ee199c355855f1d1a17fc684851b08b23edc7c389c71ada16e2090c68f024211c425687d7069512b63eb89bc82431a3c057902121b6048410e89a30b9a202c12e85ff1a12099486285970c49048684687f70eae436c0904471944a0e4652e90c7139d0d2e8798a0c858b1a0c8799114841b33341624121936e265449a863b134502be34780af1da61a64347865b0b8617044e585ed0da23fb423840afa45a1a3c0578ad902420f1483e8a2721e62742090ca2514ba3dbc4e740afa04202bc3478ec0815f02bc347875d211a1fdc34c922d0cb6147c28d91cd1016168c2f6908d0ffe1f243fa87611f421fdc3ab89351346272c4ca886919d2149c74582610656048417c83910be20d2c717820d095a1532264c9a3235226a2057c68f015e3b4c56d8d230fee1d5c238c5c30b82272c510920d14b502be916868f0faa02ba1edc21d001102be347884508e2)) (q (ReplayFast.packedGroup 6 0x90434741d586ee0a7c190875118c23594860886b00aa08cc7f086d31ad235c20e5c86b0b0106663c2875f0ee230ba088c5d3001d02ae1a78221195d003e044811722da003c23380bf019e3c92007c1170c56184c007907b0a0e02ac97c8d09234609f2055c0ab001e141c08b86650222066424b8daf10f2072c05a87790c460c5c2eb8ad6833302ac007850f0c2641ec8b68117011219940cc9207163e075463992ef0ab24bec32b8c170cfa13b445d41d5849e093401b41998156003c283866503320b4c35541998156003c0cc92f10e1a067a0ccc1110156003c283850f0c2641ec04486652346066c6938c7308c6156497d8c170cae3fd470d817109da19f20b5c1031f05000e00180728223045c31185d7267d02ae08b857d0bae188a007c5590afa15642bd916d022e184c044866502d601743548623033212842ed83fd0a2607dc26090b505a61aa4055800f1122169a007cecd048202ec978800f039602d4088886d1b0607544ab8947127605fa0eac959071e2532055c6550c9a02ac76690b503aa02ec978800f039602d408888331a3e25dc462816f08823d220eacc1711224a041a7816e82d745b408b8613011219942bd805d124a094425086ab03321414589816b1122499410c867d04121e6c32b416f995a3b5413c8f4c82d7045c128916d09422c4c7af86651b7606642bd805d124a3bfc7668613011205bc1558cbf0f26050c0ef820902d6059c215815b0b4e368c6eb8e1d1e1e3b546a58f471e86000406e81d482d7082416789291cc211540b58cad0d9e352a167c2090b4e398422a816b02be3d8a0b7c11704a245b45898f5f22ca199435585051b76066418085ef1d9a15ec02e89251dfe2f841878613064e3fd497880d501ea1c3402e82410112199401b8fc9028a440c382816f02e21a34270842718a60b3c68f8b191862299c5f8800305ea120c81842cfa27e0b3c4b08395130e24ec3198946872b0e244ac42cf92be25841dc8fb50efa24dc63d893a84a3045c31141999ade140460a81170c2619943118da50bae0b4c2ed8d09033231cc32b92170cf906662808c15022e42d46d282d3207206620fbcb0f06e9066624f86130a79045e04484950ab230543bb8d0707d601740cc82cf08723fcc258933f087a10941288665022e0e54085814b019a00dc65f8b3f220608b4282800f1909045e70d8777182a01742ac8665022e2da43cd8d75045e0ed470d8777182a30e42ac8d090d2a3b9c302861f03be07dc7a98c690b72150c65145b997c222d46898c4d186a322c65180d90082019c247821318961ca46038ca6822f045c587879a822f199432b81170b711e6e118879a859f1ddc21c81991fe6305412884951a0e12c461c8559267e10f402e80890cca32dc65c8c711ae635d462882cf0a26333460a86a90d2a187c16f8c72999b176c665ceff0c4932e63bb8c15196e156404486651f9208bc2878ee7041205d410c834e996f01741f58559011219949538037167e440c117850f25623b9a61cc05d039e450c12680ca916b32dc7be82811e5506662588559267e1ddc21c843d084a305424a8d0704a2184c044864d1872406c0cc8031045e1a54773861f163e440c45a81f503fa05c245ac8b5197219f20ccc425203610e424a8d07011231c40cc86ef1d6e050c10493150cfa057434b4199833232a63778eb6987340a4116885b1871328e6548cd31e1609d47a04c8b9946332c65e82771915332e14082751ded328e7998ca304f23b2a167c6571f920464638425184a2184c0524251892a1ddc683850d182a444c2ac8d6f0c26199406681fb040a10f421c82510c4a17fc2ed8f53059e3fcc32783751973328490b85a6994332e4650828104f23b22650cca104ee3222167c67d1f9231c4953817084a31ddc60a805d0ab2199430f86ab0bc20b3c8b582508c27447c300849f0ba61ddc31186251a0e14cc3094bf9995e0df454345a5861609ac2d2859d17f126de03380810912417a4c6c98d13f609144d7483b9c9a09dc72144dd897226dc41d80370196109c09984dc90bb173442e82648fe347c4565425984a608bc2e9924b0eed017e3008d85082a15ac6a780fd092a017c12c854f0c963ec45b5425985f623ec29987f1223e14741d38efd0241017e20a8d4f092a15ac07e86010c12416401a80211f160bec47d82a904b20e9c090837b00bd32ce32f86b4993319847764c7d8abe1784622c2c904a530ee1b38e309837413c3c7848f19663e12609c03f00e62fcc06f8e4698133e1c86182dc97df377469d4917922e119a5f5c51d204d2efe76c848f1dc12b5e56b91370af52c666928df51a4a3dd46bd4b118e560b8a56bce4502dd2a1e7198f5685d3174c99f82e9080e3c72284c5090a6d201677e8ee68f4b049440287a520d529be34c869b15ad292611682f6948f260c5128125157127b632f8661140d27564dd81251271263e124898e93a30e0410849bd8a3e04e46e88f26936f04e42058f268f8b19743e249ab87fe2af24c5ca871d65262614e80ca9247485442e85910816194484a88849223026486f48458846419a41dcf11199d064e00e8193025e30ea407c4e9026a3262378c64d0ca2203a2dcc34f1995032e28e9207019516c62dc84330b611536422882f0b760a242b2883b06b2010c99986f10bde17fc2118217195e) (q (ReplayFast.packedGroup 6 0xcc01083f709ae24340e88d351db23b5c23a84490c36321c7728ef509221b7c3c78ca488eb3b5c0e88d35008a1aa4270849501123b8c22986ef076e056c72080d90a863b848878895040a382476a83d71b9a06a471686e901260d444a582ab0552153a1b5c4d309a2109421e843b1dc60dac29c8495076e11d458f83fd03363c1a23ac1fb1da10ede4178ed90072034c21182e51dca325c248921e86d710ec21e8c87084a3b642698edf09aa134476d836b1dc2105429a8e9b01490dae2a182311c823f1469a43558f5e139211dc6f51c1108c68788ef48427187c76341198556045615782b91d7a096473a410f918218a2079c1531b9903be24384851dca318c770403980722da2076ce1b1b9903562a28edc807303b401c8edd01e6390410981151dae08ec6438c13007e1b7c38981191c1203542398c4b01de34d206acfd9046234d40798e41023238240d38d9701da043c08a80d51ef637da08cc1151dae00e406a80ed1dba046488789688463045476b803901e6390476e80bb046225a206ac1151dae00e476e8a6701aa38240d281151dae03b40798e41042600e476e8c87182600fc23986df189634d438980ef81de3b1c1db8fd91daa13bc6108185020e373206ac1151dae03b40798e410426194c327865500723b7406a80bd174e08ec6438061182611cc3718d3501de273404b8ec706d6242c75e8edb0902346a11dc11518723b5a08ac115190e08ec2208ede847700e476e80f305cd084e0f281e31daa30846e6411581e601c408a821302ed08c60d689ec842703cc72081151b9a078c038806101da00e476e80d5084e3b64241821301de015c76382310dc6346c75e823b06aa020403e8edb1c120464002435580e203cc72084271db2084c0778ec700c204546e681e300723b74241805704621b8c23a8ed50016308c772423180e203b464f8355046238aa23ac07101e639042138ed9042603bc76380391dba120c0308c070dbe10fc1aa411581da02ec08a814481e711d476b80b7017e02f447b8ec701761cac69a80f3190e03b4327865500723b745d38ef50dbe1cec2368edb07d60c4c70485f90d9e06ac6cb810f00b600dc59f823b1cea389475e45f981da02f405b82ab05720abc73a8ebd0462017458782a888eb02fc05e80bb0e562fd21aacc871dea30c469a42e78a8e3902076cb191dbe0b9c69a80ed18a23902173c0b7017e2da405e8c531c8223dc7638c69190e01ec030852300723b7406a8ba508da11d42398edb1dae0fac1898e0905ce3b9424382ed1dea1b7c3c387cb0bf217dc0f5925885cf2da401c8edd08da3b6c2398ed707d60c4c70490511ade444c05b80bf017a314c72088f71d8e31a46438ba70bb6175c75e865705ce0abc35c8355168a0a421aacba706a20d5476a87c7192127b64f68d9698d303cc7208c5396323b7c628c039189b151c76e4c3981d62fd65fa8d34963300e476e8c351a6a2c64617c4731dad2c662208b69186a00e405b80bf017a30bc76c82131c8223dc7b890ba842734d4643803904162c6407f87170e5a0c3c77a86df00f600e476e848300ce03545d28fd909de11b423a8edb0a1a38240d481e10426061c3e5838723e930d65b48c2f01d6273476b80ef087e32124e6c0eb190e3b6406a803f00e61b8c01c8edd01da39040778ec70906019c06a84691db60bf4704807d03c2002c68d89cc985f10cc6178d3501d630c60778c84985f109c76b8bf580722fc62398edc96d302ec05e80bf00723b7477085451c821cac69a80f3190e03e476385411dbe11cc76b843f17e92d1639f8b198dc63bd2589c4ef1a0d27364e68ee495af11b476d4a6781d628ae2398d3492d311a476d403981fa03dc7638c87007225a477249ed834a06a4704810d1f4d27562ed8ee4939b176c75e49698c362fd207dc1e703ca3b845ff8ed4807303dc64380fd1d8e00e476f8281088a3b8a06dc46f1db500e607e8ec705da03dc643806101e234d401c807b01f6390406a8cf10dbe036c770849303ce1f2a06dc0d501fa03dc0788d3501f639044e68ed7190e00e46788c9f0dc21bac37180611d8e275470481a903c211bc59e80930bfa036c76d8ebd0556365c24880591db217744b4825493ab1b8437586df139a3b5c07e8ec705da03dc643806101e234d403d80fb1c8203544ea8c070f963b540f18dcd08de3b6c28687fd0346069459e83691d792756248848d1db2242c76d49cd81fa3b1c17680f7190e01840788d35007201ec07d8e4101aa109476c8491087233c436f87cb03c6373407b80fb017642b24c4cb450d55257e8ec8f1524b90ce60ca833892b30e0417182db013226224abd3250eaa3fec8348741210a28aa4a9c20f215125362e985990eed251e05c85590c6524ee330869d0d461dc40bf82410afe3cbc49bc30f050e394a3d5c65f0f55249614382412001231614b82de904319cc1c78db0881b149c2068821208522d612c8d0890db19847b348338cea19c4530430b8b3a0c2c7a947e792a6049452547a39cde06123cdc4991c2d1df632e89ec8ea301fc73c470589de14d2369c9d513311a361108d788c6709648db45b984a62e7c287c50f22562732287c2490f450e566358c9c864f081c475431790d6119a177cfd521c10b3e339834725521f9a141d20d06220a0a055c0ab05dd09463008ffc8467) (ReplayFast.packedGroup 6 0x8bc6f182fb0aee0d4476a88a11dc2040409482c10e923fb48df816b18ee373406e8ee4820301146cb8101020631046e685df01bb07f401540518556017415790b91d79000e76e8c2f037e3b7c76e80dd008a022c2368edb01120fac2a38e410392444c1898d6f20a2382426c84ef00a2321c02d800280a30fac1b2811100a1072676e84d31dbd06fe76e8c2f08823b740228d97190e11cc76b8ef50dbe11b43898edb0112109c76c81bf1dc20bf48288e0909de209402d8e40837f151460d80f31c81016e0228d970356041436f86e10e261bac02d8184822b01146cb8e090356321c06b803b00c2041403e8ed708e617f476e8edf085a3b6422283df0d9e3bd477186df0dc21e3c38986c90dd6387c112805b1dca060c2eb835105161bbc1548ebc80b701146cb81ab007207b40f58ee11daa127c41f88c100b503b60768447190d03b60df8ed9008a365c0e486df0dca1e3c3978115034a06b469a86f90a1a3b8460d80ec822b00e421c8ed7088a3b8c3658ee50c3e03ec0e28ec71a32058c08a41c981be01146c08d96837f01146cb8447190e00ec06f91231db2111c64380df008a365c01d8e09034e10e40398ed70dbe1b8c3c7904f00161bd46528dcd040a2efa029c0451b2e069c0828edf037e397c0298c86801700e468c8495008a365c38b822b00163b1c47d82ff0e65002e0228d97020a078438b818509de00e468c81c51dca002c0e3cfb71db1002e0f0807d00ce124400541c586020c3476381631da906fe0228d970a8e3b7406f85fd1dae14e42778912836f13bc29c41a9841601142708172830f10c476c416381ca43da0a6c8af2492397a0a4c169190d04d64b48edc823311a476e4117807e33c208ac1ff1da9042e21e8edc820f10f464340db88723b7a02dcebd167a3b1a029c43d1dad011606d81a5029a042c69a8045089218846438ec702321b3a022c0db008a39040e481c7009b2e9c35540459dc60534029810b1a6a036c0d2805b1dae04d408f81171db20f7c0228edf02c6321c77a86cf0dbe0aac3c78e1f1dca187c08a8ec6808b016c76b811f026a053402980db0216045c27084530d2e04d40a48dcd03c63b64026805b1dae0f7c033810b1a6a011403d80db00a602245d3812f072e061c63c81071c1206f40df86aa830f08941218cc904ae39d208bcd35034a2ea421684311f6e3b7c34b8c8709de3bd42a186df1dc21c4c4858e0908ee07840c3818506663ffc1cb410b81b6045c0a640db80723bcc06d8c8702b639040b18edf0216150c770410b81b6321c0ad8e41029a058c224869708623b7c09a8ee31a6a014c24a805b0eee406c1db8adb159a08042df8e090352260206dcd35029a016c76b8ef50dbe1e3c06d842f1db2186c77284911949036e69a8ef50dbe3b8c3c78071029a014c02d8ed7190a32ac6ce861f1dca31f43658f691db1014e06d8d35026a014c085814d01b634d408bc1d1174e204a085c10b1bed036e02d80db1dad014e76d814d00723734029842f08923b64643811704621342029cedb00b63b5c0db805307ed06ee24c803f1db220bc031803901be078c81b90c907a21b7c64b87130f962ffc1728ed501a60e1c1008e891c1106de6e68edb00b63b5c0a681b708623b6443387951fa21bd470481c503760fda0e2c05b1dae11bc84e8d34836f373476d8135190e045c0af86df209e1bd41b5415f990e3bd46428cab212e34d208bc05b1dae00fc2378d35038a06ec7208e0911ae33c202dc14d026a016c21c843d084a10ec6438ed902be373408b8edb0462219c69a8795179e3f440dd823a822f3b8c1f584950822045c1db81f902ed057e0a681471c8210f421c8edf0a86298c770414d87323b8476e8039029a051c6e6815f090e12047728edb0c0a0c0a0afc14d02be3b5c02d813505423b6417381e91c1206dc89642a187323b840fd815f1dae016c76e803907d210a421584a31dc6321c41780e301a60b949018e09021a06dc16b9129054200da173cedd000204fc36f82e71fd2321a173c15b029b053476f82e71db904fe3c7904f082e005409f439987323b721fac5431c81057e76e815f1dc20e660a682238a823b7a0afc15f1c82056c01c8135029a0fec0af8e411dbe3b74227842109460fd47dd8b1b19ae088c16c415f9dba05342a38ede829b3b740af8163029a39046438dcd07323b642138ed70a8a3b8430c85f91c11186617e89688bf3235c5f9439982be39040a68dcd02c6321c1cc8edc88eb321c371847489a33bcc69a44759dea34d46428ecd195510860e28a2a88270cac7a888b287eb11a476d849f21763b4429e436ba25a382209ac3f5026a376c76f836b1dba104c23a8ed8882704d41fa8edf06d63b742098421089d04d609a83f51dbe0dac76e803909a2100c2218429190e3b642fc8d350b223bca2fccef50dbe413c1188edb0a8e15047208ee1028e0c4c11d8dcc826b0fd476f836b1dba04d422a842182b60b9a09ac13507ea0dac21084571bb642747db8c0e884304d477183f506d63b7401c870b085634d42108f6915ad10864178edf0072108411184d38a823b82111ca6303f642ec0698619044511d62a385411c823f7c77043f589a63b5c1b58edd007204d47798a2a86d70dac76b83f51db600e409a8ef307ef11bc69a43f5a68212541b584e11bb6119c1fa8fb7006a)))) (q (q (ReplayFast.packedGroup 6 0x228c15581a51dca0b94763841b0ea20a44712801303c21c62050c05b189a3b7a00ec4690039016e770805b000a3b6c00b8ed907c612240338081008a365c01c8439088210fc76e8c871dc6039c01d8073105e11d436f87170f1e413c20f8c97116e3b540f28c0718063af44c28201040a38246e68105034e08ac81b87690279016e0028edb002e3b642448067010201146cb80391dae013424c8447088a321c77180df07a243244178c970dbe03ec3e582e501a608041028e091b9a069c0dd404d9dae001409a4017800a3b6c2138ed7085a0462005ce9f0a69001600580051a6a000c21680051a6a0134720800301da002a002c04d1c82016c76e8005093e0282002c0a7009a390400580451b2e001476c8fb7121613bc21a8e091226321a002c005190e156c155909d034a012c02d8edd0906019c053804d1c82039c0228d9705fa38241f6807d020a078428e8537040e3b5400b8ebd0bb63c6c7728ec705f21d4a002c05b1dba001476b80b597e61b7c3c788a8814f0134720805b1dba02862a28ee080b70134720800b085a03b2026c0051dae002c01c805b1a6a02842168ed9088e11140338c871dc6013406682e501ba3b948988c970d96124448483d1014e02d206ec089084502d6643905d0252417a026c00b014212542168ed9000a3b5c04480451b2e00e41818c49176a3b845df8e091b9a041402640a1800a3b5c04480391dba0284643806101c62fcc36f80b51db2127406e80d3060635e40fc8ee11c123b54242895505f2275417840dd8112002c76e80a1016a3b6424e8f690866054c6e680051dae321c5f986e3019a3b7464380e300c200e406e8ed503de4c5c07788fb18063af206ec30d021d02d600580f30906002c05a80051dae02846438bf30dbe413c37180e300c200e47c28ee105fa0c0c70482e500fa07a482f40b5808a365c08180f2814305a4005405b808a002c0028d9700b638240d58169190e022436782ab0229016e03d800b008a365c0a98dcd020614b477081f100063124172805b177e38bc06b814880b710b40054053890601367c287110f323292002c0051a6a000c21c800a800b0fac0058057000a13a42084005801610fc02b8039208a073c784800500a6341c28e804c80a7002c21f84391dba014c2138ed908ea1f8c2418ee300ae00e4822849f09423b849038ee5192e16cc56085f4809b00e40e78057009a4112029c4410017016c050800b003b10ac76b400b80a6069405083f1093a0074704800b1dc207b40228d97020a3b7c72f86ff0e261e8a029c0531a6a016c0258039208902860298d3500b6012c01c904500163b8476f8ed900b601146cb801d1c1204140d2814d1dae10f4080405b80163b840298d351dbe11645d38c8701ba02d407080df1dba3b1c720816b1d9a3b6486780451b2e2f3c0908ed7098e0d54457400b893e01146cb801d1c1204140298d351dbe00e402d8ed7001602847d6855b034a00846438e5f0bfa119c37f80a709de367a005c0451b2e016c76b8049093e0074704810500fa014c69a80390556002c010804b00aa119c6438e7509de01844898e4106060b9414c8ebd044e0a3c39f86e30d9a2fcc03983df1dba05ac76c400b80b63b5c0298d35007241140d2800b1c820734026400b808a365c76f801d1c12041472f87030a8e3b740058205035101361c0804c80b7014c69a8039174e073c8898fb30e1500760298d350072060c770801d034a0d04887401d803a3b7476f81831dc2127c2868d071dae01146cb805b1b9a040c72f86ff0f1e22a40e3405b83063b840298d350ffa4b540298d350096060c770850d0346044c10080890072156c02d885e830700741118edc816b321c07180dc803b014c69a845900722e9c0c18ee103fa141c00e81a5213a321c06e80e101be3b1c72080b52251007601c80531a6a060c7708edf003a07d41fa401d83fa141c0228db70072014c69a8edf1b2e07ac82290a3179e450c00e8ed70242067c263897104070de43f541eb8072014c69a81831dc207ac76f41fd8072014c69a81831dc23b7c37c81eb83720fd20c1c0890a1a08041898033004215847d28fad18aa016e633907680a7016c72081bf1dc2014c17e8e0880a7016c72081bf1dc201146cb81ad00063b7c0d4820500161c0c029400b8e5a002a02dcedf011201146cb81eb190e035c77a81831c1206ac2fe805b000606dc76b418383d611640c18ee10a1a3f0400141eb83d610c40f5842b17e23b5a0f5c1eb1dae10f400141eb829e37342398ed9008a365c1058ba5175207ac23b900883d723440e4cfd3115d06fe2a18ede8307321c06b80dc82d710bc2188ee3190e04a60708ec71d9a31d206ecedf1db60374080c5411db9037629180451b2e321c01d849500e61b7c3c7904f0f0e23446e680dd084a10ec76c8bbf1dc60edc20e81df0406325c3798ed50bb60bc206ec495008a3b5c4578ed902f2022401c8bb505ca1814772849308be17da028d0f100e501063108ee2802b000c0838003008a365c0208ef50d9e17b436f86e105561dcc3c7904f0e261cd40288ec7002a382478984c517da37fc30f80451b2e041401c86951dfe0bec1a885df1a32077c0c140159d8e20bc0228d9701ba187c7728695084a3b6470f83dd002a3cec94b40dd9d8e0aac02e8241008a365c14382551dfe) (ReplayFast.packedGroup 6 0x8140b8844309be136c3548d1c8233214c08c40398ce600e2024c381009107168588c08837f0e0448841bb81861bea0dccb4d1dcd06b60ff8c3a83531a743f741a38ce60cba0cfc37f1d25061e1c08fea830b17b4686418385720aec902417da0d204d20bcc66f23b20e2c1208f390db105ae19585e702c709bc7f1415f8ed63362058c0b11829053e2ac814113d631c20a6c5d3029a0c84497815f07b6053a0afd333092e39f47eb834507921ddc21e814f198610e486c414f892e4ccc60a824f09363c247eb837d06620c1c06985db0432369465785210f362ce4786414d9fae0ba20a4c383161502a629780a8827f0de43b64117822e189209ec559259a3e2c23380d1017e033c40241358c0202e46c482870c6e184a095c37906362312094c6650ab218cc6d7894c8233019c1774117a5f646ea08ac2852029044e11991be821f0d3c000410b8fae35aa083d06512ed04163068c670a66207a080c2d30c4903ee27f87cf1a4103ce0cc86a281df252419f40ed824a1eaa074d1bb0c4503963f389e281bb19c470240dba5e6305206cc17d12ad03569778cfc8163332c34a40a9a5f2216a053c3c5139e091451240a18a1e2e3204fc933041e263204dcaa7041e261a049c1950a3a33142c78649008e1f045b7884f074a439484d862680cf15640a0824d049e27ac232803680b7083c4648687070633843ff405184c20002026ceb1214d012e97792f111f5012604c82de808b19e42e5928080831984146403b8a3a0ce201cc31100570e2c702401d8fb61f643af833b0c7215ba00bcc591bf209d46fe401383a6369c73640058cda20ca001c83b1cb900060018e41002e3b5c00084251dba001476d846d1a6a2d7c1f48057003a321c0228d970076038c03986e10e6a06945a18e09020a04ac2628012802f00746438001000639040028edb174e11a476e842f002e1b8477a802b02bd005e0228d97002e3b7c00e8c87000a3b6c00084691dba10bc771827f1cea000c72080390e6a11bc69a9143034a06e40498e5e802f005c000401d800210ac02684310003000c7208001029e321c00e80051db63b640018e41174e08c4015d0cf1a6900760008ed9000639040028edb008a365c00e8edd029e321c01d80e300a100760018e410002001476d8ed9008a365c01c814f190e054c76f82311a6a219c5e787951dae1ec426384e522860482009ce95082100060228d971b9a001476d8ed90912000476b846f1a6a004c6438015809232943ca87991fa21b9c59692e8802701146cb8103000a3b6c24480031c82012c84e8b4302d206947048edf03d2397c09f86fe800337340008edd1db2004c69a8107000a08c476d40139b9a000476e80031c822e9c8678bce800301146cb8103000a3b6c76c83e300ce000c7208081007211b42348d351dae015c5af81cf1686069470481e9002603a476382cd05aa3af473a8001044e31e2009c1e9008a365c0818ed9000639040028edb00261c2482a9041136e061417284f51dc207ec39584a71dca0bb41798ec7059a3af2009c1e9008a4ba46cb40038026035400140138006079c0028edb008a365c00a8ed7009200740098447085a321c76c80df00e61b8c4db401380263b7a00ec0a9003a321c0228d97002a3b5c02480051db6000c24580730dbe1e3c6528ed9085a06fa00ec003088e06fa00ac0db0027150c001c0051db6000c24484811db23b7400984251dad004e77080051db6000c2408edd091a3b940228d970026321c01d8cf10dca1cbc36f873b016211fc01c846f08b634d448980831c1208044c280d300563af40e28ec7034a38948a18e748027001476d800309123b64240809e8007004c77280151daa079402d8edf1dc2001476d8081008a365c01c801d190e00ec06f8cf100821b9417582f10e5e3b1c4c28003040234d42a38e09059a3b740d385fd1e5a3b5a00ec0131dca005476a805b1dc2082c02280390142007404d82f1130a08140b9401d800a3b6c0338ed9014e007476e40a780ce061a050c0e701ca028204dcee100263b9425380151daa079402d8edf000a3b6c04080451b2e00e484187cb0daa1ca40018d350106012c05381a5034e026c70482ab0402034c18082b11d8d029e0f280051db602043e5872902c6151c050cec70c3e3b72001c1e5008a365c0d6800302c6084a020c0610081004e00a8ed505f207940028edb010201146cb8013190e018401d80df00834134678401380263b5c02d8edf0a8e042a009c0151daa0be40f280051db602040208c870026019c76c8469013f10c476e4013800a3b6c040805b1dbe005476a81e505f20104643801301ce03640728edd1a6a3b1c2248ee3013e1e2c3c786cb030d027e0028edb07c201146cb84010ad23b3473a4013800a3b6c04081e505f2010464380451b2e417c85b87310e06418c394846f1a6a012c84e855b034a0aac0b18e5f1d8e004c78d841b1d79010603080df209a045a00ac05b041601140bc80151dae3b840028edb00823b9404f83f68127041470440419dc2081c01c80a1093223ac00285ef0bc50056050810701be01146cb803b1dc2081c01c80a1093223ac75e8cf10dc21bac0538d35035a024c59e82b31d8e005402040a78dc21cd436f873b0dc6037c0228d97007601841038039093223ac75e838301063cb45e788b70f36)) (q (ReplayFast.packedGroup 6 0x1f4040807b0712035671181ad1aad02e603e80b90a4603540b988bf113a1fa48528c1e82e7035405c852300fa01fc0b9887b05e621da0b9c0330172148c06a817301260b9403e807f06ba453c33886730482092c48485c7116105ce03e807f05f2215206ac0330126234c43a88e900fa22f41c28fef0ed61dfc7c940b980fe03540b980b900f606b46a1417381aa05cc684890882e7024c0b9891500fa01fc33888c7222223620b9c0d50172024c2c28f69035a01ec03f87370b1a34c40b9909f1a7905ce35788e911a60e1445e40d58172035401985db04a2125497a80fd006a23ec0c7860881ab177405c80330bb6198c98886230c4e0aa4018803501aa4bc47fa929f20fe06f47ad86890d1605140b940b98172176c05c803300fa01ec2ee81c11a2a072c2ee85d521c61bbc57141c1817200cc0e0825105f646ea128c5d50c49070605c85dd006601f403d81c11a22072e31393112165070605c85dd006601f403d85450c4e4c448598ff519fd02e603e807f1c2a2f84331807d00fe433c6f5854309da384a049cce70cee2dac05c80330126070435f807f00fa38642f0807d00fe157c2b189091ed2383c2c692d71c0d070691586770cc6176c7fe82070a124072049c0b905fa44bc9958092817300cc33180b902360944019807d010201fc70883050c023aea0d6c6630237070496f40b98cee198c040807b00fe350468780b9225e3ff428585d91b8102e603d808100fe35046878305012707fc1d440338cc6020403d807f012627440e582670066350468780b9225e470c79f81ad0236487205cc309012600cc687807b010201fc6a081cb0172355c9618b388173072c05c43098396024c019826722be01ec04080d11a1e460c05c8d568067099c0e589d1012600cc06880cf24560ebc192403384ce072c4e880930cc600cc5f0832f061219dc89781ad122d0c265f0807b00fe336c184432f81262f8413381cb0702470c19790ab05bd0cbe03d809300fe099c8e181cb061302e469e40338bb6099c8e181cb13a2024c233803306123cfc192c0b900f6356448a852711f90c2613391c30396024c03e807b01720eac685426793a2024c03e807b00fe099c10082071a1e34142ed8ffd0a69099e4e881cb012649447e386631a1e3e94718850b0062195c29b807b0102034425384a30abe099c48441cb812601ec04081cb00fe0a7c6a041cb853e27440498be1031a072c0d683092456206a184c663122e318433b928683970b847ea8dd50bae072a133c35704ce34da05cc8d9122a0e24463409393a2024c05c804300fa01fc192830911963524444430980fa020434d83090e810c9603e807f1186352444043098f7619748ff40b9812601f404080b9119a246444691050ede010c3dd874111e502e6184832f0171024e1848381012621fa184c3810086084419283311faa0ccc2f4830911c10cce199865d010201ec19c88f107fe11ec3d090ec867301f4040807b1abe149c3dc87bb0f42207423d83ff11aa443444f433380fa2464479852701590cc6875807d0102248447c865f0e823fec40385e91faa24aa192c3810422010c03e8081064a234c49088f90e821ef43b89105112d0c961c0821121d6010c189832511e2197c40385e9123215e4197c2d11b890c9603e80811abe1ef43b88325117e441443e432580fa02046af87bb103a1ef43b8852700fe36ac886889a862701f403f9069062623744908dab11950c4e8348ffb00fa020403f8d5f09fa3574469430980fa22c4479926d12310c0e647887685f32144179c67306b90b9645f889b247a234a16cc7410f66327216bc07d01021d0447642c5a4ca243a0dfc651097a12e425d82b30b0206fc01b41dd858a07740598288858b077414482d5058a010c4d342c583ba0a2416a82c5133e229c49142c58d3a17a433785c30e1d07762e185e90ada0b141ff856705ae1a6c31681dd0512441c4c7803b140907762f4856d07fe288c0ee42d78e36401a0eed0911fe227a2065c3810a3a25640ee80ca85ab0a2417282d505b20b5c56742f1961e0dca16bc85d05ad0b668e482e505ae0b542f5865b113246743fb87f91c0627d416c8e49143d0b9e96885431d090b9614484ad0b7a0b9416b885d0d3247b452742e5895a16f416b885d14250b661bd84b9145e065411489bd161d0b5e16a85eb05ae37a493582d5142e0b5e2f5867f05ae0e5c88d42d78d3217ac8f68a4322350b562a682ab05aa16ec02f42d58bd61d6a166c04f00010b063a5882c85770acc12b42b99b420b6a159c0350ac60a7415742b186422fe214dc037161e0a6a157c5e119ba179202dcf811286016c4fe42a18aa616fc4054291817602f405b832520c10a3610b800885172cd43554285a2f22b4212ac5431315093e13580d1120108ee7c390c305b508de25182d90b9e1fea119d10b13e1089e136823706122ada112c55f0b363edc2ef41fd83fa14fc50841fd849207f2111c34d239d084e1be83d50592185a102c8b707b107f612289be83eb319c06986c305fe189a0f7cc47188609ec13a8d8e83db005c62f826f18b507ae195925f0716383413782ce83cb1d7c31e41a7a676069c80841e1865642bc45941d38aa63f9c12485bf186d06be0d787a4839f19842bf817f0d460c3c1208771260e0b6a0e6c5e90e01061e1208186838f) (q (ReplayFast.packedGroup 6 0x44143ab8113026746fc44d41138ed6009c120868f049205ca013c1130f6a1d5c3a382a9056e009c120833f0676047c31f8dad038201f404084fd10c1009e15b82a90066044c3fc87b50eae1d1c32d807b00fe1a3c090851f230204cc1338b97004e2182099c37b00f236b40ca8a2f027204cc5878dd9006d0ade15481130f3a020403d83fb056e1a3c16185e908f50b0e3ce808100f621a42f6847a856f1d1c12082c308120ada162c1c110a10b0e3ab91bf0e8e01ec03f8b9710a10ade0e088688553044c1bc9165014600cc08988010f0a1d5c15482410e2a048432a83290ca60cf42cf8dc285531d5c12887f90f6a0cec8df863f04ce00cc32d85e91c9222aa133c07d010213f448c425185de090419d8329023216ba0c7c30310f5044e3ce87470066196c040807b00fe063c08982510d1e21a42f682c308f21f8418784a90d323dc449542518eae1d1c12081c1039721348df88508227020403e87b503961d043b581db0482044a0edc0330d1e048448c803b02e5044e3b587570e42076c8df9105022622c47ea889a83b71ed43b580a300f201fc446887701263e6c033887a83971d5c479868f0482071e44091bf113d070603d807f21a9063e0ee803281ab028c1da829f1baa00ec0c740a381aa028c0198cdf036a24220dec0330cde229206ac8d9006603540de866f0a9a01a40e38665038236bc1ac855d112e23e48da884a838f00cc46c80690146094c49585ad06b223cc2718680837b03540de41c180fa020403d8665154a174c6d791431ace355468b81110a0e0f020dec0a311b200cc03c854d117a22c46818cdf1211035601988d9014601a48468cdf0b7624241318d090bfe157c1298f8715fa3662051c8d9014603520d9c0811b6503563fb80d504821d5c019854d036322c48df888c82e7223488288cc81ab01a401940a381aa028c08c87f7110e1a3c12087b50eae01f404091bf115645fc27e40a38ab204a4332887900fa01ec03f80a302e63e2c0d882af0a0e34120d8c1730d1e0a9c3868c711b3905ce09480a30ab22acc2ef809d1a1e1814301873d257618743468dc6822701f403d8831193a227a06ac0b90fed024e03e8081012502e63b5807d00fe02e443b835f10f502e63b591050eae044c44d409391021d044444033817200cc049884d0066024c4288033012605cc3a587231fda243c8df863b1fce090442c8db910d1024e0b9807d00f6024c0d887250f0642a2049c20f02e500ce019883d01aa243c0d98093058a221c0de88dd0e96083c391871f0e4a3fb48348783220a232c45588b30776047c1c184eb225e494c9348ebf1f7e071a0dec2c511b20354487807d01021d2c107871f0e4a3fec3c18c8d09f506ce0498033058a01f4040807b0366222443e882d110212d41078882836705cc04982c5036623c446a82d70f661d2a0d9c07d00f632740d9872311563fb431d41b380fa020403d82d883274414181418f9036416206ac09300660b1406a8837109621040c7883081ab2454049807d010243ac16280d50e961c7c7fd8d5f11120c4c3918fed032623c409291d11155064e04980330342090408dd1bf11550356049890f058a01f4040887d11ba19846af87bd0f761dc44049105117e0a7c2f488e10b3236fa049c88701aa0b1403e807b02e6229404988bf06f2459446a8c9d024a315a049c173121e024c45280d50cc60b1403e80810e96083c39187270e4a3fb43e68783116646fc31d83bf0776047c120830f070644bc291882709c236dc4618379198a0b8c28185011c9637ca049c8a502e6024c48782c511d21d2c3918fed116618ec08f91f711f10356019883d01aa01f403d874b0e861c7c834910510ed03564878033058a01f403d883710fa44143b78725193a06cc8fc88d481270b1401980d5106e046c03e807b22ca235404988bf10fa0e54882409381aa0b1408d916511aa00cc41b869900fa01ec08c88e10bd2024a06ac11b0d32243c03e807f02e61d2c38f87271f4241a46d581ad01aa064c46640d582e6046406a41ad8cba36f20c9c6990cc633142979165121219c40c9865318aa1df42f786a322fa17a44584193853e364c5e085070706218c2f14173806620f208dc03306f202e441e80d580fa01fc3a5871f20d236ac46340b9858a2362049c3cf10f900ce01988b90066224c019809310de00cc05c88cf058a239401d891d031e21fc49840b9806601f403f914f04822f2c2f4868f124d024e162803311ca024c4678385259d024e1bd80330cc201f404085ed0126247434d8e4910123fb43dd91c10e82249c97188f481270aac1bd807900fa020403f851d032a024c5b68b6108c6176c15282a70436064c2fd82b6812700cc2f682ab065619849848fff1fda047c8e0924503b64b644934033858a493c01980b901aa046c875809300fa02040598173031e21d444b88f90cc217b47d7411b90c222ac444811b06562a320c7c38b00fa02046af908b263505ce03e88bd10a2227c29385ed0159046e455838b124103563df80928173024c1bd80b90422237205cc89d0066215c049807d010221f405c88d50e821edc7f6920c81730dec28f87ea812702e4049807d010201ec1d588d90236234c44d838b01a9046e04980b911b20eac331807d010201ec0b988bd070a388c08d8d5682e7024c05c88d90756) (ReplayFast.packedGroup 6 0x20aa03ec16900fa02bc082882b043e02ec64d837f1982025c57f80ca820b02bc64d8cb1103e1b1c326905718cd02be23180af0f8101f665d864b024201f45a68601223e153c1d0906d1df901f60b4882b06ee0e7c739807d243614cc29886c31982371c110810482d305a44a342cb928e174c25b811283b718cc4a640678ba2485c2e88067128e0b2c09c81da85970b2c2e892168127302c04942cb8ba20b2c03392f1128e4a1c0ed42d982d6094473542d78756003c96642cb8ba2019c312862b05b20b5c429809d182a1ddc29c870d087a2dbc00787f31c5213b434881710596349a16cc5db25750b5e2e8921700ce251c1d580670ba2076a033c55905aa05342e9857d1bca0eac00782d7029a174c2bd82d525023c2433c8f3d1bca0eac007843d00ce0eac2d38ca085af18ac77f809c85ab174c42982c4858718943618eab0d810aa633892db22d1097e1bc8d4d1e3235e45f7416986420df47eb90230ba6330c552933309823d5c09981690e7a408c1be908104be176c28c425f840e04641d9416986fa408c1588caf02663f5c2e98cc30222125c99984c1060e3bc40b4851882d70aa454a825f02d62b1c50982b7159a1a3c120824d149e42c41a78ae100023cdc13b814f1cca29da15bc16b158e1744161824114260adc52742c58ab227ac65f42c382d62b1c60a816b0ba22b1a160c69d039905ae0b58acf03ba493c566416387160cac3c2875f0db60ee40b191be82d70aa454a8a4f07161a6450981ad0bd215fc36d816a856f0aa454a8de512be2b3a12fc25f158e2704509824b056e0aa454a8311142617541548a9509da3afc52791d9159d0ade509825f158e270456685eb1445097e4e082b712ea19941548a950622293c4a38acf1c1a097c790877f02121d5c53b92c514250ade52782a9152a083c1398a1285534994133ca13159a0aa41338ac6855307745664273a41a378485442678d1e09045278ae1187e3cdc2718409155509462c387d484773dfc2a18e5c83b7003c95d40e981d218920e5c4eb0d21071e1298120804f009c38341c1804e0f920dec0271c1506ce01386fc8363009c85b4193804e1f2a0c7c02720bd05f63768be482e742c411d4169894e42ea0a4d00f179904e640d8188826b3944190883f150d03562288169089902e656280a380be028c9278ad5249e36145bf80b90472035205cd24f143a09246c28b7f159a354455989c90c0e02e2051c5d3246e028c20a40d5959a0d3c0288a5880bf017c06a81338ba60c7206ac54d12360354139812081ab0d6410e854d14aa45ec50c832b0fee1fd43ab87612422271c2c18817195e2b4c0a48a7c80bf017c0ee80d50236286206ac1dd01aa29f408dc5d30227180405840d583ba035408982410d1e04842618ad30b822b4c336869d0d061c3c3fb88010b461dac3c28381235a2952089d0150eaa41a40ee8135157d035654d868f048240540be875480bf21fc06a85d300bd035633f8d8516fe0d3c11c81dd14aa014456940b9a37e404a051cd070eed024e64a8cbd0b1a3352040c5330d8d01fe2988533112101f6839915680f714c447b40799efa3bac13b8f2a80cf10e430f91211fe5013624c90ca806716fc8d0402b86f6065451785d30ab2036c31982f0804f009c3fb803319be242402688a50cde3e7c34185c3005624ac2e48de8805700cc05180270fee229433786830b863e7c66f89090abe00ac40c877f22fa097c2f78c5510d21724938404d8066009c3fb8cdf121201e45bf402b804e1fdc3bf87630066028c015804d11a6226c43d832b19be422441c8908809b009c3fb87630066028c03f88a50cde4cdc3b482770d0500ae01387f7006600ac84685bb00fa01fc05180330cd644442f780270efe0132015c02b0ede1c9401388190146226c8be85ef0fee00cc84681dd0e96233441a85bb0ab2362434a80db22da45ac033402b804e1fdc01980a3113642342dd881922fa17bc3bf802b02e615646c4869501b645b48b5806723c220d2033c0270fee00cc7cf84e100f22df427188c28057009c3fb80330b864232013c067048202e403d82e120e204cc0138033024200ec04c81bd0d0a138443f80a3076a00ec159830f06f20a7c06a85ef06020ec43298141121a227c01588f880f71dac051807d031e019c12081330172009c3b58757006601e488288c3113619bc7cf88b30d06138408f8f3902e60a240df927680cf01ec05c875700ce21dc12881b080cf1d5c03381c70172009c019866f237e1a0c2dd8267051222342ac8119080e160203dc76b0eae028c03e81930225019e09980b90f3a1c8403c807d00f60204049803b00ce06cc4468c9d1085024e3ce876b012606cc0b940938172009c01980a9121219b427186848103020403e87b50e8213143ab811b012504ce040807d0f6a1d0405c879d0ed606cc0ed40b98e8e02e40e08132817302e409c8859048a220209cc2410d1e020403e87b50e8209043ce876b0066196c09081b310d205cc48c85ed06f614740ca87e115be1aaa099c7570395044e099887a81731c84019826702720b5415480b90e42099c019813905aa0aa434782410eae1d1c08991bf05890aa6051874b1085099e6758027120600cc8ce885d121106c601981dd036104e6051874b1051044e42680a300660b5416092e51119009e44380270ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x22a208ac66503f9039e003859681c7001c31585cd01c63f6c05040e389c2199c33180070c5617341cb866501aa16ec313886b23c6113c1fd816b025a0e4a057c2751775028605080af15de09d45c340af84f63a0a050c00715e62e2c1388ba2808f001c33286a7045a011a043c1f3091e06cc457407f9c363d3c0b84071800e09e413b8af280bb162c56640479aca094a005c05d0cca199c93d400780161a9c32493050106006c043802d1ab6001c97f400b8016011c09385cd04d5011e0388665008e094c6ca800b01c60664038866500fe011c12983c702b201a433282530cc6143c0578b8717220d0c5a5407f8cca011c129830f026603d418c854716e501c60cc800b0896011c03f86650332002c02382530c3a112c21b80e30b76190c33183c702c201c436184ab014e03d428787c3170101fe332866701422f942a68f9880e306641e380e3001616ec3248155088611242258161004e03d403884ab0292185a013cb59170230745dc8bf7181a2d041a180e705ea120c013407180e20c3c33186670c8e03d41cb807f022a29e2093c64525f5038e0cc83d30016044c0718af48227112c0ad817c81c708741e583d30d4a199432486a70cce038c5c686bd04a643041098d27162e0aac580828b0d9e06ac5b240e387a6002c07a8be5087e10cc2228bdd17be2f8c24180e304e20f4412d800081eb19943318667072e092406acf99159102be332866304a6143c0508aef16e605940ac8112801702bc00586650c8a190c33180d5008e094c2878b95187a16d407a40d5815e035207ac663159a498495640d5808e05a2057c0f50016049c1fd866700a2306433281dd1f321a143fb87570c8a190c3248647043203542548fe50a460a0c75a8495142229348d9920d12e626fc58f80af0331035633380510d4a19143538451089a03540b68b7717c6151497d8be705e2062463783d71d210866333866503ba2aa2093c6670cca077455486670cca07747cc805118321a143fb87a70ed619243538647207e133c5088acb149a2afc08f812512e608a45b88beb268a29d207ac6650cce014400580bd017602fc07a80fd08aa114427083fb1832077434287f70f4e2aa433284cf1422047c0928bfd12e5002e0cc86a50cca190c331864705e6011c172889104a6143c10c8b73187a34cc0938f691a9e2e64005854517390bce332804710550bc63228fce85cb033c05f8f348507199433182828583199432486a70cc62f6c5f3919104710a0e76781dd0fe106ce3cc81b2814319943318253014108e652081dd164d06660238e910cc60d3c332866704a62e34287898d224a014494380a707162f6a0b4c6650cc616e20a4c665188904ce33282531d1d049e332804704a6198c30f882b159a143c5c38b9f0b122e82089cb4b024e2cba078d1e1232644d2065c199035901ee0b186a280bf19742f591dc80b7075443c405184ba01ec004805f0596032c0288a8b12de2ad410785c10cda2ec465a405185960024065805b0cfe01ec12e834f236a25444bf89651b1609842e0828300a225741138934819701ec144405b801201ec165825d00be18046c282c30d8216ec291805b0cda0a245038c65211d031e19a8dd880f700240ee82cb1b0a017c30082c30b762dac03d8b21060a34247ce86830ffe1f2436082071cd23dc425485231f32152203dc05f0c021b045b582071b0a49f41bd80c70a3a06543e080d300f63dc42aa80f103b101ee28e807b09e5031e065805f24fa00240ee82cb00be180436085231b0a0b0c2dd8b6b0706196c2358f9d018e1a0c3ff87f90f92138c2a484a91ee20c3c81a89af15361a6c98440cb807621fa063c65b0d061fdc3568b1d0fc21a6c05c409793f6277c6bb89ee80bf032c02f81dd05962aa202fc0cb03ba025c08980c700be0b2c0049197149a2a4c8da8c3f12e6163c0a440c7801219a4325854f05960a1c50c89df13f61a146bb87ff100227bc3e487850b1e031c4a0405f812e032c0ee81130cd204cc8d986850fee1d5c165805f029e163c0a48f30829f04848d3895082930904090864b0a9e0a1c33486850fee190c6dd8381029209144d441499aee1d14436413380121eb400486430eae1e9c265812505962a6c4b2851d0b1e3ecc4c68f3082270b2c25a80090cd21a143fb87a70f6a132c5498a11096a049432586010bbe116427e84f70a4629341a48e2d223e0cac93a40cb819619dc50a40cb8196046c06584b7128d032e06586771591032e06586770cf62b342f481d2820b08f434f81d2819719dc52840978c96025c0ee854f1f32174c8db8d990226251c8b5814e812f19dc528867b159a0e5c11c8051069e04cc5598ac914f216fc160407f89c20c3c33f807102c2136c1cb811514d50026004814d128e00261d1800880fb43040344009838e0484004900f1aa100260b4807d0012025c2d6807f0d721f7c090407f80fa025c829807f019613846ed831d08763dc2065c07d012e414c03f80cb0b761892065c07d02d215347de86810ffe1f2404b905300fe148c2a484a91ee1025e03e852302d20d6404b854d1f7a3e648c5868104161ffc65787c90d7e208a057c1491981002628e837f00fa14cc2988009012e40ec8ab8c6719621b0a04bc1691055002603e821f02d2025c00486bf0a3a36bc32285df05fa37bc4154097863e) (ReplayFast.packedGroup 6 0x198c292845d04090056008801500c600bc00580070d4e198c0aa807700e220bc45b83d90a4901c60318011002a2d0401785230cce01442f791451bd1018e0058447089600fe003862a805f0044005803f02da199c028800b0cca198c0b08b4101aa00bc501404782c22d0201fc011001605b402386a50d4e047c0eb803f023e002c3328667086210f40ee8e1b1f322d6459d8b81184a30040e487ec808f00440058015008e112422380630022005433380510bde002c00386650d4e198c14481551f32291c29291271f45018e35286650d4e198c3338b411312170c06a40478022002c0b6803fa17a2e0c60e402f8b6e37a200ac16100150046005800700220054223862a802b00445f480071786002c5f280f504ee0b345c640118016112c5f2844917c6044c2a38b768017190c00a8b6b0c9200bc353801506de00440058499000e42ec1ec803f008e2bda00ac00b002212c424c8645040e23ac0dc4011805e002c35286470022145c03140118016001c31384a7011201c4043860f0a66034c0088007002a198c11090f9069e2f0c13a80008023001c043862700161afc04484a700e214cc30780d3002a0044353866301fe0f646cd844f21f20d3c5e182751869021e00386270016308c00580070c4e129c29186a70cc642ec1cd83d9069e0b02038c00b00c714d40038f70805f002c17e802f1cee001c00582010c4e26147b88eb8805f39dc017800b0402190c24c84b10c362ce436180a4805f021400580070c56189425883070099005600a84b1001612643228063005e06e2031c06300e2001c00586490d4e464410381fb15ee0f6401f40718c8a2d345bf864500e1018e005864500c621cc5bf807184da153a031c015008f002c24c8523000e192435380a50a6a0fcc85d8189040213bc1ec803f16f22d9c023891317ee2cdc0b282c0808f199c3328663025a03541cb81dd0bd23e3c53c403f8cca198c11c4015800e18ac2e68fda8023004400a8433160a10bc581803f0a8e2baa01fc00b03f6004400a842f0946001c32190f908ba08840fa839a802b0044584803f00e22bc2008c007002a10bc312801117ae09fc13c8b8b05462e8a01fc007007d004600a8007085e18941408010807f2c343124015800e18ac3138665022a2c3443580a0802309d413d8bbd05462e7a005c0b5015e018c003800b088a04cc2228439085a05640b2801505021a943538c11180a2d740088988802b001c5e38bc9169e2ccc008c48f0029002e03180af000e199432186630cce00fc00886c501c6035400586250b9a10ec07a80e7008e2f1c5e28bd907fe1abc557404780c2038413a8047175e2eb45d582eb010d011e003826d008e0e345c98b91010e2e52073c00717aa2e7413a8bbb04da011a005c063007e038c057861b08a6001c00580f517160a045cf40e380c602bc0038bd301ce186c07140e7984a00fc606801117ee001c5e980af01c201843128c290b9a07042c68bb904da011c07340118c8600fc03180af00c2001c00883fb08a6186c2e686c1024e30945e98c0d1852124c07082ed028e2d640f881b31949051e35286471c36144c14141278cce199433180d501ea0ffc2f486630cce05ac83e8aac8023199c03184af096202bc0038663024e051c58d81490c4a30ac008854317090526003843b01ea2f1c13a8b9320562eb20a3cc010876309a093c063095e12c405780070b7620bc312834500220c3475b81ff024e0a045e94127807e16ec22980630d4a199433383cd015e12a4353866301aa0e5c2f48171023e440c0d281d9011611f43cf8fed2022049c5ad85431691049e0038e2d05022d8a01fc0af00c6001c212803f024e0e0c003842f0c4a17bc33286630cce051c61380d507fe2ab402883ad1bd1051e003842f0c4a12bc258882f00220a045ea8bd30a862dd201fc063085e02bc003803f178a0a045fd403f800e018c21280af024e018c057842f028e07cc32186c500c2001c33286630cce00fc0a48c2717ae035407082eb07fe01cc55786df0a52064a0a4c0070cca198c333814917a603541ff81dd1559052614080ae828f001c099cbd5050230aa093ce6305022f1a071c281184d02d6057806317ce038c5bb80b50a862f9205ac0070169038e0718153028e05f2071cbe716a202bc031864501c61384257817702ea12c47e28b171dea1b7c8278c1b0dea2f7c5b2842f0dde35e2071c063015e001c5f280b5978611141408be8815f2c1c05a8b05025a2b9457a815d015d02d658380b515ce07c4031842d08722bec57c848f194a1e547e892e91d462b9205acaf5160e05640a88b05015f150c575406380c6038c003862b015e049c5ab8b59086610fc5aa80b516a5049e093815902a62f9c5f1854516ed049e0718c1d17ca05445c140af80c6038c57389071609018e07180070c4e18ac33280630482403c12990c1061602bc09381490c0204ca0a4c663142a199c55680071a4e25dc0928ae5166609d45984133800e189c32286430c921a9c33186471d9e2c7c75a84230bb64a52093c5ef0cca19243338051024e284456586f71f46393c53a41278bd241f42ff816a815f001c58380af17a904562528cc680c7001c31385ff000e18ac03180e30c4e1a9c050826d161a0b6c073843f022a2bbc5cc8b9d17162e245ca8b9317a207c42428d1b20ba)) (q (ReplayFast.packedGroup 6 0x25844fb808f152d019608a89ad152e27dc7a5868f04823f540328e54822b1a644fb85ed008228e2003c0070571044e0038fb28213001c2d24103800e36ba064c007019103fe0038dba81eb001c1e040eb800e0422073c0070785038e00390ce81c3001c57640b9800e21e205ac0071f9102be1d580a58b4e0b62051c4f9241e152a043ce3b1bce13d471c4071a14e0ab4957405d80a22c9c02987f70fea20043ab87610f0a3cc402e8a5d1e2e28ca02ec3b904de3e5a029cd231649002e2d4800a804b001c2ac80db182a4aec3868025021204ec23182cb001e00cc9448e6680671564377877710a624bc3158775087210f40ba4025a5760b2c1d5800e802b009400a926500ba014c4fc8053147602e434c8015006613b48058f290c9a2a7492d8a9104790176029801524ca2a6a029c07100ba014c00a407180e201744ee407b8d3216fc3e2407180e200cc1c0807b0b0a05cc2df8261002a028c562838b00ba0ed402180870756206c14f8a0520b217a41ff85ef01f5021e2ea8eee80f7005402e8045143501c602e899301462b1402e8f79247901760518ac500e201ec2f4805c80f71a64330807a80e3017400a80a3158a092401980a507f60ffc8fd8a4480bb005403380b923e201740f580b880bb017400a402f86560e2c3ac402580ce005605c8087002a0aac0318abe802b021c55f8015005e009401985d31faa15642bc916b069e02a451882f714fe000200ac02f010e02bc00a8abf015e01c405489dd1b16286a057c08700e2009454d8a3b015246a454e402f810e018c4e34015871201c43358033002a4a848b986d9048224da00ac0250d5a0d441d58015005e1704038402f810e01c40128ad314ae174c0bc834f005e09dc207401587120cb404380711a120a1c957917320021dac120877f1e72429c52a826f0029021e0ee8070804b01c42a680250d1e053481285590c660aba012c0711056009453e891b00b7001c02d4025943201c4415807100122b140198043156201a4271802480e328740388ad50492021a052c5e90d3202862b981e50359021e05c807115aa17a450e85e714b101c603180331faa28740318033150205342e982cb153e15e460a89251589018e2ac81da809f001c6624033941e018c0388067006625ec1078a55009e2b143f88846809f0cac033891b0cee1654569867504c22ec438e403381462b1434c866100661d7c6de40338bd200cc7f3894e806701c40518063009e04940518ac50d32198435186d10f0a1f4c0518ac50d3219848d891e1233213ac794803314ad013e56286990cc2018c459820f19ee1a8c0bd872722c646c47c78fff1eba0e0c027406380c601c40228a9d00ce2a6c0518ac50d3227e42df81cc80e3018c0438a9f00e2018c4fc8963011f46d46758a8a810f2b0c038808f010e02844ad91b519d629b2050cceb011e048412080a112da138c61f894e81430b2c5628699168e46d416a9199136a46c2047c93f00e227741658ac51ef2211a043c087127e2874107807106a2046c56281a313b9021e19680870482023c80a87570efe1d547d0835100e2046c56282e70ded023e4be820f0eb20e1452c408782422b0a038c063004e0a2452a406380e2018c043828914aa1d742dd82651e09021e038806324ca296456a8087000e0df456a891f1fce1d7c35581d5206606b2043d265139229642f580a3010d01c6031807124ca29640a689c90b42251c043ca7b008101c60318121048201c4043855d15c1021e45682e880e3001c0a681210a4221e4047813c80c7499450e82891432018c003814d1116048429088790279018e44582e880bb019c52a405380ce2862027c329146234ec4d04047800e1aaa013c2891526009c01fc121038e18046c284b7007e16ec161856b0c964bda01fc12104820a245708a10804f00fc0138289024209042c28a251da62b8201fc03f008e16ec090804f1a1217fc1648624809f04841208289004e013c4c18047139e2b6402987491fda46fc512405381220832027c03f0b761ea4023c289158d00fe3ae802705122894510888f16fd009e01f8847004e00fc8f08289158e1e043fc8f9f0d5a0a2433f8d090fe20354700822f024100fe1448972804f1704013402f86560e2c337871d059e3e5c2a186db23f9009e144866f0d061fdc40087570f0a47840a78940802b3e5c35987630bde057a008c3ff0ae5002e7c392a2800f002c008800718590046005801102aa05b40b0802f002a112421b84431676009c0238b59183a3004612810300a5009e008800b005e005422481672179005600a800b00221a9c0b0816d0d4a26240968c26802b002c00880270cca190c0b6804f002a191433186670b7600fc21885b500ba2b342df80d4805f002c008816102ce018a013c00b000e009c223844b0c55009e017812d00e200540178593023e004400580070cca1a9c3318b9b184e112421b8443183a3034600850f05c60b6c075816702aa0c1c5c08b5903c6040c0298c25116e009c2ce8f0080e3005400386650d4e198c2dd8071010e2e6c02e850f1f0e0b6a043c12d005d01c60058431007f16ec01f402f802200bc023405d9772309c32286430cc630342da805c808f002c0b68046805f0044005816101ea2cba00ac0110016059c0178015023e018e0058077002205540b680070d4e) (q (ReplayFast.packedGroup 6 0xb7c16d80551eae045415d40ab852202ac1be92930562011c7eb814d03aa40b2055c0bd01760a4414f83b3015503860a680010bd203840a6800103a6098c13341818ce233a40d48818824f083c093400180022b2208ac0010229039600080e482fb000414241078002041a0bcc0010da5026e000809a82ef00042874175800226aa0b9c0010c1505a600092ca82c7000453d414f80023b3a0a4c0011ac5051e0008cf282830004676413d80022902099c001151d04a6000927882430004473411980022ab2088c00114a1043e0008a788207000450a40ff800229a207cc001127103d600089fe81df00044f940eb8002278a073c001141503860008a4a81b700044dd40d5800226c205ac00113a502c6000887081470004553409980022a2204bc00115a101f60008a6080db000455e406b800228da034c00114e1018e0008a2880bb00044d2405b8002259a02cc001130d014e00089c280a300044cc40498002251201fc00112ed00ce0008970805f0da48c240279c4e3dfc27a8f72804b481c00a401989720052004c02f0a86497a000c0270012014400080190066283200ccceb009100060248ceb00320024029800123d21fdc3ab80490d1e09049508051004e46fc5164001809200fc2e0814d0001006602880490d1e0904004802700b240543af880100a2012401f80250d1e0934004805323d2337c00c8aba80b333ac5394051809200fc0a680010b82014c01f80490ab200943478a490cfe0d3c2bc82c90ba636642718162800300fc024855900a600943478a490cfe0d3c00080090af20b2401383ab146a3c7c13b85d31e990126012803f0702009c0248fd70642040c034807d05660aec6b2809900b20a640cf821f042e2112024c05303ba012400a80510a4e016c2e08f0314b607ac510405b8092005402881dd004e0024593915c80a301240ee802700121d9c0298add150a2894769866d19be0cb43fb87ff1d8a1c3c3da87c9023e1fc400a800903ba014c56e866d004a014428f8ab909c601ac4014051801207744968015007e0094028806315710146012803f0702138c25a80a28093009407f803f807e002402981dd0092289476983908093012401f802700a60774028805b15062884196838f151a20ac550405b80a2012401f802703ba337c8d487f71cb627ba028c03f004e014c0ee89df1466449452d85c12541012601f8009004e014c0ee89cf0992272a01fc0250252053c012400980a2002401380250de21642013c02506f6009c15f8050804f009c0128fd510a600aa013c02700a6077433f803f1056094c1a7804904da35fc00091e9100205241308a4c8093009c01f882b0cfe00941a7825303ba0dec0298f9d0092195432780e11afe327c6c3844b0886011c695877b0a3a26e40a3404986f60db41d8837310360c340ca9058807f009c41580250046009c978803f054a4bbc60b8259187a0c3c33f81dd00a63e741a78c7523d202cc0758801028e29bc3c28ad90bda04cc94289a2807f009c978928725de30f4012837b06da0dc41298653032a17842f281b90a76187430f829301f215c2013c02506f6077414f802706360c8419183b10076194c6b4814118aa06e46838fb70bde187430f818d089a0dc427083831f462b2a013c29f20e2012401d82ba804b00fc01281210482214c01385d319d60b1402d8cdf0fee1d5c02e405b80a605aa01fc02700a607745638a4d0b821d72013c1dd004e016c4ef803f1449016e0138053024242c4012806d00b60b2c4f28a271b160534500406d85aa009202dc0530cfe27d41198009021d009e02981212162009433f802700da0b5402d406d80da00540138053004a025c4a1835b13c101b601380531f2a009408c806d012e250c0a685d3016227f42f78c6c812f337c8d48801127a1e140a68c7f13ad01b601280270232014c09090b10cfe016e119806c804f04847fc802500a6077451089df004e46a402d89ee80db00040a6834e8067014c4ec89e923522822012c1c719d60484012877910a604f496684630ab2014c38682cb0cfe19f46cc85d30222101416b80b50a0a03d4073803280bb46fc80a80ee804b017433f834f0ab204846cc85d319d61c3413e80250b31017642985d3154a0b9495d839d001d014e02e805310ba0482029c0531169017602980db04a6036c0ee805300a219fc06a8069024234242ff81b50b9a0a1c7c38d3319ea193411480970ece017409940538a5e098c0da85ff01b6077403681810abe34fc2f085df050e3e1c23285cd0b6605a401384dd1f32014c3fb876b00ca3e6c53a416983ba2932036c55f0012014433d86110f5201b435d8df10b6210a46ed822482c73d842208c8481b7157c8d285c51a12036c05490b8829f0b2c2e9814e81ff0e0407f415f820600520adc511002905661fe801482a7062c482414f982a214c01582d680c7147c27481bf05663a1c7e5402b8056018a0a4ca5b14422a840b18adc828f005434d870e827707e44608b10826727ec51e8a5f1eb226ba096c38317822c9a093c1271eba481208ac1a50229049e15e91630e461c947f68783067e060c1df411b8cc2201a08acced01fd023e4cd89e5140213c4513406580ca01140b589f7011e2a4c2f481d31471023e0338065952e01940ee8a9280cb2a5c46d806515320ba4028406580ca) (ReplayFast.packedGroup 6 0x40a03ac09b0bde0454058803b014202cc03a80b5004a149c01585ff0002099c1ff86710d6239fc40c409b822a02c404d80a1822a00ac0a3409b804a02cc03a84b50cbe045401d80b5014211646c4800101360142050c5270051026e08a8565028e009434d83ff02ee028203cc5510c5e103203ac03b022a036c012869b004600ac03a80010542099a03ac03b00da045406d80250d36008c0158e8d0002155c22c85270bd6039c12586a3250600a2012c0790049008e6a98022804b00ec0268025011202dc06080c3018a31bc05e4025809a00ec03a8025013602f405284a71a5101d61bd82a506e60dc43298658804b013403a837b018e086c2fd8191161e00dc1b980251d720c9a03ac0750106029208ac03b026a0dec095817b1faa00042f48011022a1a646ea81030bde35f408d4115822a04d603c837b0257004414f8370822b3f54000837b0d360a7c2f48011178237541b883290c0618140c68187015502f603c804d01790416031812500b103de4358e6e812316ec04880f70cf2072a07dc04b02b5002e7468d092036002c6a2409187f603dc07d84390816100c2588001087a00ec2548105179e045c08a814704a604ac34c8b1500b2024405a412b8cba1e2405087a100a206140244115800a045208bc0010492040a08ac82f0b760d3c08a803704ae32ac8248d4d1f7104561a7803b0062045408b9129245d045e41785bb053642fa08ac5bb027a0eac74b822d02dd041621e8105069e0852082c00501660dfc796880e81f7172407bc0f704ce10242df800081ef03dc2df816a81ef16ec21c899d0cd2193c11184af087a019c07b8b2b01f601940b58a1112e60e2c130832b20dd03ee5e7803b15462b74512898304c20cac10782730e3a273c1c18b27009e04ac69d84d500fd03de0b5806701c716fc52640e18032012c26c40d38a4e025a00ac513002902f628a8014814b145c00a409b88c60052045c19b0029020e232801480fb141c00a407b833a005203cc195002901d625f8014809b147400a404b8a36005201cc0c505c90026224804d056e111c02a804b00ca1a5c0b0843d0d22193426d85ef0012019c01d8039138a26fc03d89b2807300e456584f114a500e634c80390542293202ac44700960024348864b022d0136794816d0d25012e2238222801311240018e7d02da088a001c447089203dc34880030012192c327803b037604fa004c64f1781000e2248447087a1a447949261086200ec1d58067000621ac1fc80a50c3e176c02a40038892111c34b81670d2201d421e864d02c2136c3348f2924c200ec1d580670096002436b85a70702000c291839b0402347c4b5897912e617a4659400380ce019403c8003041e150c4b5897307fe3d92004c4490096111c34b815502ce01d407b81610d22192c3278f2924c212bc01d83ab00ce020c84e8f451ba6084494f81c3002a14d498a8209006e034c14a823f0482169c013806502d616fc03c8acb149a0024508404b8892111c218861f1e524984057803b809a00ec02585bb04ba174c2ea814704a6099c0008177069e154c5c78fcc80772acc01d404d896e00ea025c03b1a9e12dc03e83a701760334060856b0c3e0b0c363864f009a0dd47ee804a80fb01f493e864b0ddd01f62b5841501fa346201dd24f007501ae196832b00d500ee165825d04ce00048c485e9007605dc002824901d603bc07a869d1b1900ee00085e904ba099c67780010bd209741338553007603bc2df8634807700047f3901500d5004600884b7000a4a2409c803b0166450c0d0403b802212dc002881b053e0de409582e10762194c1b385e507fa0b5418b401180220bbc00084b70bd2004417780010706001401d869901360924031403b800a0a7c684826700220bbc1c1808b007601f2045c001227e16fc3e2808680fb0a7c684826700220bbc000855306f20b6c18d8383000a0ec40b4913f0652022c03e817d20b6018a008c4b7053e0e0c16a80050482026c00085e90021026e34c863902c6018c05187590076026a008cd0904ce00042a98241002205d42b940119a12099c0008553048244fc00280e1017a004454540e18aa605cc2b940bd9a12099c33885530482046c7e686a31bf63e842f78ce918aa0054329803b077a1852055d1cb00c5022e00a814f025205f43f24087951646c401940818bd2000202ac2dd1ca64272002c0870952098c13380ab00aa0a640c18081000a02f45bd804301160a7c0a680010b7e038c070824907fe15d2071c1490aa605cc2f48d90810f0c840028043029a000413182670c4e18ac2f785bb0bd2021c0b980fb01d5021e0a680010156015414c8183019e0c84002828d06fa011c05e8b7b0c4e18ac2dd85db064e045400a81c301c6010c0708249176e095404340058156015414c81831f5602f45bd80ab00aa0a640c180cf06fa011c7eb8775027600145d99333089207442228170800b01542ed85ef01560a640c180cf1fae0df409a826304ce0204002826d167202f409d8775064e0e0c5bd814d00021974190818b09d205b40b281930a3212cc2f481ef01ca04146fd806283270df429080468317427423840bd8156015414c8183017a02060678fd71aa21804658808083073f5c42240bd80aa098c120829f04ce05340008103029217a42df856e80ab02ac1be8321029a)))) (q (q (ReplayFast.packedGroup 6 0x22ec11f8015004a0d8c023404980023ca42ea80191866093c084923280870584020d1cf000100e62758000805f13b4000400b80162032014c0290076285a014c0290057009c032402993b6000427388470a46149c0ac80e102f6047c0784027a4ca0002004c0090001008e68c8032802709ac13480cd00620512001c0010096004475f87050d2219e4327864d0d2e147c354822300ce00ac001800902ce42d43158023046a0ec41d580131cae00a451a400380020044348864d0056000c26a86a900ce317440a867924c2012c75f87050c9e147c111802f179e12bc2588091036e109436b831b0c3e01fc01c802302e2430451f8e290b4e009a01cc0011d7e088c12f80ae80570004008806704a6012c28f82231d7e00ac39c8039005e01042298091036e34bc7548c8104623aba020c0010446004401c802f0d2219e4325804b048e177c000806704a6498430f8c32805f000400886910cf200ba01cc001001201dc85a8e7a805f188c22a84a5117500a62df8b26804b00041118ebf0756114c04885a71d4d008e0008003102a008c5e7878d0baa18aa011c0010baa000c201803900021a4432786a905c620544779047009600ec38280671e52000c26a82230f26426401b8143023a065c0b8802f0012004c72b812d0b7e28d2001c4d709b634ac40a80230002003c2d5804b0d52088c00186d70c3e1884348864b08a6091c2ef40238002136c008869702c2115a008c5d50001003e0338001800233ac0074005810a0222000c011000a0094040800100a6043c081809b02fd001600280290022000432e80810d321a8c3a68053020e0b1a008c103002201040218023021d010e01d801100860012014c03b012d008e01d8149000a000432e802300b217a401440238076052400280010196008c0a085e9039d001600280648087025c1c4810e8083010c007403f80321642014c6a30ee21b447f681a707dd008e011800500ca1a640a380010cba4772011c699028e0014000865d01aa46c407c400580760012005c4e90976221409b8796800b003c01485cd000a0ddc746800b0046011a002c0052312010401f8149020601ac04640058052003c002930e8083003c0028029261e051a01fc00f000a00a405a85c9000a000434c8051035a1d7c7f3805c805300a42e980290eee10240074033803203ea014c00104ce16fc0148005028d00a6007800502ee00ec13380010aa601d47e64023848e012a010c0cd202d003e019802902be00fc0198023005201ac01d8149227e001400786d11fda0cec1208177236e1544010403f81d600cc01180ef005200ec031913f001e20840af4033806600ec00780a300fa040a019c029000a00ec0bc809901ca1a640078041020500a608180650052016c007817f227e1a74403906910da1dfc196803b012e01c40294029806600a4024810e806700cc007811901da00fa02dc09f001e019401d80110292016c1c0813d039d016e02d809500c9016e01d80110292019489f800f00da01a40998083010d00ce019805b151500ce01d80330052012402d806900da039c196838901062a3406d4083807601b41c4800f1275016e1fd83ff1b3a0002024c37b00b500ce89f803b001e0274019804900a6020c05182451931020e01d80990d32020c01f40498076018c02480a100a1028e34c80968067027489f80db0066003c01d806d01431a643f0877f12a5027689f803b001e00440818149013a01b403480f300650276008810f012b003c0818f8f007600440a48103001e026409283890282073a02dcda50049013613086b2801f003c2f68052801f027c00781a50076001400880950205003e002800f013a013402d409d813a1a3c040409d8076090404e80590bd200040818559015240041548266813b003c026c04d0225003e0028011021e00ec007806d0bd2000408185d301b21ddc60a814100b20fec12080290af2133414382d1023e45dc8a7400f801e004409985e90002040c2e980a9182a099c120900319d1003e0818081035e05042e980a107060e24007812100b600a4661868f1b12027409782d10c06181423040a1896a1a842e981810152099a04fc011021d0256087803f0232025c594806481070494093407da46a0442010c17d02521b72008c01105aa04541bc829f024637541b88603004201f407b808a80fb37543018ae908461e4c0418c608043180c14f837905b60b84191804700fa41140108e6e81070a7c55b833706f20dc409180bb012a407c0418b0e813304140364079865619cc38e40758d36052402580b8805726340539125013e0ad2014c0290bd200042ac8853004601342e991b70dde366401c8b13013a4b341688153198500a6026869b0a3e44fc40380230076028425a8029014603d407f832d02fe01d43208241022e19c403c4029809a147c89f802b0076028405680230052043c34d838906a602ac120868f022d00a634d86a30f0a1aa401483b90132018c18881cf0169028628f913f0056008c0268069151601b41c4802880f3469413340298d6a4a2c34d88071f421ad43188028805700ec069804c805300a435b85ef07cd008e08a803b004600ac01240758d3620243dd8078804b000403a8103007602cc0be80250252034c088869b0bd61974195802908b23a3467d826681130224052409b8496) (q (ReplayFast.packedGroup 5 0x188c25786250036015c3c9810b03be035c0164017805e003c4359297002d007e0178269006a055c00bc84900e600042264013807201ac001928c801b3a042c68ea8800f00ac00382ab071600442c285ef24c2022431282fb05fe178c7b48250800f0e2c00685ef00221894311830f01fa0ee43c08765000e003c4ca858524c201dc3a740078c4a0c3c2c286ad1a7e0c6c134800707161ab413085bf253a3bbc194808100a5001e007888f000e20444f7400d84c2003402a802a801b17bc00682ab0022189404492fb0c9601b2006c32b0be217cc2c286ad0bde0984012838b03d64a7420980790ec61d9408f820b03ce1d5c3b58781237e0ee41208243061e0c5413d800f002e007c02986270c4a002400680131911007e2f7822706f2189c31282db00120a5c00680691911005e187886503621e4431390411e5e002411589a9003e09a46448c8306d2005a012c00f00b2098433885850d5a016c0148d3f04d2001c0128075161607843b187570ed646fc04a8ded2676090c14781e91d321cfa003cdd518aa0de414f806500fe1944329864b147e001a04ac02906561ab48df82410486019402980251bda01d4627852b1b9e025404b87911c86037c6444065a0e2375462a829f0106194c5914059801e016202ac32b071619c41a387630eae3f9a020c055000613643268064801b003402040998296010204bc155008102560a88040811f0584020407382da010202ac15d0081005e00b827b03d9010601780408063000c26c402d80e61b8c0c7401f806200b400f806f054e1782000c0550001009e013808e811b009c0574089804e03a2043cb2b000101160228000801b009c0064083804e4a1a040c027027d01fe013881a80fb009c2d34077804e399a03ac027164d01c601392ee80db402c000406b933a0002034c02720e9019e75f800080cb3fcc00040638d22000202ec0271515016e01388e280b3009c46f4053804e0eaa028c02713f9012601389fa8087009c500403f804e275a014c027135d00960138a6480333fdc0004015804e324c4f3400b807e0054007803900960064002800b008601240288d3f0002012c00c84d701c2047c79480251c42175401383ab07f61154650809112522c9c51a839300510146000804b0405008e06780bf01a21264011404981c204c402580191d0e00040258019000a002c024864f13390126000829d00de032433c90c3047e0b4c3f54043800203840b091ce804b0004025801909ae100c79482371ed200ca00ac00100ce009c000804b003200e426b840301c2001405382530086002c80585d51e52193c325804925e24bbc86187fb0a7a) (ReplayFast.packedGroup 4 0x4401c800309ae100c002845523c6188a002c011001a00e4001801909b2018c04c84d7000a06dc03387050c96002c00b84b1002608242f28361008d004e00580390006013c00880630c9e019c675801304a6498461940178072000c00c8e8709ae100c26c810d010a00dc0088063000a06dc325800b054e1792002c0190022002c0258005002e0564019807b01163da401c8453081611540378ca8802f005c011801100723bea00bc01900960014008800b002e0de400d80a51ed200ec01081890072114c743840303ee176c044401b8016022c01d853c802f002c008803b07e6193c00b40198022193400bc03900c5004e041807111f60dd2005c03b001a00e4009870501c200640108053005601f40b5800b0002023c13580dd061e004465040138072014c03e80111cae000c03180130c9a024426b401384763df2006c0390081001e000804502d5000600880070002003c0714001800e17c42f985850d5a17bc0008f69224201b2000c06d0c9a00bc2c285ef0002000c26c80410132023c00680131c7a372c64080df0379004e00782530202011a006c02f000601b432684d9011e004c201800f11fe021c2d59125009e0714046400180da192c01785ef001e161400f8017001a4494311800108a6024c01e801b08220fac2ef401b80c2))) (q (ReplayFast.packedGroup 2 0x265a005c69905422642004c007008a00ec01340078076285c03686690c96193c008804524c200ec00180070dde020400a80531c0a0c3c31580091941000e01d8043001e000c02280508007000c024805d000216fc01f84ff0fba1f4420c400593c20e2c028400380220d2c00c80030072023c01840038032) (q (ReplayFast.packedGroup 1 0x140048001000e2932004c00500762b2a003c32b07160132002c5e9000609242df801c8007000c0078a1080070114003800900061a64005800500be) (ReplayFast.packedGroup 0 0x8a05ac015800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34730 : (runProg 6 (evenMask 217) (s34730,get4 s34730 0) p34730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h48 h64 h76 h84 h90 h91 h100 h102 h107 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),(R Z5351 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u36 36),Z6614,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7311,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z989 20),Z5564,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1981 7),Z6804,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3092 u64 64),Z7499,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4598 u43 43) u107 107),Z387,Z387⟩,⟨(R u71 Z1165 71),Z6007,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2323,Z6918,Z2323,Z2323⟩,⟨Z3413,Z7622,Z3413,Z3413⟩⟩,⟨⟨Z618,Z5045,Z618,Z618⟩,⟨(R u126 Z1546 126),Z6334,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2611 u118 118),Z7070,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,Z7796,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z801 76),(R Z5403 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1797 100),Z6682,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u120 Z2923 120),(R Z7359 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4332 u91 91),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1060,Z5638,Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z6830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3188 62),(R Z7528 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z446,Z4647,Z446,Z446⟩,⟨(R u120 Z1223 120),Z6074,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6939,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3452,(R Z7691 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z647,(R Z5214 u91 91),Z647,Z647⟩,⟨Z1588,Z6398,Z1588,Z1588⟩,⟨Z2648,Z7126,Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5441 u91 91),Z864,Z864⟩,⟨(R u100 Z1859 100),Z6733,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2948 57),(R Z7413 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4382,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R (R Z5791 u43 43) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),Z6869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7572,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4946 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1353,Z6154,Z1353,Z1353⟩,⟨(R u48 Z2459 48),Z6976,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3522,Z7730,Z3522,Z3522⟩⟩,⟨⟨Z686,(R (R Z5280 u43 43) u107 107),Z686,Z686⟩,⟨Z1633,Z6470,Z1633,Z1633⟩,⟨(R u20 Z2675 20),Z7182,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z926 20),(R Z5508 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1909 117),Z6773,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7468,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4447,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u118 118),Z5895,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4982 u43 43) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1475,Z6247,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7020,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3572,(R Z7764 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5322 u90 90) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z6546 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7279,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,(R Z5377 u90 90),Z754,Z754⟩,⟨(R u100 Z1752 100),Z6630,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u120 Z2857 120),(R Z7322 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,Z5586,Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,Z7506,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4603 u43 43) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),Z6022,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,(R Z6922 u28 28),Z2332,Z2332⟩,⟨Z3424,Z7628,Z3424,Z3424⟩⟩,⟨⟨Z625,(R (R Z5193 u90 90) u91 91),Z625,Z625⟩,⟨Z1557,Z6354,Z1557,Z1557⟩,⟨Z2620,Z7076,Z2620,Z2620⟩,⟨Z3627,Z7834,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z5417 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1847 100),Z6698,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R u120 Z2929 120) u128 128),Z7377,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4338 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R (R Z5755 u43 43) u107 107),Z1070,Z1070⟩,⟨Z2030,Z6836,Z2030,Z2030⟩,⟨(R u126 Z3209 126),Z7550,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4688,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1235,Z6094,Z1235,Z1235⟩,⟨(R u48 Z2409 48),Z6947,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3469,Z7699,Z3469,Z3469⟩⟩,⟨⟨Z654,Z5229,Z654,Z654⟩,⟨(R Z1600 u91 91),(R Z6411 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2657,(R Z7134 u28 28),Z2657,Z2657⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z879 20),(R Z5468 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1863 100),Z6742,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2953 121),Z7421,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4388 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5805 u43 43) u107 107),Z1103,Z1103⟩,⟨(R Z2157 u46 46),Z6873,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3317,Z7579,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),(R Z4952 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1364 u28 28),Z6174,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6990,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3530,(R Z7737 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z691,Z5290,Z691,Z691⟩,⟨Z1638,Z6506,Z1638,Z1638⟩,⟨(R u100 Z2695 100),Z7209,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z5519,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z1925 38),Z6782,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3018,Z7478,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4467,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5966,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6893,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3372,Z7599,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z590 76),Z4990,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1487,Z6262,Z1487,Z1487⟩,⟨Z2576,Z7026,Z2576,Z2576⟩,⟨Z3589,Z7778,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),(R Z5330 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z6562 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7294,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z778 48),(R (R (R Z5384 u43 43) u90 90) u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1763 u102 102),Z6646,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2862 117),Z7337,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4306 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1047 u53 53),(R (R Z5617 u43 43) u107 107),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1996 7),Z6814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u128 128),Z7516,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4616 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1193 20),Z6043,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2342 u125 125),Z6927,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,(R Z7646 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z631,(R (R (R Z5199 u43 43) u90 90) u107 107),Z631,Z631⟩,⟨Z1572,Z6366,Z1572,Z1572⟩,⟨Z2638,Z7084,Z2638,Z2638⟩,⟨Z3644,Z7840,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4063 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5423 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1851 100),Z6715,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2940 57),Z7387,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4347 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1080,Z5762,Z1080,Z1080⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z6844 u28 28),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R Z3232 u64 64),Z7556,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4731,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2441,Z6959,Z2441,Z2441⟩,⟨Z3501,Z7712,Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5245,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),Z6425,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2661,Z7158,Z2661,Z2661⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4195 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5479 u43 43) u91 91) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1867 100),Z6752,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2961 121),Z7442,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4418,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R (R Z5816 u43 43) u107 107),Z1108,Z1108⟩,⟨Z2171,Z6879,Z2171,Z2171⟩,⟨Z3323,Z7585,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z578 76),(R Z4960 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1447,(R Z6194 u28 28),Z1447,Z1447⟩,⟨Z2507,(R Z6996 u28 28),Z2507,Z2507⟩,⟨Z3546,(R Z7743 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z696,Z5306,Z696,Z696⟩,⟨Z1646,Z6514,Z1646,Z1646⟩,⟨(R u120 Z2703 120),Z7221,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3776⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u20 Z973 20),Z5549,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1936 38),Z6794,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3029 57),Z7489,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4559,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2306,Z6897,Z2306,Z2306⟩,⟨Z3378,Z7604,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z594 76),Z5019,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1497 u125 125),Z6286,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2584,Z7056,Z2584,Z2584⟩,⟨Z3596,Z7783,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5335 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z6574,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2842,Z7300,Z2842,Z2842⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),(R Z5391 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1788 u36 36),Z6666,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2869,Z7342,Z2869,Z2869⟩⟩,⟨⟨Z290,(R Z4312 u90 90),Z290,Z290⟩,⟨(R u117 Z1053 117),(R (R Z5624 u43 43) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2012 71),Z6818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7523 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z6063 u28 28),Z1210,Z1210⟩,⟨(R Z2347 u125 125),Z6933,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,Z7673,Z3446,Z3446⟩⟩,⟨⟨Z638,(R Z5206 u90 90),Z638,Z638⟩,⟨Z1579,Z6382,Z1579,Z1579⟩,⟨Z2644,Z7101,Z2644,Z2644⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),Z6720,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2944 57),Z7405,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4363 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5778,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6854,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3254,Z7564,Z3254,Z3254⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R (R Z1282 u90 90) u91 91),Z6138,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6969,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3515,Z7721,Z3515,Z3515⟩⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6434,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7167,Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4215,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z5486 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6765,Z1871,Z1871⟩,⟨Z2965,Z7457,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4435 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,Z5837,Z1119,Z1119⟩,⟨Z2185,Z6885,Z2185,Z2185⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4970 u43 43) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1469 u30 30),Z6218,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7006,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,(R Z7755 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z702,(R (R Z5317 u90 90) u91 91),Z702,Z702⟩,⟨(R Z1656 u128 128),Z6530,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u117 Z2758 117),(R Z7251 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3783⟩⟩,⟨⟨⟨Z194,(R (R Z4256 u90 90) u91 91),Z194,Z194⟩,⟨(R u20 Z980 20),(R (R Z5557 u43 43) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u38 Z1948 38) u46 46),Z6800,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z3046 121),Z7495,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4587,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5998,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u46 46),Z6901,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,Z7618,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5028 u43 43) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1535 126),Z6314,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,Z7062,Z2602,Z2602⟩,⟨Z3611,Z7788,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R Z5344 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,Z6590,Z1706,Z1706⟩,⟨(R (R Z2849 u53 53) u56 56),Z7307,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5373 u43 43) u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z6618,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7314,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z5572,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1984 7),Z6806,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7501,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4599 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z6010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2325,Z6919,Z2325,Z2325⟩,⟨Z3415,Z7624,Z3415,Z3415⟩⟩,⟨⟨Z620,Z5046,Z620,Z620⟩,⟨Z1553,Z6338,Z1553,Z1553⟩,⟨(R Z2612 u118 118),(R Z7072 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3618,Z7806,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3919,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z808 u112 112),(R Z5406 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1817 u107 107),Z6686,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7364,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u117 Z1062 117),Z5642,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7529 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z450,Z4648,Z450,Z450⟩,⟨(R u120 Z1224 120),Z6078,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,⟨Z3454,(R Z7693 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z651,(R Z5216 u91 91),Z651,Z651⟩,⟨Z1589,Z6406,Z1589,Z1589⟩,⟨Z2649,(R Z7128 u28 28),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z866 20),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u100 Z1860 100),Z6734,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2949 121),Z7414,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4383,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1100 u30 30),(R (R Z5794 u43 43) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2131 u107 107),Z6870,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7573,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4947 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1358,Z6158,Z1358,Z1358⟩,⟨(R u48 Z2461 48),Z6979,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,(R Z7734 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z687,(R (R Z5283 u43 43) u107 107),Z687,Z687⟩,⟨Z1634,(R Z6494 u28 28),Z1634,Z1634⟩,⟨(R u20 Z2681 20),Z7185,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5512 u43 43) u107 107),Z943,Z943⟩,⟨(R u117 Z1911 117),Z6779,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7474,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4448,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u118 118),Z5954,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u48 Z2254 48),Z6890,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3353,(R Z7595 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z587 76),Z4983,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1481,Z6250,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7022,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,Z7770,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5325 u90 90) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z6550 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7281,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z758,(R Z5380 u90 90),Z758,Z758⟩,⟨(R u100 Z1753 100),Z6634,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 Z2858 120),Z7326,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,(R Z4284 u90 90),Z247,Z247⟩,⟨Z1028,(R (R Z5608 u43 43) u107 107),Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z7510,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4604 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z6030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,Z6923,Z2334,Z2334⟩,⟨Z3425,Z7630,Z3425,Z3425⟩⟩,⟨⟨Z626,(R Z5194 u90 90),Z626,Z626⟩,⟨Z1560,Z6358,Z1560,Z1560⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,⟨Z3632,Z7837,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),(R Z5418 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1848 100),Z6702,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7383,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4339 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5756 u43 43) u107 107),Z1076,Z1076⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6837,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7552,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4691,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1239 57),Z6106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2411 48),(R Z6949 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3470,Z7701,Z3470,Z3470⟩⟩,⟨⟨Z657,Z5234,Z657,Z657⟩,⟨(R Z1601 u91 91),Z6414,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2658,Z7139,Z2658,Z2658⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4119,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,(R Z5471 u91 91),Z882,Z882⟩,⟨(R u100 Z1864 100),Z6745,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2955 121),Z7428,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4391,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1104,(R (R Z5806 u43 43) u107 107),Z1104,Z1104⟩,⟨(R Z2159 u46 46),Z6875,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,Z7581,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z575 76),(R Z4953 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1365 u28 28),Z6178,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6992 u28 28),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3531,(R Z7738 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z692,Z5298,Z692,Z692⟩,⟨Z1640,Z6509,Z1640,Z1640⟩,⟨(R u120 Z2697 120),Z7213,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4232,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5542 u43 43) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z1927 38),Z6787,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u57 Z3019 57),Z7481,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4554 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5970,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2284 76),Z6894,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5012 u43 43) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1490,Z6269,Z1490,Z1490⟩,⟨Z2579,Z7036,Z2579,Z2579⟩,⟨Z3591,Z7780,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5331 u43 43) u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z6563 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),Z7295,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R (R (R Z5385 u43 43) u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,⟨(R u117 Z2864 117),Z7339,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z268,(R Z4307 u90 90),Z268,Z268⟩,⟨(R Z1049 u53 53),(R (R Z5619 u43 43) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1997 7),Z6815,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u128 128),Z7518,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4618 u43 43) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z6046,Z1196,Z1196⟩,⟨(R Z2344 u125 125),Z6928,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,(R Z7649 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z5200 u90 90),Z632,Z632⟩,⟨Z1574,Z6370,Z1574,Z1574⟩,⟨Z2640,Z7089,Z2640,Z2640⟩,⟨Z3645,Z7844,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4064 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5425 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1852 100),Z6716,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2941 57),Z7398,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4348 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5767,Z1082,Z1082⟩,⟨Z2083,(R Z6846 u28 28),Z2083,Z2083⟩,⟨(R Z3233 u64 64),Z7558,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z473,(R Z4921 u90 90),Z473,Z473⟩,⟨(R u57 Z1254 57),Z6126,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2443,Z6960,Z2443,Z2443⟩,⟨Z3503,Z7716,Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5268 u43 43) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),Z6426,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2662,Z7160,Z2662,Z2662⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4196 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5480 u43 43) u91 91) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1868 100),Z6757,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2962 121),(R Z7447 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4419,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1113,Z5823,Z1113,Z1113⟩,⟨Z2177,Z6881,Z2177,Z2177⟩,⟨Z3324,Z7586,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z579 76),(R Z4964 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1459,Z6202,Z1459,Z1459⟩,⟨(R u57 Z2509 57),(R Z6998 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7748 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z699,Z5312,Z699,Z699⟩,⟨Z1649,Z6518,Z1649,Z1649⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7232,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4250,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z974 20),Z5550,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1937 38),Z6795,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3031 57),Z7490,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4567,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z5986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2308,Z6898,Z2308,Z2308⟩,⟨Z3382,Z7606,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5023 u43 43) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1498 u125 125),Z6294,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,(R Z7058 u28 28),Z2585,Z2585⟩,⟨Z3606,Z7785,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z5338 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z6578,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2843,Z7301,Z2843,Z2843⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z795 76),(R Z5392 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6670,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u120 Z2910 120),Z7347,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z294,(R Z4315 u91 91),Z294,Z294⟩,⟨Z1054,Z5626,Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z6820,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),Z6066,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2380 126),Z6934,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z7674,Z3447,Z3447⟩⟩,⟨⟨Z641,(R Z5207 u90 90),Z641,Z641⟩,⟨Z1581,Z6386,Z1581,Z1581⟩,⟨Z2645,Z7105,Z2645,Z2645⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4086 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5435 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1856 100),Z6725,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2945 57),Z7408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4364 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1089,Z5782,Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z6863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3255,Z7567,Z3255,Z3255⟩⟩,⟨⟨(R Z491 u90 90),Z4936,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6142,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2451 u112 112),(R Z6972 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3517,Z7722,Z3517,Z3517⟩⟩,⟨⟨Z683,Z5275,Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6438,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z7174,Z2666,Z2666⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5494 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1873 38),Z6766,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7458,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4436 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),Z5855,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2186,Z6886,Z2186,Z2186⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z583 76),Z4971,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1470 u30 30),Z6222,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),Z7007,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7756 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z703,(R (R (R (R Z5318 u43 43) u90 90) u91 91) u107 107),Z703,Z703⟩,⟨(R Z1658 u128 128),(R Z6534 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u117 Z2761 117),Z7259,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5558 u43 43) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6801,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z3055 121),Z7496,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4590 u43 43) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z6002,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2319 u46 46),Z6905,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3388,Z7619,Z3388,Z3388⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨(R u126 Z1536 126),Z6318,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2607 u118 118),Z7063,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3613,Z7791,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R Z5346 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z6594,Z1712,Z1712⟩,⟨(R Z2850 u56 56),Z7308,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z5374 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z6622,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7318,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4278 u43 43) u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z5576,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1986 7),Z6807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4600 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z6014,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2326,Z6920,Z2326,Z2326⟩,⟨Z3417,Z7625,Z3417,Z3417⟩⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨Z1554,Z6342,Z1554,Z1554⟩,⟨Z2613,Z7073,Z2613,Z2613⟩,⟨Z3619,Z7821,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3939 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5407 u90 90),Z811,Z811⟩,⟨(R u100 Z1845 100),Z6690,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7367,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4335 u43 43) u91 91) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1064 117),Z5646,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2022 71),Z6833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z7533,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R u120 Z1228 120),Z6082,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2403 48),Z6941,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R Z7694 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z652,(R Z5220 u91 91),Z652,Z652⟩,⟨Z1594,(R Z6409 u28 28),Z1594,Z1594⟩,⟨Z2652,(R Z7131 u28 28),Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z875 20),(R Z5465 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1861 100),Z6735,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2951 121),Z7417,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4386 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),(R (R Z5795 u43 43) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,Z6871,Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),Z7576,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4950 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1360,Z6162,Z1360,Z1360⟩,⟨(R u48 Z2463 48),Z6983,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3525,(R Z7735 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z689,(R (R Z5284 u43 43) u107 107),Z689,Z689⟩,⟨Z1635,Z6498,Z1635,Z1635⟩,⟨(R u120 Z2693 120),Z7196,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4229,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),Z5515,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),Z6780,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7476,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4463,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5958,Z1129,Z1129⟩,⟨(R (R (R Z2266 u12 12) u36 36) u43 43),(R Z6891 u28 28),(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R (R Z2266 u12 12) u36 36) u43 43)⟩,⟨Z3355,(R Z7596 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z588 76),Z4985,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1484,(R Z6254 u28 28),Z1484,Z1484⟩,⟨Z2560,Z7024,Z2560,Z2560⟩,⟨Z3575,Z7773,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5326 u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),(R Z6554 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7287,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z773 48),(R Z5381 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u100 Z1754 100),Z6638,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u120 Z2859 120),Z7332,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4291 u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1044,Z5611,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R Z7512 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4614 u43 43) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z6038,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,⟨Z3427,Z7637,Z3427,Z3427⟩⟩,⟨⟨Z628,(R Z5195 u90 90),Z628,Z628⟩,⟨Z1564,(R Z6362 u28 28),Z1564,Z1564⟩,⟨Z2632,Z7078,Z2632,Z2632⟩,⟨Z3633,Z7838,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z5421 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1849 100),Z6710,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2938 57),Z7385,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4340 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R (R Z5759 u43 43) u107 107),Z1077,Z1077⟩,⟨(R u48 (R u38 Z2045 38) 48),(R Z6839 u28 28),(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨Z3211,Z7554,Z3211,Z3211⟩⟩,⟨⟨(R Z466 u12 12),Z4692,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1242 57),Z6110,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2415,Z6950,Z2415,Z2415⟩,⟨Z3471,Z7703,Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z5238 u43 43) u107 107),Z663,Z663⟩,⟨(R Z1602 u91 91),Z6418,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2659,Z7146,Z2659,Z2659⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4191 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R (R Z5475 u43 43) u91 91) u107 107),Z897,Z897⟩,⟨(R u100 Z1865 100),Z6746,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2956 121),Z7435,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4399,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,(R (R Z5809 u43 43) u107 107),Z1105,Z1105⟩,⟨(R Z2161 u46 46),Z6876,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,Z7582,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),Z6182,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6993 u28 28),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3534,(R Z7739 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z693,Z5301,Z693,Z693⟩,⟨Z1643,Z6510,Z1643,Z1643⟩,⟨(R u120 (R u100 Z2698 100) 120),(R Z7217 u28 28),(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4236,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),Z5543,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z1928 38),Z6791,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3020 57),Z7484,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4555 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5971,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6895,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z592 76),Z5013,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1495 u125 125),Z6271,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2581,Z7047,Z2581,Z2581⟩,⟨Z3593,Z7781,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z5332 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z6566 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7297 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5388 u43 43) u90 90) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1777,Z6653,Z1777,Z1777⟩,⟨(R u117 Z2865 117),Z7340,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z285,(R Z4308 u90 90),Z285,Z285⟩,⟨Z1050,(R (R Z5620 u43 43) u107 107),Z1050,Z1050⟩,⟨(R u71 Z2007 71),Z6816,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),Z7520,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4619 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1199 20),Z6047,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2345 u125 125),Z6929,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z7654,Z3443,Z3443⟩⟩,⟨⟨Z635,(R Z5202 u90 90),Z635,Z635⟩,⟨Z1577,Z6374,Z1577,Z1577⟩,⟨Z2642,Z7096,Z2642,Z2642⟩,⟨Z3647,Z7846,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4067,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5426 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1853 100),Z6718,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2942 57),Z7399,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4350 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1083,Z5774,Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),Z7559,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4931,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R Z6130 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6961 u28 28),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5269,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z6427,Z1606,Z1606⟩,⟨Z2663,Z7161,Z2663,Z2663⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4199,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),(R Z5482 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1869 100),Z6758,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2963 121),Z7455,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,Z4431,Z334,Z334⟩,⟨Z1114,Z5826,Z1114,Z1114⟩,⟨Z2180,Z6883,Z2180,Z2180⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z580 76),(R Z4965 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,Z6206,Z1461,Z1461⟩,⟨(R u57 Z2521 57),(R Z6999 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z7753 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z700,(R (R Z5313 u90 90) u91 91),Z700,Z700⟩,⟨(R Z1654 u128 128),Z6522,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7242,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4251,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z976 20),(R (R Z5553 u43 43) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1940 38),(R Z6796 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z3033 57),(R Z7491 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5990 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6899,Z2310,Z2310⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5024 u43 43) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1499 u125 125),Z6306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2586,Z7059,Z2586,Z2586⟩,⟨Z3608,Z7786,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z733 71),(R Z5339 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z6582,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2846 u53 53) u56 56),Z7302,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z796 76),(R Z5395 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6674,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u120 Z2911 120),(R Z7353 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4319 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u117 Z1056 117),Z5627,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2016 71),Z6823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7526 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨(R u120 Z1217 120),Z6067,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2384 126),(R Z6936 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,Z7676,Z3449,Z3449⟩⟩,⟨⟨Z644,(R Z5209 u91 91),Z644,Z644⟩,⟨Z1582,Z6390,Z1582,Z1582⟩,⟨Z2646,Z7112,Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4087 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z5437 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1857 100),Z6729,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2946 57),Z7409,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4367 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1092,Z5788,Z1092,Z1092⟩,⟨(R u121 Z2119 121),Z6867,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3256,(R Z7568 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4937 u90 90) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6146,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6973,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3519,Z7724,Z3519,Z3519⟩⟩,⟨⟨Z684,Z5276,Z684,Z684⟩,⟨(R (R Z1630 u30 30) u64 64),Z6442,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2668,(R Z7178 u28 28),Z2668,Z2668⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4218 u43 43) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z919 20),(R Z5498 u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u38 Z1876 38),Z6767,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7459,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),Z5856,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2187,Z6887,Z2187,Z2187⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z584 76),Z4973,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1471 u30 30),Z6226,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),Z7010,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7757 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z704,(R (R Z5319 u90 90) u91 91),Z704,Z704⟩,⟨Z1659,(R Z6538 u28 28),Z1659,Z1659⟩,⟨(R u117 Z2764 117),Z7262,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z983 20),Z5560,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6802,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7497,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4591 u43 43) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z6005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2320 u46 46),Z6911,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,Z7620,Z3390,Z3390⟩⟩,⟨⟨Z609,Z5034,Z609,Z609⟩,⟨(R u126 Z1541 126),Z6322,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2608 u118 118),Z7064,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3614,Z7792,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R Z5347 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1717 38),Z6606,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R Z2851 u53 53),Z7309,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z5376 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6626,Z1746,Z1746⟩,⟨(R u120 Z2856 120),Z7320,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4279 u43 43) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5580,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z6808 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7503,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4602 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z6018,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2330,Z6921,Z2330,Z2330⟩,⟨Z3422,Z7627,Z3422,Z3422⟩⟩,⟨⟨Z623,Z5056,Z623,Z623⟩,⟨Z1555,Z6350,Z1555,Z1555⟩,⟨Z2619,Z7075,Z2619,Z2619⟩,⟨Z3620,Z7827,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5411 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),Z6694,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7368,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4336 u43 43) u91 91) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1067 117),Z5652,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z7537,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z460,Z4687,Z460,Z460⟩,⟨(R Z1229 u84 84),Z6090,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2404 48),Z6942,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3458,(R Z7695 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z653,(R (R Z5226 u43 43) u107 107),Z653,Z653⟩,⟨Z1595,(R Z6410 u28 28),Z1595,Z1595⟩,⟨Z2655,(R Z7132 u28 28),Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z877 20),(R Z5467 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1862 100),Z6737,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2952 121),Z7418,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4387 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),(R (R Z5802 u43 43) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z6872,Z2151,Z2151⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7578 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4951 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),Z6166,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2472 48),Z6986,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3528,(R Z7736 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z690,Z5286,Z690,Z690⟩,⟨Z1637,Z6502,Z1637,Z1637⟩,⟨Z2694,Z7203,Z2694,Z2694⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4230,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z5516,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),Z6781,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7477,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4464,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5962,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2282 100),Z6892,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3359,Z7598,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z589 76),Z4989,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1485,Z6258,Z1485,Z1485⟩,⟨Z2570,Z7025,Z2570,Z2570⟩,⟨Z3579,Z7776,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z714 7),(R Z5327 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1680,(R Z6558 u28 28),Z1680,Z1680⟩,⟨(R (R u117 Z2771 117) u125 125),Z7293,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z774 48),(R (R (R Z5382 u43 43) u90 90) u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1758,Z6642,Z1758,Z1758⟩,⟨(R u120 Z2860 120),Z7336,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4292 u90 90),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1046 u53 53),Z5615,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3117,Z7513,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4615 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z6042,Z1182,Z1182⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨Z3428,(R Z7643 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z629,(R Z5198 u90 90),Z629,Z629⟩,⟨Z1566,(R Z6363 u28 28),Z1566,Z1566⟩,⟨Z2635,Z7082,Z2635,Z2635⟩,⟨Z3642,Z7839,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1850 100),Z6713,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u57 Z2939 57),Z7386,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4346 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5760 u43 43) u107 107),Z1079,Z1079⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z6842 u28 28),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨Z3231,Z7555,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z467 76),Z4704,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),Z6114,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2427 u43 43),Z6957,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3472,Z7706,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5241,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1603,Z6422,Z1603,Z1603⟩,⟨Z2660,Z7149,Z2660,Z2660⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4194 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R (R Z5476 u43 43) u91 91) u107 107),Z909,Z909⟩,⟨(R u100 Z1866 100),Z6751,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2957 121),Z7438,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4415,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1107,(R (R Z5810 u43 43) u107 107),Z1107,Z1107⟩,⟨(R Z2162 u46 46),Z6878,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,Z7584,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z577 76),(R Z4958 u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6190,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6995 u28 28),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3545,(R Z7742 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z695,Z5302,Z695,Z695⟩,⟨Z1644,Z6511,Z1644,Z1644⟩,⟨(R u100 Z2700 100),Z7218,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),Z5545,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1931 38),Z6793,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3022 57),Z7486,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4556 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨Z3376,Z7603,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z593 76),Z5015,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1496 u125 125),Z6274,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2582,Z7055,Z2582,Z2582⟩,⟨Z3595,Z7782,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z5334 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z6570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7298,Z2825,Z2825⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R (R (R Z5389 u43 43) u90 90) u107 107),Z787,Z787⟩,⟨(R (R Z1787 u36 36) u43 43),Z6654,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u117 Z2866 117),Z7341,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z287,(R Z4311 u90 90),Z287,Z287⟩,⟨Z1051,(R (R Z5623 u43 43) u107 107),Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z6817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3123 u128 128),(R Z7522 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4620 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1206 u56 56),(R Z6062 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2346 u125 125),Z6930,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,Z7661,Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z5203 u90 90),Z637,Z637⟩,⟨Z1578,Z6378,Z1578,Z1578⟩,⟨Z2643,(R Z7097 u28 28),Z2643,Z2643⟩,⟨Z3649,Z7849,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4071,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z5429 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1854 100),Z6719,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2943 57),(R Z7401 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4362 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1086,Z5777,Z1086,Z1086⟩,⟨(R u57 Z2091 57),Z6852,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3235 u64 64),Z7562,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4932,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),Z6134,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6965,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3512,Z7719,Z3512,Z3512⟩⟩,⟨⟨Z679,Z5271,Z679,Z679⟩,⟨Z1614,Z6430,Z1614,Z1614⟩,⟨Z2664,Z7162,Z2664,Z2664⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5483 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1870 100),Z6764,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7456,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4434 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1116,Z5827,Z1116,Z1116⟩,⟨Z2183,Z6884,Z2183,Z2183⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z581 76),Z4966,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1464,Z6214,Z1464,Z1464⟩,⟨(R u121 Z2535 121),Z7003,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z7754 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z701,(R (R Z5314 u90 90) u91 91),Z701,Z701⟩,⟨(R Z1655 u128 128),Z6526,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u117 Z2757 117),(R Z7248 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4255 u90 90) u91 91),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z977 20),(R (R Z5554 u43 43) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1943 38),Z6797,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u121 Z3045 121),Z7492,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5994,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u46 46),Z6900,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,Z7616,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5027 u43 43) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1530 126),(R Z6310 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2596,Z7061,Z2596,Z2596⟩,⟨Z3609,Z7787,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5343 u43 43) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z6586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7303,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z5396 u90 90),Z798,Z798⟩,⟨(R Z1791 u43 43),Z6678,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u120 Z2914 120),(R Z7356 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4331 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u117 Z1058 117),Z5630,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2018 71),(R Z6829 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),(R Z7527 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨Z1222,Z6070,Z1222,Z1222⟩,⟨(R u126 Z2393 126),Z6937,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,(R Z7688 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z646,(R (R (R Z5213 u43 43) u91 91) u107 107),Z646,Z646⟩,⟨Z1583,Z6394,Z1583,Z1583⟩,⟨Z2647,Z7122,Z2647,Z2647⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4088 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5438 u91 91),Z859,Z859⟩,⟨(R u100 Z1858 100),Z6732,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2947 57),Z7412,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4371,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1095,(R (R Z5790 u43 43) u107 107),Z1095,Z1095⟩,⟨(R u121 Z2126 121),Z6868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,Z7569,Z3257,Z3257⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4944 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6150,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2453 u107 107),Z6975,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩,⟨⟨Z685,(R (R Z5279 u43 43) u107 107),Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6454 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2670 20),Z7179,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3754⟩⟩,⟨⟨⟨Z88,(R (R Z4220 u43 43) u107 107),Z88,Z88⟩,⟨(R u20 Z924 20),(R Z5502 u91 91),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1897 u53 53),Z6768,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7462,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4445,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u118 118),Z5891,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2188,Z6888,Z2188,Z2188⟩,⟨Z3351,(R Z7593 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z585 76),Z4978,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1472 u30 30),Z6238,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7016,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,(R Z7758 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R Z5321 u90 90) u91 91),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z6542 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7278,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z986 20),Z5561,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6803,Z1977,Z1977⟩,⟨Z3071,Z7498,Z3071,Z3071⟩⟩,⟨⟨Z386,(R (R Z4592 u43 43) u107 107),Z386,Z386⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2322,Z6917,Z2322,Z2322⟩,⟨Z3412,Z7621,Z3412,Z3412⟩⟩,⟨⟨Z615,Z5042,Z615,Z615⟩,⟨(R u126 Z1542 126),Z6330,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2610,Z7069,Z2610,Z2610⟩,⟨Z3615,Z7794,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z5350 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1729 38),Z6610,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7310 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34730 ok34730)
