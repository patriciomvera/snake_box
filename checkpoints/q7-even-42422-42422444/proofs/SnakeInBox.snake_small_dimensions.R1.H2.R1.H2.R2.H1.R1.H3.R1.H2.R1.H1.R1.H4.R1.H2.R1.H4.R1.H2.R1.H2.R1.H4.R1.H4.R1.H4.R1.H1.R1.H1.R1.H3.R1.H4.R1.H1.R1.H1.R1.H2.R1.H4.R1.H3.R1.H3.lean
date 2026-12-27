import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s35703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 118758665027626) (lf 57349)) (node (lf 1302559) (lf 7084324427007554584600) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 1008923977160769600) (lf 532543) (lf 532543)) (node (lf 122060489179290) (lf 108860778528776) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 9740205143286557491204) (lf 3424627) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8338730055520019054755) (lf 900814493943660588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 9150666050922397696102) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400238163494748198) (lf 7969687075554907602964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436219409) (lf 105563586355264) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 8486313016404165951532) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027366541) (lf 1103500666968145956) (lf 14027366541) (lf 14027366541)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 6715326495144419672198) (lf 900825483422728199) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 8486403092794760036404) (lf 12148170915) (lf 12148170915)) (node (lf 679957) (lf 6124994647185017716744) (lf 679957) (lf 679957)) (node (lf 3211529) (lf 7674701306558673305632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3547567) (lf 8781532989073698357310) (lf 1597573)) (node (lf 12819095707) (lf 8486313005409049673752) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 9150620994035402981440) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 7969669056758351577100) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 125906229436549) (lf 1116991674104348724) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 1103472078054785036) (lf 127008023109831) (lf 127008023109831)) (node (lf 15235375275) (lf 7969786154746709934100) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 131951865233419) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 8855301941074556616748) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103490772168654896) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 8781541974282720559126) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330573015638421454868) (lf 1026930675263766600) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12148056213) (lf 8486529193584326639668) (lf 12148056213) (lf 12148056213)) (node (lf 103367511405016791359471638) (lf 84671522357256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162391) (lf 114359947362336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 8781623061066245931070) (lf 1409392645)) (node (lf 123705863954589) (lf 8486367048604578218008) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8486529204579442917448) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 7305658327697637818380) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 139271) (lf 774702707851493400) (lf 139271) (lf 139271)) (node (lf 11879637157) (lf 963880281889751112) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852041) (lf 1103492969312894996) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194287) (lf 8191264177221939052564) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677893651) (lf 1116987273641295879) (lf 1677893651) (lf 1677893651)) (node (lf 62125695688749) (lf 1026940573351444524) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884099088) (lf 1103500669920936016) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17249018073) (lf 7969732114849716273178) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307280490633) (lf 126458870415371) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499317) (lf 1008916279908171830) (lf 1499317) (lf 1499317)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244321) (lf 7674737337554715590692) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 114362497499206) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 1026940572009267224) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8338874188302428700867) (lf 9150666042126304673878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 111060070252556) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433735) (lf 1026904284635267083) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 125359359230052) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 1103492969715548186) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507124760752) (lf 7969714098252183502870) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 810733705035423876) (lf 1116991672963498036) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879686289) (lf 8412535051706494795828) (lf 11879686289) (lf 11879686289)) (node (lf 132505178546321) (lf 7453115184498247565320) (lf 132505178546321) (lf 132505178546321)) (node (lf 17248821441) (lf 8191327230915257237530) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4228210715) (lf 1080987068085960758) (lf 4228210715) (lf 4228210715)) (node (lf 136903762043081) (lf 7231979435594699227144) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 107763951239216) (lf 548869)) (node (lf 6375612447) (lf 1008900884731887640) (lf 6375612447) (lf 6375612447)) (node (lf 516151) (lf 123159933616192) (lf 516151) (lf 516151)) (node (lf 6376054815) (lf 111059801817096) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 55528894275589) (lf 1035922482765021228) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 1103469878763061256) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 7453205263087864905748) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 117658213859339) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 7896026213243641315372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13557596300) (lf 1103475378334548006) (lf 13557596300) (lf 13557596300)) (node (lf 1108019663920054450) (lf 104463671476246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026205551422750854) (lf 1026926277485690944) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 8412679166894570913844) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973254165) (lf 7231799291609604079624) (lf 5973254165) (lf 5973254165)) (node (lf 3326217) (lf 7305793446681575456800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8191246185913173721150) (lf 1204363)) (node (lf 14966841503) (lf 7379517368183718068248) (lf 14966841503) (lf 14966841503)) (node (lf 12953575613) (lf 8412679177889687191624) (lf 12953575613) (lf 12953575613)) (node (lf 141302345490649) (lf 6493947545257412608012) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9887652990688889487364) (lf 83571943604235) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 56628540137507) (lf 123157517402166) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 1103486371706159116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15168258218) (lf 7674701299961603538964) (lf 15168258218) (lf 15168258218))) (node (node (lf 10134659219) (lf 810742494416699403) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1008916279237083180) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1103492972131467326) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 8191291199919214952470) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 1117002667811340360) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 9150620987438333214772) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 7674566185375712411656) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293463) (lf 130852622024736) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 108864805060676) (lf 4630683653)) (node (lf 106113677893785) (lf 981894680130682904) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033730115) (lf 9150666034429723279432) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7969759128750899150860) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 819738704125280280) (lf 385055) (lf 385055)) (node (lf 1450149) (lf 1035937875927810120) (lf 1450149) (lf 1450149)) (node (lf 114912455614661) (lf 1103512760522489876) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317645164718) (lf 122055723565076) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3556941829) (lf 864790093561856052) (lf 3556941829) (lf 3556941829)) (node (lf 62126769446929) (lf 1026943871886327852) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206735) (lf 1103512765085892696) (lf 15101206735) (lf 15101206735)) (node (lf 2007229) (lf 7969786158045244817434) (lf 2007229) (lf 2007229))) (node (node (lf 14563942553) (lf 136354475212811) (lf 14563942553) (lf 14563942553)) (node (lf 1499289) (lf 9150485880549023481910) (lf 1499289) (lf 1499289)) (node (lf 8120901719) (lf 7969741112153366380552) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 7969903257133114802212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3359079) (lf 7969930299621600002122) (lf 319495)) (node (lf 2886000675) (lf 1026943870544150552) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 136354476015736) (lf 13490495683) (lf 13490495683)) (node (lf 125909316706469) (lf 122055186694156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 1080947480969019403) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 1035953269090599012) (lf 26941055082509) (lf 26941055082509)) (node (lf 181424653688842) (lf 1103486373048336416) (lf 181424653688842) (lf 181424653688842)) (node (lf 974931) (lf 7453223278585886048278) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 119858982379574) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030833297) (lf 7379562419573154644020) (lf 132503030833297) (lf 132503030833297)) (node (lf 712787) (lf 5534689829625983565832) (lf 712787) (lf 712787)) (node (lf 3195139) (lf 7969732118148251156512) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 819740904289386520) (lf 86322065875085) (lf 86322065875085)) (node (lf 172627486654490) (lf 9150611981338590085174) (lf 172627486654490) (lf 172627486654490)) (node (lf 123709622395033) (lf 7969849198544423469064) (lf 123709622395033) (lf 123709622395033)) (node (lf 3457325) (lf 114360350015526) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 111062486171696) (lf 286739)) (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 4228309023) (lf 1117012567241195584) (lf 4228309023) (lf 4228309023)) (node (lf 123710025195679) (lf 118756383326216) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 12148056227) (lf 864790094971142196) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 1103486371437723656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 7453223277486374420500) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879587985) (lf 14631010443) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103496269055787046) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 7969876227838769135638) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 1116998268757737479) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856916) (lf 1026940573888315444) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775721031) (lf 7969669054559328321544) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 107762877497376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3490121) (lf 8191264200311683235902) (lf 1597587)) (node (lf 35736342700049) (lf 8412535036313332006936) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691323553) (lf 123159933681736) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345441489) (lf 7453205258689818394636) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95118293082253) (lf 14630838283) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144912193109417990) (lf 900825489059938368) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 1103469879568367636) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856897103) (lf 7305793440084505690132) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 900814492534374444) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 9150485875051465343020) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1103490773510832196) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 122055857782806) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 11437512780695877238806) (lf 981890284097372214) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 7010501413119470108680) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522841) (lf 7010555471708161441828) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 114362363281476) (lf 11074084997)) (node (lf 123708011454621) (lf 8855337958876459368472) (lf 123708011454621) (lf 123708011454621)) (node (lf 6644359235) (lf 1117012568717590614) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7453340366678639755276) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 900803493189844999) (lf 1187975) (lf 1187975)) (node (lf 96768164659336) (lf 123159664885846) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614601) (lf 1103489670912180246) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317723713584) (lf 7305604289999667413014) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 86321931657349) (lf 963869282075574283) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333661712) (lf 9150611975841031946284) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101206729) (lf 5534653800828964536328) (lf 15101206729) (lf 15101206729)) (node (lf 210014640652350) (lf 7453367395972985421850) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1270031589404983306) (lf 1080989262411497479) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953493657) (lf 8855401025763917086774) (lf 12953493657) (lf 12953493657)) (node (lf 66526426882073) (lf 7453250292487068925960) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227943) (lf 114360215797796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3309935) (lf 122059750096976) (lf 1368199)) (node (lf 11476967587) (lf 8486529178191163850776) (lf 11476967587) (lf 11476967587)) (node (lf 13490495621) (lf 1117019166055792742) (lf 13490495621) (lf 13490495621)) (node (lf 134155788124324) (lf 7010438369321756573716) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 2214731789) (lf 94568470110252) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 1117024659453182064) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698504387) (lf 16442982432) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 1035927976698888199) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132504104607889) (lf 8412580087702768582708) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151123) (lf 7231790284410349322248) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 119857237655576) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 7896107289032050409536) (lf 12953559213) (lf 12953559213)) (node (lf 1117015867454570648) (lf 7674728314962298044424) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260721) (lf 7969786166841337839658) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 7453367415764194721854) (lf 1106053)) (node (lf 10805829783) (lf 7896017195049270280216) (lf 10805829783) (lf 10805829783)) (node (lf 105565935485086) (lf 1117015865776078912) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 7453151215494289850380) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 15369347237) (lf 123157383184436) (lf 15369347237) (lf 15369347237)) (node (lf 127007486189767) (lf 1103500665089097736) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 91269397528596) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 125354795368459) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 981890283426283564) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 1103512761730449446) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 963880280480464968) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170917) (lf 1026943872423198772) (lf 12148170917) (lf 12148170917)) (node (lf 52232641372183) (lf 6493947543058389352456) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 108862389141536) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3244369) (lf 114361960628286) (lf 872488965)) (node (lf 1297071879269629968) (lf 7896071238244798824472) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115557105825) (lf 1026943873765376072) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564909264) (lf 7010501415318493364236) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10537246853) (lf 85772107710471) (lf 10537246853) (lf 10537246853)) (node (lf 12282355879) (lf 1026926278626541632) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 1103478675661520916) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 7969885233938512265236) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 1026915279751708679) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 8486466138791496826924) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1103503967784779846) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 7969714100451206758426) (lf 25233924214) (lf 25233924214))) (node (node (lf 14563877015) (lf 136354072559627) (lf 14563877015) (lf 14563877015)) (node (lf 12282290327) (lf 8855301946572114755638) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571270) (lf 7969732104954111623176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277083) (lf 7969849213937586257956) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 130855037943876) (lf 13221601413)) (node (lf 7084274890716363292816) (lf 8486466127796380549144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235326147) (lf 8855464093750886432854) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 119856969080856) (lf 1302667) (lf 1302667)) (node (lf 11745468587) (lf 125358956576868) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 16442900502) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507191877809) (lf 6125039690877872898070) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 702645114753925252) (lf 1035926877187244043) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953460911) (lf 7379517383576880857140) (lf 12953460911) (lf 12953460911)) (node (lf 15101206673) (lf 6272523563778688778248) (lf 15101206673) (lf 15101206673)) (node (lf 17249018081) (lf 7969903251635556663322) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194820755) (lf 1117018059967332363) (lf 120407194820755) (lf 120407194820755)) (node (lf 2040001) (lf 1035947773277290550) (lf 2040001) (lf 2040001)) (node (lf 66526426767385) (lf 7453277314084833198088) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 12013854883) (lf 9150620972045170425880) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1117019166458445926) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 82473304375316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 100066027552775) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059301) (lf 7896017206044386557996) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 1103486373316771876) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 7453250300183650320406) (lf 2007251) (lf 2007251))) (node (node (lf 118209782161559) (lf 1080963973643681803) (lf 118209782161559) (lf 118209782161559)) (node (lf 450611) (lf 7896107282434980642868) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 7969660047360073564168) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 7010555469509138186272) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228692) (lf 1080949682677350424) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684992669) (lf 8486403099391829803072) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 108863060230186) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7969849220534656024624) (lf 90117)) (node (lf 2214846491) (lf 7379472332187444281368) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 8412679173491640680512) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410617757850) (lf 7674755336560062316552) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 9740205143287027277830) (lf 3539315) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351717) (lf 119858311430188) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1103458883646619656) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 6125039689778361270292) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 105563585773579) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 9150395803058917769260) (lf 103915728511117) (lf 103915728511117)) (node (lf 13960298692) (lf 1103503965503078436) (lf 13960298692) (lf 13960298692)) (node (lf 1859795) (lf 7453340372176197894166) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 900825487650652224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 8855337974269622157364) (lf 12148170899) (lf 12148170899)) (node (lf 5570600981) (lf 6272568599774962565128) (lf 5570600981) (lf 5570600981)) (node (lf 3227913) (lf 7969849211738563002400) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3162439) (lf 7453376422963449479230) (lf 1204359)) (node (lf 14966579355) (lf 8855247886883911794712) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 9150666030031676768320) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926440472734) (lf 82472767504396) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 864791194482769974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 1103473177566429196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15973761226) (lf 96766955749396) (lf 15973761226) (lf 15973761226))) (node (node (lf 3422740499) (lf 136349911933048) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1103496269726875696) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 7674755344256643710998) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573011789929414664) (lf 1035937872303685639) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9002857884217955877012) (lf 8855464075059188760628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 6051252706886319079432) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211543) (lf 8191327234213792120864) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 8781650082664010203198) (lf 2483134469)) (node (lf 123705863954585) (lf 8855301930079440338968) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595480224) (lf 8855464086054305038408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859683) (lf 7969741114352389636108) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 774702701744422923) (lf 253969) (lf 253969)) (node (lf 1368229) (lf 119860190478408) (lf 1368229) (lf 1368229)) (node (lf 12101460473106039095364) (lf 1103496267847827476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 132507192058063) (lf 111060607123476) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3556941843) (lf 1116987274648551468) (lf 3556941843) (lf 3556941843)) (node (lf 62126769446959) (lf 1035947772606201900) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540187664) (lf 16443375696) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153058410315284696) (lf 6494019610548032061466) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563877013) (lf 131956428824688) (lf 14563877013) (lf 14563877013)) (node (lf 1581239) (lf 8412616117599299239990) (lf 1581239) (lf 1581239)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 8191246171619522560036) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3457381) (lf 118760544075846) (lf 1105927)) (node (lf 8265006124671490523280) (lf 1035947771264024600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 125359359737956) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 8191327223218675843084) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 126458870857830) (lf 26941055131685) (lf 26941055131685)) (node (lf 972888033719779464) (lf 16442933274) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1153054011731607728) (lf 8191075027137100775446) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1237015) (lf 864791193073483830) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8486322028001467220020) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 7969624018563054534664) (lf 132506252353681) (lf 132506252353681)) (node (lf 1157561459784024256) (lf 118757591285786) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223397525) (lf 1117024657037197323) (lf 88521223397525) (lf 88521223397525)) (node (lf 3422904347) (lf 1117015865104990262) (lf 3422904347) (lf 3422904347)) (node (lf 119311441666201) (lf 7305766411889671651336) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375405) (lf 7969903258232626429990) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286727) (lf 3359035) (lf 7969885249331675054128) (lf 286727)) (node (lf 2080595991) (lf 8412490000317058220056) (lf 2080595991) (lf 2080595991)) (node (lf 516143) (lf 1026940574693621824) (lf 516143) (lf 516143)) (node (lf 1576312102153994270) (lf 8781559980984648679432) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 13490069641) (lf 3424633) (lf 13490069641) (lf 13490069641)) (node (lf 10773132750418740527108) (lf 1080958479038808108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 1103472077786349576) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805726941351) (lf 7969714097152671875092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 117658214293590) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123788) (lf 981884785868062764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13960249484) (lf 1103486373450989606) (lf 13960249484) (lf 13960249484)) (node (lf 2040053) (lf 7305793441184017317910) (lf 2040053) (lf 2040053))) (node (node (lf 1253401) (lf 1035933476472012864) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8486466143189543338036) (lf 1482805) (lf 1482805)) (node (lf 565269) (lf 7305586267904576503816) (lf 565269) (lf 565269)) (node (lf 3178765) (lf 7674728328156437577760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342663) (lf 108864402407486) (lf 1335435)) (node (lf 8191210140627843104918) (lf 7896026202248525037592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575601) (lf 8486466154184659615816) (lf 12953575601) (lf 12953575601)) (node (lf 123710025179297) (lf 7453178237092054122508) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1206988890464952330) (lf 10470088715) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 56628540203047) (lf 1026920781068402742) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1103490769752735756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857051963562) (lf 7969849205141493235732) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 810742500255236140) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 8412616112101741101100) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1103500668712976446) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 114359276273686) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 123159664713814) (lf 10268893333) (lf 10268893333)) (node (lf 65424633159703) (lf 9150666023434607001652) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 7969714090555602108424) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326231) (lf 91270471270436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 111063828348996) (lf 4630814725)) (node (lf 123705863938201) (lf 1008916277894905880) (lf 123705863938201) (lf 123705863938201)) (node (lf 5570601027) (lf 123159933796438) (lf 5570601027) (lf 5570601027)) (node (lf 6913024035) (lf 93467883945996) (lf 6913024035) (lf 6913024035))) (node (node (lf 647215) (lf 864774700399067160) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 1080973872201597000) (lf 11879620745) (lf 11879620745)) (node (lf 119310502125765) (lf 1103469879702585366) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 130851816718356) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 864790088797028363) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215908654132681342992) (lf 1035951071141085228) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948559) (lf 16443490398) (lf 16174948559) (lf 16174948559)) (node (lf 17181868220) (lf 7453340374375221149722) (lf 17181868220) (lf 17181868220))) (node (node (lf 14563877001) (lf 136354475368568) (lf 14563877001) (lf 14563877001)) (node (lf 2039991) (lf 1008923976489680950) (lf 2039991) (lf 2039991)) (node (lf 5973401625) (lf 8191102041038283653128) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 8191264186018032074788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3424615) (lf 114362765934666) (lf 581639)) (node (lf 3422871587) (lf 1035951069798907928) (lf 3422871587) (lf 3422871587)) (node (lf 125907571876035) (lf 1080989269525135460) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370116) (lf 5903633724897170210836) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7600842271574581133446) (lf 1116976279532273688) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458404) (lf 1080989265364385892) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1486230763019452426) (lf 1103489671583268896) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 974899) (lf 7969732112650693017622) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 123157516566535) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460881) (lf 7896071253637961613364) (lf 12953460881) (lf 12953460881)) (node (lf 680003) (lf 5903624711100845686792) (lf 680003) (lf 680003)) (node (lf 3227907) (lf 90170691190816) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 864776900563173400) (lf 103914386186389) (lf 103914386186389)) (node (lf 172626681348122) (lf 8855473083357955145782) (lf 172626681348122) (lf 172626681348122)) (node (lf 136904298930329) (lf 104462731952136) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178801) (lf 8191327237512327004198) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 8191327243009885143088) (lf 548883)) (node (lf 6375596055) (lf 6715425574329711493144) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 1026943873228505152) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 8781623031379431981064) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 15369281699) (lf 900818891990171700) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 1103489669972656136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846502) (lf 7969732111551181389844) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027071633) (lf 15033663495) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 9150404810258172526636) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 1103500667102363686) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 8191237156723686408214) (lf 991351) (lf 991351))) (node (node (lf 18143619768329) (lf 1116998269764829248) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 1035947773143072820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 8191029983444245594120) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 7674737335355692335136) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3162443) (lf 111063425695806) (lf 1597603)) (node (lf 10625612834976808763408) (lf 8855256894083166552088) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197744801) (lf 1035947774485250120) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 7969714092754625363980) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10537279629) (lf 15033491467) (lf 10537279629) (lf 10537279629)) (node (lf 88859811120685952352403462) (lf 963875883843240000) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1103472078591655956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 7453367392674450538516) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 981902378054369324) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1103500669115629636) (lf 16040714439) (lf 16040714439)) (node (lf 1117028512710705334) (lf 130851950936086) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 119307817394327) (lf 1080981567373705302) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282388631) (lf 1008911881861595190) (lf 12282388631) (lf 12282388631)) (node (lf 122609976631495) (lf 7305649318299359805448) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 118760409858116) (lf 13221568645)) (node (lf 123705863905425) (lf 9150485864056349065240) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 1035951073959657558) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 7969849200743446724620) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 900803497418096664) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 1035945572509204566) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1103490770423824406) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317723467824) (lf 7453178242589612261398) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516339658901) (lf 119858847449099) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 9150620983040286703660) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 5903588682303826657288) (lf 16174948553) (lf 16174948553)) (node (lf 210014640521278) (lf 7453376403172240179226) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421711769747) (lf 1080989263955099748) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482905) (lf 9150548930943806783542) (lf 1482905) (lf 1482905)) (node (lf 8120901705) (lf 7969759126551875895304) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 118758262374436) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3375473) (lf 122060286967896) (lf 1630343)) (node (lf 12013838499) (lf 8855464059666025971736) (lf 12013838499) (lf 12013838499)) (node (lf 125907571875973) (lf 1117024663613931632) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7305586274501646270484) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 98966516588596) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 6715425585324827770924) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 1103473179177041956) (lf 1663171) (lf 1663171)) (node (lf 1666396739890462770) (lf 7969741119849947774998) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 8486367063997741006900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698602707) (lf 7305577260705321746440) (lf 14698602707) (lf 14698602707)) (node (lf 3350935) (lf 91270202834976) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 123155772538904) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 981894682815037504) (lf 12953559197) (lf 12953559197)) (node (lf 1117012018962432152) (lf 7969876220142187741192) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3309873) (lf 96768432144426) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7674728344649111994430) (lf 1138821)) (node (lf 12819112095) (lf 981883685014241304) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 8855464081656258527296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 81373255860236) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 12148056197) (lf 1026919681556774964) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1103503963624030216) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 7453250299084138692628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 125354795688036) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1008911881190506540) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1103478677137915946) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 7969885235038023893014) (lf 974951) (lf 974951))) (node (node (lf 48930482233365) (lf 963880277192015883) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170901) (lf 1035951071677956148) (lf 12148170901) (lf 12148170901)) (node (lf 65426780905495) (lf 7305604282303086018568) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293455) (lf 7969903254934091546656) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 8781587032269226901566) (lf 1409359877)) (node (lf 10625612834976808763408) (lf 981890282084106264) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953460897) (lf 1035951073020133448) (lf 12953460897) (lf 12953460897)) (node (lf 1013431976446263456) (lf 7453223273088327909388) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11610988677) (lf 85772108619800) (lf 11610988677) (lf 11610988677)) (node (lf 15503581351) (lf 1035933477881299008) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 1103486372243030036) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143398363182) (lf 108861583835156) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7748434236364146507923) (lf 1035922479140667399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 8855401020266358947884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 16443293766) (lf 62127843385361) (lf 62127843385361)) (node (lf 206716307161176) (lf 6272631660065350516762) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88520954912905) (lf 136354072715384) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577388695) (lf 9150449851752004452406) (lf 16577388695) (lf 16577388695)) (node (lf 8191327264458147414166) (lf 90169080578056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293467) (lf 104464611000356) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 7969903275824812474438) (lf 11074183301)) (node (lf 8264866511433774596240) (lf 8855401009271242670104) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13624729795) (lf 9150611998930776129622) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 7674755338759085572108) (lf 1859779) (lf 1859779))) (node (node (lf 1433739) (lf 123155503964184) (lf 1433739) (lf 1433739)) (node (lf 11611234467) (lf 126458468204646) (lf 11611234467) (lf 11611234467)) (node (lf 119311039013001) (lf 1103512760656707606) (lf 119311039013001) (lf 119311039013001)) (node (lf 141303419117745) (lf 7010483406417541988374) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733705035423890) (lf 1080962874132037643) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16174686383) (lf 7896026217641687826484) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 6493884492663606050824) (lf 16174948497) (lf 16174948497)) (node (lf 17249018049) (lf 8191264180520473935898) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 1117019160485757030) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 16711688345) (lf 1080983769551077430) (lf 16711688345) (lf 16711688345)) (node (lf 123709622509769) (lf 7674638242969750470664) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195179) (lf 7674737338654227218470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235080355) (lf 9150666008041444212760) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 1117024664016584816) (lf 47833655337027) (lf 47833655337027)) (node (lf 65427854647335) (lf 6051225691885624573972) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5435957257) (lf 100066028216374) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 981883686356418604) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415749) (lf 1103489671851704356) (lf 14027415749) (lf 14027415749)) (node (lf 2007219) (lf 7969759134248457289750) (lf 2007219) (lf 2007219))) (node (node (lf 118208171532435) (lf 1116992772206690358) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 981894682009731124) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 81372987424776) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 7969786161343779700768) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 1116978479696379928) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864795044384964764) (lf 8855337980866691924032) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 7969903260431649685546) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 104465416306736) (lf 155653)) (node (lf 2214846487) (lf 7895981166252251250712) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 8486466149786613104704) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911))) (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 55528894275619) (lf 123156846313516) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834057990211) (lf 1103463281693196296) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143526567) (lf 6272613642368306118676) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 109961632866376) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 7084369473998944649260) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362766885004) (lf 16443015204) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859763) (lf 7969849206241004863510) (lf 1859763) (lf 1859763))) (node (node (lf 7896026202252887867526) (lf 963875882433953856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 729157) (lf 6493929528659879837704) (lf 729157) (lf 729157)) (node (lf 3260681) (lf 104464342564896) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3211591) (lf 7674737351848366751806) (lf 1335431)) (node (lf 12819095703) (lf 9150395792063801491480) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 981902379933417544) (lf 175926223028256) (lf 175926223028256)) (node (lf 1004422578034032798) (lf 6051225687487578062860) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1368103) (lf 900819991501799478) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1103475376589717516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761194) (lf 7231979442191768993812) (lf 15973761194) (lf 15973761194))) (node (node (lf 5570224147) (lf 136349911810059) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 7896107278036934131756) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1103500667773452336) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 7969903249436533407766) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573015638421454856) (lf 1035937874518523976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1499191) (lf 9150611980239078457396) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 6125039683181291503624) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 118757993938976) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 130854635290686) (lf 4630618117)) (node (lf 123708011454623) (lf 9150449835259330035736) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8191102043237306908684) (lf 6913040483) (lf 6913040483))) (node (node (lf 385041) (lf 774702708119928856) (lf 385041) (lf 385041)) (node (lf 1450151) (lf 123158725361736) (lf 1450151) (lf 1450151)) (node (lf 12101460469257547055112) (lf 1103500665894404116) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911055) (lf 114359142055956) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893637) (lf 1116987273641295883) (lf 1677893637) (lf 1677893637)) (node (lf 35737416605713) (lf 1080983768879988780) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513271052884049936) (lf 1103503968992739416) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2105589) (lf 7453250302382673575962) (lf 2105589) (lf 2105589))) (node (node (lf 10805780617) (lf 136354475212807) (lf 10805780617) (lf 10805780617)) (node (lf 12953510041) (lf 8486403093894271664182) (lf 12953510041) (lf 12953510041)) (node (lf 1777753) (lf 7453232278088559411208) (lf 1777753) (lf 1777753)) (node (lf 3326241) (lf 108862657576996) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 3506533) (lf 122059079008326) (lf 73735)) (node (lf 2617548835) (lf 1080983767537811480) (lf 2617548835) (lf 2617548835)) (node (lf 6778560579) (lf 126458871365734) (lf 6778560579) (lf 6778560579)) (node (lf 1603336999258325028) (lf 118756651761676) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433759) (lf 1080947480969019399) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 131956428996720) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819656) (lf 1103472079396962336) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753663295664) (lf 87970996813846) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 30238247673875) (lf 900819990092513334) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766673) (lf 8855256909476329340980) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906933904) (lf 8190984947447971807240) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162371) (lf 6125057710773940551712) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 774704908015599640) (lf 88521223397517) (lf 88521223397517)) (node (lf 172627486720042) (lf 8486529194683838267446) (lf 172627486720042) (lf 172627486720042)) (node (lf 136903762043033) (lf 7453340364479616499720) (lf 136903762043033) (lf 136903762043033)) (node (lf 3391789) (lf 111061815083046) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 108863462883376) (lf 286731)) (node (lf 4228112411) (lf 8486276976612030644248) (lf 4228112411) (lf 4228112411)) (node (lf 516127) (lf 1035947773948379200) (lf 516127) (lf 516127)) (node (lf 123710025195735) (lf 114358336749576) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 10773348923200854310916) (lf 1116987276057837612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 1103473177297993736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 87970862596116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456905) (lf 14631010311) (lf 11879456905) (lf 11879456905)) (node (lf 846771849111306380) (lf 1008906383632285740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 1103489671985922086) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 7453367393773962166294) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768341) (lf 1035933474257109003) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 8855401024664405458996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257321074708) (lf 7453160220494521352200) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3195149) (lf 7969876233336327274528) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3424585) (lf 7674755366246876266558) (lf 1597579)) (node (lf 1318945) (lf 981884784525885464) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 8855401035659521736776) (lf 12953575585) (lf 12953575585)) (node (lf 141302345490641) (lf 7969687071156861091852) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1206988890263601156) (lf 94567060045835) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10846928735012479320070) (lf 1080963976596946998) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 16442818572) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 819749699509993516) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8486403088396713525292) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 16443228222) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 8191327228716233981974) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 123159664746582) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881943) (lf 87970057289736) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408153) (lf 7010528450110397169700) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7969930296323065118788) (lf 9463472261)) (node (lf 106113677893777) (lf 8412616101106624823320) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1026940576170016854) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7010555458514021908492) (lf 15504023779) (lf 15504023779))) (node (node (lf 81605370723245044590002182) (lf 864774695634010123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351817) (lf 1117002669220626504) (lf 1351817) (lf 1351817)) (node (lf 110514274869385) (lf 1103473178237517846) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856716849) (lf 6051225692985136201750) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657363) (lf 900818890580885556) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 1080987067414872108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573321) (lf 1103512765488545886) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449862207) (lf 7969849208440028119066) (lf 7449862207) (lf 7449862207))) (node (node (lf 7969714099905612644488) (lf 1035953265466703879) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711606425) (lf 8412679167994082541622) (lf 16711606425) (lf 16711606425)) (node (lf 66526426882121) (lf 91268592222216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 111061680865316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3457383) (lf 118760812511306) (lf 1122439)) (node (lf 6644097059) (lf 1080987066072694808) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 1117018066544164964) (lf 15369543875) (lf 15369543875)) (node (lf 134155788370084) (lf 6272568606372032331796) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1187857) (lf 1116976279800709144) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1117018062383415396) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698537163) (lf 1103490771094913056) (lf 14698537163) (lf 14698537163)) (node (lf 811091) (lf 90170020102166) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 123157517230134) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 981890283963154484) (lf 16174817457) (lf 16174817457)) (node (lf 679955) (lf 6272559592575707807752) (lf 679955) (lf 679955)) (node (lf 3260675) (lf 7305658338692754096160) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 900805697582202904) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371210584090) (lf 9150620988537844842550) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1117015867454570696) (lf 8781505937789120135176) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211569) (lf 118758396592166) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 118759067680816) (lf 548899)) (node (lf 6375858207) (lf 7084360455804573614104) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550638) (lf 1035951072483262528) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 122054918258696) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 12148121765) (lf 963869286773473332) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520195) (lf 1103490769484300296) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 7305658332095684329492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027202705) (lf 15033663499) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 7379562415175108132908) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1103503965637296166) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 107762206408726) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233367) (lf 1116998268757737483) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 1080983769416859700) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106488855) (lf 82472499068936) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7969885240535582031904) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 8781560010671462629438) (lf 7158066364012550996100)) (node (lf 1297054836638023696) (lf 9150404799263056248856) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953559217) (lf 1080983770759037000) (lf 12953559217) (lf 12953559217)) (node (lf 141302345441441) (lf 8191075021639542636556) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11611021453) (lf 126452897726475) (lf 11611021453) (lf 11611021453)) (node (lf 12282290339) (lf 119859653607488) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852103) (lf 1103473178103300116) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584210991) (lf 107762072190996) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 119858310512647) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1008923975818592300) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 16443277380) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 6051252716781923729434) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 1117010364392734806) (lf 10268893321) (lf 10268893321)) (node (lf 12819292327) (lf 8412580088802280210486) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068487) (lf 7453223270889304653832) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195163) (lf 7231979450987862016036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 8781623064364780814404) (lf 10000375941)) (node (lf 123708011454617) (lf 1008923974476415000) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 1117015867252473942) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 104463000387596) (lf 1892579) (lf 1892579))) (node (node (lf 1433745) (lf 900803493189845003) (lf 1433745) (lf 1433745)) (node (lf 3154485291) (lf 1117010365802020950) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 1103492969447112726) (lf 119311039013061) (lf 119311039013061)) (node (lf 141303419363537) (lf 7969687076654419230742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516339626117) (lf 123157383012404) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 9150666019036560490540) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 6051162634893771505672) (lf 14027399313) (lf 14027399313)) (node (lf 210014103650366) (lf 108861986488346) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120407194837147) (lf 1117018059967332359) (lf 120407194837147) (lf 120407194837147)) (node (lf 2039989) (lf 123159933534262) (lf 2039989) (lf 2039989)) (node (lf 5973286937) (lf 93467615510536) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 7969759143044550311974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3408241) (lf 130856380121176) (lf 1122313)) (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 1035953273654001764) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365607) (lf 7453160227091591118868) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5435957261) (lf 98966515908619) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511147) (lf 7084360466799689891884) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794251) (lf 1103475378200330276) (lf 1794251) (lf 1794251)) (node (lf 2023669) (lf 91269531746326) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1080963973643681799) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421747) (lf 8855301945472603127860) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 7453151213295266594824) (lf 14430134467) (lf 14430134467)) (node (lf 3449251) (lf 7969759139746015428640) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 1026906487148806168) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 1008916280579260480) (lf 12685058221) (lf 12685058221)) (node (lf 9150593986187843141784) (lf 8191237149027105013768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3375413) (lf 7969849217236121141290) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 7969876249829001691198) (lf 1204357)) (node (lf 14966595743) (lf 1008905282778464280) (lf 14966595743) (lf 14966595743)) (node (lf 105015575691422) (lf 9150611986836148224064) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 6051207673089068548108) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 15369412773) (lf 1035926880811532340) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 16442785800) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040878251) (lf 7969759133148945661972) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812111379) (lf 126454307283046) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 8412580083304722071596) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1103500667370799146) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 8191246163922941165590) (lf 974935) (lf 974935))) (node (node (lf 48929945329673) (lf 119860190306376) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058213) (lf 1080987067951743028) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151174) (lf 7453178234893030866952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 111061412429856) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 8191327250706466537534) (lf 2483101701)) (node (lf 88521357631641) (lf 1008911879848329240) (lf 88521357631641) (lf 88521357631641)) (node (lf 17248559281) (lf 1080987069293920328) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564909216) (lf 7969732107153134878732) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 11611119757) (lf 85772107710475) (lf 11611119757) (lf 11611119757)) (node (lf 15503646887) (lf 1080969474155085888) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 1103489670777962516) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 7674755343157132083220) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 1103496271471706186) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 25233924184) (lf 6493992588950267789338) (lf 25233924184) (lf 25233924184))) (node (node (lf 10805780629) (lf 125359359058020) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 7896107283534492270646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 6272640657369000624136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178785) (lf 7453367401470543560740) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 111063962566726) (lf 13221666949)) (node (lf 8265006124671624773784) (lf 9150548914451132366872) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14161600707) (lf 8855473100950141190230) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 7969903243938975268876) (lf 1859747) (lf 1859747))) (node (node (lf 1695883) (lf 1026904284635267079) (lf 1695883) (lf 1695883)) (node (lf 11745452195) (lf 131956026343536) (lf 11745452195) (lf 11745452195)) (node (lf 972891882211819716) (lf 1103472078994309146) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140753663541456) (lf 7305631311597431685142) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 810731505810817156) (lf 1116991672695062580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607919) (lf 981884786404933684) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 7231754255613330292744) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952545) (lf 111061009776666) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590655615114) (lf 1117019159478976523) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2039961) (lf 1117012566570106934) (lf 2039961) (lf 2039961)) (node (lf 136904298930391) (lf 7969786148149640167432) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244331) (lf 7969885243834116915238) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12013887651) (lf 810742501396086828) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 9150621013826612281444) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 7010456383720266088468) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288604689) (lf 100066027552779) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059277) (lf 1008905284120641580) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415693) (lf 1103490771363348516) (lf 14027415693) (lf 14027415693)) (node (lf 2023651) (lf 7305703369191469744150) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 1116992771199516683) (lf 118209782145171) (lf 118209782145171)) (node (lf 417827) (lf 1008916279773954100) (lf 417827) (lf 417827)) (node (lf 981902380672499858) (lf 5903633718300100444168) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3383707) (lf 96767761055776) (lf 3383707) (lf 3383707))) (node (node (lf 846763051944411276) (lf 6641602569237720039448) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 9150485886046581620800) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 7969885227341442498568) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 111062083518506) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 7969876242132420296752) (lf 286725)) (node (lf 4228128799) (lf 981879286967664664) (lf 4228128799) (lf 4228128799)) (node (lf 4362592311) (lf 9150548936441364922432) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 8191264170624869285896) (lf 6376054863) (lf 6376054863))) (node (node (lf 13490004101) (lf 3375481) (lf 13490004101) (lf 13490004101)) (node (lf 55528894341157) (lf 1026915283510263852) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151012419) (lf 1103464381204840456) (lf 56630151012419) (lf 56630151012419)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879456909) (lf 117658214260822) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123812) (lf 7379517379178834346028) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13960298636) (lf 1103512761596231716) (lf 13960298636) (lf 13960298636)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))) (node (node (lf 7896026205551489900678) (lf 123158188318784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 1008923976355463220) (lf 12282388627) (lf 12282388627)) (node (lf 729109) (lf 7010438362724686807048) (lf 729109) (lf 729109)) (node (lf 3293449) (lf 8781505950983259668512) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7969885257028256448574) (lf 1597575)) (node (lf 14966579351) (lf 7084369463003828371480) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 1008923977697640520) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 6272586616372495335436) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1206973497100812292) (lf 3539327) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 30239724199971) (lf 119858982518838) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 1103478675124649996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15973564586) (lf 7453340371076686266388) (lf 15973564586) (lf 15973564586))) (node (node (lf 3422773267) (lf 136349911965816) (lf 3422773267) (lf 3422773267)) (node (lf 11879702699) (lf 981894681472860204) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 16443113520) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 111060741341206) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 1080973870792310856) (lf 88520954929301) (lf 88520954929301)) (node (lf 30239992635415) (lf 8855473082258443518004) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 7453205256490795139080) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 122056528871456) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8191246189211708604484) (lf 2483200005)) (node (lf 88521223381137) (lf 7896107267041817853976) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 9150620998433449492552) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 7453250294686092181516) (lf 6778806307) (lf 6778806307))) (node (node (lf 647185) (lf 810731504870522904) (lf 647185) (lf 647185)) (node (lf 1368201) (lf 1026930676673052744) (lf 1368201) (lf 1368201)) (node (lf 12101460473106039078920) (lf 16442884116) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556974613) (lf 819754097288069172) (lf 3556974613) (lf 3556974613)) (node (lf 62126769446957) (lf 1117012565899018284) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 16443441240) (lf 14027448521) (lf 14027448521)) (node (lf 2105533) (lf 7969759136447480545306) (lf 2105533) (lf 2105533))) (node (node (lf 119307817394313) (lf 136354475335800) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711688375) (lf 8855337975369133785142) (lf 16711688375) (lf 16711688375)) (node (lf 5973401673) (lf 7674593206973476683784) (lf 5973401673) (lf 5973401673)) (node (lf 3178789) (lf 7674755351953225105444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3539301) (lf 130855172161606) (lf 188423)) (node (lf 2885984291) (lf 1117012564556840984) (lf 2885984291) (lf 2885984291)) (node (lf 6778593349) (lf 131956429504624) (lf 6778593349) (lf 6778593349)) (node (lf 195719848296484) (lf 8781623033578455236620) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695903) (lf 1080947482513244184) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 136354475507832) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211803272) (lf 1103473178908606496) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974947) (lf 7305649325995941199894) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 963870384875814966) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 9150404814656219037748) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 76974940848136) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7453223284083444187168) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 810733705034629144) (lf 103914654638235) (lf 103914654638235)) (node (lf 172627486720026) (lf 8855464076158700388406) (lf 172627486720026) (lf 172627486720026)) (node (lf 136904298930377) (lf 7674701293364533772296) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440941) (lf 8191291208715307974694) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 7969903263730184568880) (lf 548875)) (node (lf 6375596059) (lf 8855211858086892765208) (lf 6375596059) (lf 6375596059)) (node (lf 4228309039) (lf 1080983770222166080) (lf 4228309039) (lf 4228309039)) (node (lf 123710025195727) (lf 8191327221019652587528) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7379382255801213173892) (lf 3473785) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185315) (lf 819754098697355316) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 1103478674856214536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 7010501419716539875348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 14631010315) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580074636) (lf 8486322023603420708908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 1103492970520854566) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 7674728322658879438870) (lf 2007221) (lf 2007221))) (node (node (lf 13745439023113) (lf 1080969472745799744) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 123159933517876) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 7674521149379438624776) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 8191237162221244547104) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3457353) (lf 7969903271426765963326) (lf 1335443)) (node (lf 35736342749209) (lf 1008906382290108440) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559295) (lf 9150548940839411433544) (lf 17248559295) (lf 17248559295)) (node (lf 123710025113761) (lf 6493974566855176880140) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9731940485) (lf 117656804573195) (lf 9731940485) (lf 9731940485)) (node (lf 10847144907794593103878) (lf 1116992773615976502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1103464382010146836) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211047) (lf 8781505944386189901844) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 900814488306286599) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 8855337969871575646252) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1103512763341062206) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 118757322850326) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 1035945568885194759) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578646) (lf 7896071254737473241142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804250415303) (lf 6272631650169745866760) (lf 135804250415303) (lf 135804250415303)) (node (lf 3490073) (lf 93469494558756) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 8191291225207982391364) (lf 10000343173)) (node (lf 123705863938193) (lf 8486403077401597247512) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570617411) (lf 1080983771698561110) (lf 5570617411) (lf 5570617411)) (node (lf 1876195) (lf 7969786150348663422988) (lf 1876195) (lf 1876195))) (node (node (lf 1187979) (lf 864774700667502616) (lf 1187979) (lf 1187979)) (node (lf 1450121) (lf 119861130002518) (lf 1450121) (lf 1450121)) (node (lf 119311039013063) (lf 1103486372377247766) (lf 119311039013063) (lf 119311039013063)) (node (lf 202317723713616) (lf 7010456384819777716246) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626131) (lf 963869285364187188) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 1117015864433901612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595529) (lf 16443621486) (lf 132505178595529) (lf 132505178595529)) (node (lf 210014640652382) (lf 8191210137324945391642) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269787) (lf 1035953265466703883) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 8486466144289054965814) (lf 1581237) (lf 1581237)) (node (lf 48934106505241) (lf 7305676339897124077576) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211559) (lf 8781559996377811468324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3285391) (lf 118761215164496) (lf 1237127)) (node (lf 3422904355) (lf 1117015863091724312) (lf 3422904355) (lf 3422904355)) (node (lf 15369576645) (lf 1080990369036763238) (lf 15369576645) (lf 15369576645)) (node (lf 1099004218327990436) (lf 6493929535256949604372) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1140957193) (lf 94568469331979) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1117019161895043174) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 1103500666699710496) (lf 1695947) (lf 1695947)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 1026920777309929483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 1008911881727377460) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 7010429355525432049672) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 7674593220167616217120) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 963856092365504536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 9150666024534118629430) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905540248) (lf 7453367386077380771848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244337) (lf 122056931524646) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7305793463174249873470) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 7379508360984463310872) (lf 10805829787) (lf 10805829787)) (node (lf 105565935550622) (lf 1080987068757049408) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099727) (lf 130851011411976) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 11611185285) (lf 119858848301108) (lf 11611185285) (lf 11611185285)) (node (lf 118211393167559) (lf 1103492968507588616) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108012517094375590) (lf 8191102047635353419796) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7674638256168252833928) (lf 15033663627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 7896071249239915102252) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 16443031590) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 7453376400973216923670) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945346057) (lf 963880277192015879) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058227) (lf 1117012566435889204) (lf 12685058227) (lf 12685058227)) (node (lf 52232641470487) (lf 8781325793804024987656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 8191246169420499304480) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969930293024530235454) (lf 1089541)) (node (lf 1297071879269629976) (lf 7379562404179991855128) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953559201) (lf 1117012567778066504) (lf 12953559201) (lf 12953559201)) (node (lf 141302345375905) (lf 87970325725196) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95118293049477) (lf 136348502523915) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 123158188490816) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1103475377126588436) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 7453376399873705295892) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 123156846141484) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8412679162496524402732) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 1103500669249847366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161176) (lf 7453205266386399789082) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280507017) (lf 15034171527) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292311) (lf 8486367065097252634678) (lf 12819292311) (lf 12819292311)) (node (lf 122609976533143) (lf 7674584199774221926408) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 7453340379872779288612) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 122058944790596) (lf 11074117765)) (node (lf 123708011454609) (lf 8412679151501408124952) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 7969885229540465754124) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 963853892201398296) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 15034171548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 1103500666028621846) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363505) (lf 8191048005539336503318) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6641530511650192507012) (lf 1026919677798285323) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 7084369478396991160372) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079633) (lf 6124949611188743929864) (lf 16175079633) (lf 16175079633)) (node (lf 17249018097) (lf 7674755346455666966554) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407060603027) (lf 1117018060974129252) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581209) (lf 1026940574022533174) (lf 1581209) (lf 1581209)) (node (lf 8120901657) (lf 7231916385199915925512) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 104464745218086) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 130856782774366) (lf 40133852209157)) (node (lf 11476983971) (lf 8855473066865280729112) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1117018066946818148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 56631493189671) (lf 7969669061156398088212) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 2214731785) (lf 98966516621364) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 7379508371979579588652) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 1103478676735262756) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 7305676347593705472022) (lf 2007267) (lf 2007267))) (node (node (lf 118208171548823) (lf 1080963975187660854) (lf 118208171548823) (lf 118208171548823)) (node (lf 434227) (lf 9150449850652492824628) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 7674512142180183867400) (lf 14430134419) (lf 14430134419)) (node (lf 3482023) (lf 93469226123296) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 1035913686403563544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058205) (lf 8412616123096857378880) (lf 12685058205) (lf 12685058205)) (node (lf 1117015867454455960) (lf 107761266884616) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3391797) (lf 104465013653546) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 107764890763326) (lf 1335429)) (node (lf 10671579287) (lf 8412526029114077249560) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8855473088855513284672) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 7453160222693544607756) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 15369281669) (lf 1080962877085319220) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 1103464381473275916) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040681643) (lf 7010555462912068419604) (lf 16040681643) (lf 16040681643))) (node (node (lf 5570207763) (lf 126454307012619) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 8486367059599694495788) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 16443064362) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 108861718052886) (lf 974903) (lf 974903))) (node (node (lf 48930482233353) (lf 123158725189704) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058197) (lf 1117015864970772532) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151126) (lf 7969687068957837836296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 8191291205416773091360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 118760007204926) (lf 4630585349)) (node (lf 106113677910173) (lf 8412580072309605793816) (lf 106113677910173) (lf 106113677910173)) (node (lf 17248559265) (lf 1117015866312949832) (lf 17248559265) (lf 17248559265)) (node (lf 1153045214564843680) (lf 6272640659568023879692) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 6346382602072256233604) (lf 85772108652568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8486322024707295297670) (lf 1116998271174115392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 1103490770289606676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194319) (lf 7969903248337021779988) (lf 16175194319) (lf 16175194319))) (node (node (lf 29138736029715) (lf 1080958476085460999) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 123159933452332) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540187664) (lf 16443326538) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130777) (lf 7453223280784909303834) (lf 16712130777) (lf 16712130777))) (node (node (lf 10268876937) (lf 126458870685798) (lf 10268876937) (lf 10268876937)) (node (lf 12953510069) (lf 981894682143948854) (lf 12953510069) (lf 12953510069)) (node (lf 9076770979996205891734) (lf 6494001586253917896712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 7453376408669798318116) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 8191291226307494019142) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 123159933288472) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 9150621006130030886998) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 8191264172823892541452) (lf 1876069) (lf 1876069))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 1302663) (lf 1302663)) (node (lf 783720904639398026) (lf 136354072854648) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7969930299079227113608) (lf 1103473178505953306) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140753663541424) (lf 7453205264187376533526) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 810733704834072708) (lf 1116991671687872523) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953460909) (lf 1008906384169156660) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 7305541231908302716936) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248952513) (lf 114359544709146) (lf 17248952513) (lf 17248952513))) (node (node (lf 981870491076804746) (lf 1117019160754192486) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1116998272919437464) (lf 1026943872557416502) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709622509721) (lf 96766150443016) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260715) (lf 8191246172719034187814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15235113123) (lf 819749700650844204) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 9150666049822886068324) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012121219110) (lf 7453178241490100633620) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436088337) (lf 100066028249142) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 8412526040109193527340) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624713357) (lf 1103492970386636836) (lf 13624713357) (lf 13624713357)) (node (lf 2023635) (lf 7969786155846221561878) (lf 2023635) (lf 2023635))) (node (node (lf 118209782210711) (lf 1116992772475125814) (lf 118209782210711) (lf 118209782210711)) (node (lf 417811) (lf 8412616116499787612212) (lf 417811) (lf 417811)) (node (lf 680005) (lf 6051207670890045292552) (lf 680005) (lf 680005)) (node (lf 3178761) (lf 7453340377673756033056) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413179532) (lf 6715389545532692463640) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4362592311) (lf 981902379396546624) (lf 4362592311) (lf 4362592311)) (node (lf 122060489244826) (lf 8191246156226359771144) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 8191327239711350259754) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p35703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209641288971069476e03280cd0f2622543bf807f000e445a8a9c32b23b5209e066915302dd1e5e04d8506801303343c98797112a22143bf8827001212328f3c8370a794796038832901d5478e2ab86e4a3bb083404a91dca3c31b3429f4009801201fa8efc3a9224d477609083a902e5476e2158418a3b346143ee51d78a1e019422684b7091d447688e80cc8f3b1e7406651d5819a1e4c44a877f00fd474e032819302dd474644a88370a7d473e3c980cca22f445c157487f913221fc379519b874a466a8e1c065238547368c287eea397114c25151c98326471e07b91c580ca020a8e1c03d00f5470601c80a4a37f064c07b8315224d46f60329144a2bb10841a7512780ca457442b87d5055a00440039126a2bb01943c387a922b945468a882b08f071e0c442912d8f8208d23d0d12d0f4146ee3d287b6a26f005c06691370ed146e642b87e0a36f0edc8cd51b580de089c2d68182a36704a48c4482b902a20aa544ca8901991e563ca80cca3630cb436e479f8076019407b807d0f3e052a8d7d19f084d461e8c38232a35b46143c751ab824205b28d4c32b0831469e2008422a34b227c406c8991019468e3d287c0a34309240fc519f9116206a3b8c7711075467642b876e847344cc11c47798ef2210a8cdc42b08292296389873891172234445479b8f360332426c84d10b6229241fc899107d46660c68390a1930ddc1c847d98fb243241a550f38846202e879880aa32f43ec1c751958aae1b8a8c9c377071d46463229090a31f0de420483e6a2130414884489b913a226c881479f8f3e225c3c0518d86ee0f9c405889d110e1ce28c5c52901d51f3608187cca31301bc11283b70301460e0e2842d021609623e9c37723050ace03487990fa6033435b82b28fb70b5c06691370fb51f4644287d0a30f1f048c2c8850f0545c6034917082e7019c066915302e5460e1c7827b07cd460644e880aa2ff044c8bec63304c145ee04982e9015145e6073841ca2ef0f2420a5175871e45ce87d87388fdb1f6c3f6834c8377013c0dd5171807601ea87ed0fd0e711e3644b878ca21b44341a6516f8cc6447e379911f10b9458604b806904d2458416b87cf22db225c3ed5151a2a21f428b5c06922c1453610180cd014e2a263c988950f151f3604d804d017d1dce5448a9d050e2ba23b8c0cd0ee61e723b3c7cd0faa1d9c3b8877f105245328b4c797019945368a6807ea2cf221441351658f9a45828b1c7d510ae20a28b0c269055d457e1e1841ca2bb01ec002816ca2b702941a591598f1a1fb644b87eca2af0284291c52301d545568a980cca29f453c06647a5910a1e928a9c7a522a322143cb514f8f3243040b647f38ee21fca8a6c009091d442604d81ef2211452e44a87a0a293019c897514780ce00f407b8193228b01ec885c0cd22161dfa3dcc86f0f71450e20f9141874a1052891d1230f9944fe105816ca27b22543e647b5912e1ed2411c895104544ee0e89139819a1ed489bc8970f2944d610d832b0862106288ed11d0f3544ce066910b0f79077604e81dca263086c2168418a25f03343c9912d8ece44ae3de8234a25304a40c047a78f4e21bc3e9512782da01ec892c7a1224722543bf5121912e1e7a88fc89d10f94476156911b8ee21f5288cc2510c7d445e3ea80cd0ee21e6a88ac3b7222710b420a41e1813a0782888c2690559078609881e0a21f0d2c886c0cd0fd6442e44a8792a213015405f487981a6035420e47778eee21e2874c7130efa1d42843c09d03c120263899086882f154436e4415882e039420a477b8ef6202213dd0e9101509e613c827b0e111de63bc8890a20f43c43bec77d11354416059850aa2071c4c3a950e1a1c2202a880c37721ff1cec87ec39121f722243fbc8990fed1dd644587751036108a423c8470efb1df4443873aa1f30fdc3a550f78e161d5c3a150f58e261cea879c77d102d43c638f8752a1df10941d790ed902e200644e88008ff31fe42128775103543ae44d90e9913a1fd2873c3750721439604684e4a1c705a41d7488191021bca3d7c7790f5d438644e8886a1bf1c2c3a150dd84a2190286dc775100a0eba86cc89d108d0dc644687f886bb0dc41ae80eaa1af02cc12781faa1ab1bdc84950d386620b7a868c4f50a05433e38f90cd880e0eb2865c27105f20b7a864c8950fd5431e1f8874aa18b12d470050c380e6129439684a2837701b408581bb011d430643787a684eb0374071803484e709cc13a87088b771cb42dd80730a56129285fc0730a56128a85ec7290c3542ee0e485f6a17301b408981c709b6023a85bc10b043206bc12c50b58dba1b9419690b38a6a03aa858c12f0af942be37e87030b791876293821d0c39098e085806d038e1364047425d84c6034c12e50ad8c5e42ae2938564a15310e4853c11106e5429619686c88b83170437f85baa14718dc3a550a18c5a1d2a84fc7610e95187e29280730992114c252461b8c3e039c30d50998a4a426284ec06d0a4a1344252509b80da043c26b808ea13313442b2509787f21d2a84ac6f921270fcc3a5427784ee0b7a848c7390cc6423e444885f9132217a846c6f90e95422e097813903f142262a6855f01d5421e39c8751110e421644e889aa1071c5c2e8873aa1031c6439d507f86f20ffc1f2507d84ee0cbc15f507b868e0baa83cc4830985) (ReplayFast.packedGroup 6 0x1f743d28c97043610b48a38d75023a49440d881c91b1a38140b7858f0b2616547038df90a4e12ac8e59202a4a349048518260a173325c10d826900d236d4171886f2172451c6ba50b9862636d417182d70fba1e9433981011c06325c0618097023a011c3b58445217206c46c6816f0b1e12246fc8525240542e6216821b01da09647dec26103e6428a3ecd0190fb207bc8c147d982021f6417182cd009a3a447e390b90a023f242c48fbc8fb3406416681c5009a086c076808f085a460c3ec826103e60d241838a0f2417154490547d9885a460c50081f3060d005e7f283130fb2005c7188da705ca3d9e90f8f66802f09a40348313012e493c6b082e510de0b5c33987dd23721e943e88791055a0e9491881a71b1a082c090816f0f36163c245850d1bf2480c2228453002e01146f752319ac248c46ba524f859a38ec189924d9f9a487c730523d843647743535231808202923eccfe5203248c43ec8da71ece09a418982e3244a0b5c20f923d0fb9492e18383f524551f6613480970436041488481ef05c21f6420f9249837a0962918d2311f39491e2a986e48fdb0c4c3f682d69ecf0b347b3446584d20c4c171886f08ca0b5a922c097083e1f6417087cd07e607e2918d2311c11490e19c8418a483015c082830503e602fa91fc51322d248f63e8923ba2820ab2232c26906261f743e882ad0e461f2c8dc8069012e1192918d235246148e641a87a7227d48de19c80eaa46b0b8c919c2cd1f9948c680c821b1fca09a4189809705ae1f6420f923088cb011c00b828b051a19241c684650cc215ac88f523184d20c4c3ee87d1055a0e943e5804d020a0b340e28261011e3b0c7e680470b0e0a2c836838b0bce0f7a917d18500f548b63bd86f2a45304841019228a45701540b052298efe1ecc0e85227885e10528ecc267007a0b5c8ec807aa44b025c17182670fb1488e892807aa443476403f521f8086099c90ec2d723721e44052521b903e109290cc45908ae1c228fdc20f106547b603d9125227d477619c841aa28f06f48a351d3875a473e40087f4a39715e430151c18f961f728dfc0f300860ba4862518d8742458e02d815ca2c31e048aec78d014d456e07983150086099417482ad0f9e1e3405251498fba1f4441a514780aa07bc8e55117a2c6123a888c20f22911f6618987d8a18b024c8ad40a9812602a244ec069222d22660349110912f1c648c642b386460aca3b3c06b0ecd225610291468b7716ec2de488d862e4572442c32123b91e7e08e879e910708148fd488180e647b243ec20523a521ee10291be90e3024c8e0486f86364582436c4c1218901fe032807e80f7019403d408180ca020203ec06500f90ab603482ac815b024c05642d7812e0b5a0e8c09503a1123e035848e814b024c052448d80d61232249c06b092512460358490856301a4158416f80ce05ba0b8c06702e105b6033816c89d3026427440a78126029a055c093015513ae04c84ea8e871c2c3a1486b911a2202430c88d10d5212e446884a905b22344164805911a201242dc88d10c11f9644c87e48ed722143b547cb910a1f2a419c895239d1d9644a876490432254419481f9042207a409c82110251ffe41087fe8f6320843d8484390b6210a418c85b106121a643d886c905f21ec417486390f6218a3b7c89d0edd216644e8868902b205442c483b902a20ea42bc85710e1215643788548f8721bc3e14769912e1da23e4c8970f911bce44186f28edf21f437940178ede005a3b6c76d002d1dae3b580168ed31da400b47658eca005a8c3c0f700ca461a41ac069106944fe0908067227d460e10d9182a1a7027c86950cb813e432a84cc10f213142b608990ac8cdb1c3433643a38e1e0e8a15fc071057d0b7e04f82de84ef027c13b44a580e612920c0c06f0301061e0378186831301bc0c4408f80da023a05fc09b017d06160378184830701bc0c1466b8e1a19aa338c70d0ce119be386866e83b702740ed41df813a077a253c073094d12a603984a8894701cc25151b3835646ca90bc72721ed42fe22d90be84c7014c131507d80e241f280cd01920651f663ec82d6a2e303f410181990f0645c2894c06f043244a290ac12902b9461e8c3807aa25306c40c041a7843201bc0d39128a427196c01a52118ec61d2a907c2ef0ff61fa643d87e8a41b03e48b8520b8eba1b92904c43f0e95472e082809b017e09648e583f1060d472e082809b017e096c12c8305213d06be0378219035e060280cd0191ff91d0e2f08742a35709841ef87590bb61d0e3948742a2cb0c5c07e842106951f8616b87e110ae1e440524e3b85ca0b8c71d501987c23d7230ec20d00d20ea48d544ab8c5e1872041c069010612ac3bf8673112a4592041c07b010600fc25691cb2031481e319825ca40b0874315825aa40701cc25552018ae6180a8ffc40117611ece44a87b2a3fb14a4283519d812603cc174804301491f5600b919d0fa947ee08d818d02d947e604e822323d547de10c80eaa3eb114c23b509b80a6426a157c069055d47ce2008c088f3301b48f940cd8f3203328f9c5df0bb6023a8f8c043229b03c48a651ef8bd219028f6c1150a4a03aa8f5c1151513149c07540a9951202a28e8c35b01d51e4e06691d10f2547a6411877ea347026c0508506a2a3468c11d5111a2a2033241ac31b2221)) (q (ReplayFast.packedGroup 6 0x1ea438c37707c91e4618a82691cc200e443840ab9ffa09a407e83151c76358417282d723721e440554e3b81fa0c541668e3b249921c607e82e52439005e7f283150296005c7a28e2b04d20b9407982d723721e4477488711b393ba6166921f1e7d005e00b8ffc8297052c8084e318a4a128a660c38f0fee206421147dfa1821db20a5c14b1ff912ae182874a84731f7471887a5074a44fa0a5ccc11fca1f7c80c83fd095603f411c8d9d029639fc8d98ed3032608142808f51007e38663c1807a847333042558fe5203208e470c91b31bf246cc2808f2701fa412c01f922900f537e60c98f26998333040c58fe50fbe40641fe8df901fa3ba46ce8f57029639fc8d981c31da63d6410284c10f064712774ccc11bf23f9480c8239031638648d981c31e4e03f48358ee9098241b26fcc18b1fca1f7c80c83fd002e367479b90b9037a06c473f8ed30076483408d8df8998333047ae414b84d20c4c0cc803b241a42e43bf8781227a4484156916b0e461f4c1bc83e7101e052c402811b075d33062558fe5203208e470c91b31a7e3c9c0c9887b21720e947e68cc103ea489c3a54ee9a452471270cd1711d8512ae7f287df20320ff400b8ce11b3a3cdc10d842d228e39fc255803b1da6063c08d90b9241a37e63c091210fa6052a3efd0111ffa3d7403a8238885f00bc1514239802e3f9480c8239085e03540698103236636340908203083a0e9441a84658f9e1ed40e8442fa0323f9400b82391c1246cc02a8203037e023c166846503ea10bc3ef84db20da065479347df81fa09a40348313012e1f7c6fc8fc68fbf0c4c3e7916d0fbd37e607e826906260ab41d2906b0a2237e47748fbf032a134c7e44df99c324892217c2cd011e03f4101826900d20c4c04b8df909a210bc7e3c79b23721f7e16b82e31f9910be189826904061f7c16b82e319fe3ba47df92390a3a147c3a583a51f963f3c217822923b91f7e07e826906261f743ef87d10f860ab48a182329bf346ec256809b040609a40348df91f8d46ee0908f269f8f03f418980970f3620cc8dc87bd106e0b5c11982e3068e14fc7e34df980da09a4189850d23760b5c1718fc70a2614547e58df91f9d46ee1018e918fbe1ee40e84465a4961f3211cc23903161194081923088cb08e40c580fd045a09a41898e911aea44c408e84651b6a015c71882d705c202fc0fc83f322621052889c16f23760742748c18b01fa08b41348313248a06d474882d705c60b348898ee89d2303f43ef87c3040608d26fcc229246d08e607e820300d20c4c04b8e9101aa034c0818d75246206340cd8d8d1c0a0edc0c384130b6216b420f8df91c0e147411c523181a6035420e9131874a0edc91c8d8c9d2308b41348313226248c416b82e105c63a446ba8db5031a015c6c680bf076e07e41f984149d2303f4116804d248a023c3e682cd1d2207e40c6819b07ee3ba47e483b7044a061c2f083dea4631f7c3dc82031d8604740e8513184d20c4c89882d705c60b8411692331b6a015c05f81f907ee48ae354864f0cba0a8a898c26906261f743e882ad074a03f4718c2030fbe1f0c1198e19883e10523f0c45324051f660f79248802f3f941348313002e03e43ec8e190fc238c270cd0191c320354898514184d244f472fc2ad074a104a70cc7d9002e3f9480c8e19037a03e413483132456450410d826900d2025c21691b304c2387c10581971cba18cc3158e5b247e397a8a0c269245610b48d98e1f2227450491c4e19a0321f6400b8fe504d248ac70c9113074a20d488d8787241a063c1db8e1ea227444c80c522b81f20c4c3f0c09705ca00e43f047d98fb23e72660c3a124551f6600b8fe520321f640c58105043610b4130825903de07cc2558cc1031e067466a8eb71e493d9e8c2807e998339d466081971d7e3ade31a874a9d6714cc22984a48fb31f6407c81bd0362072475b911b0f0e48348e28eb31d7e13042808ebc9d6f42e413480690626025c156916b0e4619cc75b877f0f0244841f19231023a00ec0a58765232619247b352318f6639d48e5c20b0242074275bc0f9241a47147598ebf098212e475e861f1d6d3ace07c920d00f600fc75950b981f20c4c17191d88fb3041410d8269062610b412c81ef0fb242e43bf913d247546ae387870b07bd42e6082825903e607bc13080f9241a471466092510e963af431a84c11d7d1f6613480690626025c3ec82e31d220474906803b0efe1e0489e876522420ab48b5864902961c8c1f191931ecf15ac3b787f48fb303e4134831323b20b5c74887dd230a483200bcfe50626406400b87d91c62369c17280f31ecd1f663ec80f31cc11f6613480690626025c9278d6105ca21bc16b87ed0ce61f748b691b90d961f443c882ad24620e940d38d8d04161e5428686b11c1610ce19c86c8802f3e7400b84331c1112ae1db8414886740647f282cd020a062c026808f043609a4189842d230648d413081ef05ae3b0c3ee8fcd008e1f2c3e8828b055a34fc1c583a507be46ac2f3818720da064479340179fca406400b80f3086638c46b082cd04d20c4c71d82d70fba1f4415683a5085a48f2219c0171f3a04040768fe52032086c3ec8c971c0642e492084ab05c24424280874b086649446f78d750392162470244aba0323f943ec90b90202380c06180ed04d20c4c43782d70ce6) (q (ReplayFast.packedGroup 6 0x1b6e0ed81dd027217f2076c2e304ce1fb200bc0171ff9030e3bf807e815745743e74081812a01a4190820d2239005e04080171fca02ac07686db01ee03ec0778f9d0fba062c21d8ce11c5634a473f818f033a3b4c0618f5899c310ec6708d291a7a387c8d9906a9a7b062c0cb8e5d0c66098410d906a9a530c6c134910903de0b8418182d722923c5a670c18b19c208641308633222a397a670c18b1d7e18cc130821b1c151f7672d8d3d031610ec3ee8f23031e065c75e9069221207bc1818eb704b91f767ab911524391b6e00b91711a5202ac040801719c21f7407682cf1b4e03c41188d610db636348d990b28db701541678c97032a0f847028de5065610ac36d8ab7017e18c46ba47dd859e1f72670cd290156005c67082cf01fe380a694c01722e2005c21d9143233642ca670c2cf1b4d02ae7f2831b00d2025c040818b22da02ac6948ce11e6e06640cf81931cfe3d647698129236646d47a58f5b040e3c0c7ab83b31ea614746fc43b38b62133c0c283b31c613c0e0cc8e7f03263b4c8d98f4b040e062c0cf8f59025246d47ad831b00d2025c2898df98f36446c20488349a5302ac8b68081002e34a481991b31bf13b7e05e81fa9d8300f403f4ea782961b22744c65d242537e66fc8f9c9ceb00c4096812f24061a0e34186890e1134a669491b707c23a9c0cc8f7e9a5334a476f81991ce934a60c781931d1102ae7ae80170876466c00b80811fca45b4694843b1e1a0c6c0c58ec104320f847818197205e18cc12e81ef01553b06088831b03163b02786c01701023f948b68d29226a062c21d831b04d201a404b8f0d040208741f0902d2062144c3cd91b905ae0b848848e5105920b9c7db4f0d82220c6c760c25903de3c32694cd290222062c21d8ec10436098431991b71d7f3afc0c7819d1e493afe73a81971d7d3b0621d8ec10432382e705818f227d3b06088818b04c218cc72fce0b033a0f848174d298222062c21d8d290436098419591151e4e086c105818f032e3af475f862b1cbe144c7604d29863634a4786c3e101570b240554d29887604440c583e11d4e34a40c7819d1e0640bc10c83e304c239860f98eb69c170f847534d7586061d2a3eecda71aea063470590b28c3b154c1b9443184360962055ce5101563eda1d9c3b30776031622f845d0e11030e10c917c810302047fe4083a2460aba040c083018603140768fe5002e45b407b80fb01de18746708f371eae38ac0408e7f221207bc18190a3087206f412e4081813600ec3ee832b0862086c44091411ea61dfc04084b30a023d423eecf4b0fb23b4c10c8ce1087606c47de83e28fb30ea408d88350f4e05b230ec08322da03bc730808322da03dc07680171e1a18743ec8f9c8db707d436d47d988621f6230ecf0d010645b407d80f71fca031400b8f9d04d244240f782e106060b5c3ee87a50fa220d41d281a70c3a3c5e21d81bd04ba46ac851461da05a18747914f0d810645b47f28017206603dc7ce80fb018a10c4195821b22821dfc88a922500760204913832b0436026c44091bb1e2e12cc2808f0ca4530f242095227a22a46ec7915225a37639d221cc44108721d2a819c3e120651b6e3a586db017a0dca90fc525094948761f0902ca3ef149c26d8564a3b3133c25447d984361f628cdc21b235145b600b82cf1c1145261d291488107020c7fe4fcd84ca470c89182ac8473134c04740839fca005c11c8fcd0105454e2989202a2631dfc890c51310653f367e6877f227a466c41a4fcda3860b247e650358c5e0982041c0831eb9408e21a874a81073f9400b8083020e0f84728831b0156454a36bc83b0a850f8e10c83e2890b089c0c043e3887606c412c408384723f9400b848502c6020c10686d7041a448418d8269012e01a489891091d4e047401d807b0efe44f43b2883522d6192439183e30ad61bcc3bd83ae810708e404183e10daf38ec7284083802e3f9411c80830909121e36b874a81070f8418d913101063dfc0b1833d090e454c18d91c30efe44f441a916b0e460f8c1d790ed0845121e8c382c9007a3eda041c09b00de0c6c134809700d208648848ea7023a00ec03d877f227a20cc3b2916b0a1a111424380eb20460cb404190350b6e14848184485890a44fe1f08f02890b0c6c89f912707520484242915385923eda242c31b224e0ea4134809700d200f48e1877f229644f4419876502de45ac28684450b1e12143399203204544c6170830123b23eda11ccfe5002e45b48b8823901a6454a11cc2cf0472382e8db8d8c847310ac195831b04d2025c8dd8da704720b5c17083732262104c1148e07222214842898e0b0db2380a8e0c64f0cd5397e18d8269012e01a48b487d11cbd46ee10d84310656104c1d29238a2db005c8b69171859e36728b6d1432165451e03791f6a2870b3c00b513f841a082c7815121841a080c7bf50b387c23792835c3e11ca138ee01c8e3aa0971b6c3a550198c8a1992808c0ef007201ea7e7c62f04bd391e1148e469f97099c16b91c105193f263648fc78caa1aa27dfc44709193d1635f80ea9e7f0e9441a4ef9846a029c3dfc78d0f7d3ba690c84769d3714d42194e47867242ca3c8c64f0d51052e32a8696802f005c80840ab85ce487a00bc14b20323f9400b80ab0f22391c774819903263a6c8d98ef89dd300e407e8e3ba2c2) (ReplayFast.packedGroup 6 0x421a956c10503ca02fa955c0d1019e115402e8034a55313b430b5113841604840c69112a54f07ac0b052a58bb618e49249088a54702cc28352a184ae156431f529f9536051c4fa529d8eba4a6e2ab8640a533051c47951499112217c33050c78e621c22420c761218d1bb623388410b1a1bb437886651ada0e42420c841108a218c3ff9148a5271bbc1c9528f8ae617f48b685c2a50f43ec1c95205843648da865c64f0f22432c351514189ea1422884c64d0cd53fce88483909f5f13bc283447387f202f4185446b88d611cc01a4fad880e109243bc0a1013e3f1a42dc85b10ed3d0e8a088668107020c03f4f3d8142027c37e86a89e6b028404e86009d9b0c6c4194e85a10a1d42714c0a1013e1e4404d802d003638a273dc36d0dc939b6356875092571af436f48c58fee43223ccc3d91e7a1e64947892d079e24ac1eb88c51c970de438c85d7028e43fa714c5090a0e154423b4e258cc635b643187fa9223222439c490b813602740fe48ff87e6026c04e9292917f037406c80a1013a4a1c31186008f331e641e783f324fa10ec21688bf0136027c47f8e4b05d23fca47fc3cf07e649f421d842d117e027c7d782e1003600ac151870d07e6482493e48bf85c2028404d801b013e00ac48883e11c9a242c71c4799879e0f5c1ec8f3d24fe1e6421d842d0136027c04e88ff11ee0de445f891107d6389c7a1880f05d2246e1b8919292230b84050801b013e00ac7148e2512171e4415148bf917e0364067825b0142027c6b6890b0ba205a448883e10f22246a488c0cf0142027c04e8efb240a18044884d6d814235b248dc8f705c2026c00d809f00560a8c48d82871c723eb23ccc02907ae006c1e7815707b23cf493f80a1013e23fc47b88bf0e320de473d879907c21e4448d828723261fd440083af02d2245c4858d6d8fba24423ccc8bf0052006c0ab80cf013e4a447428e6d032606540b48d6d1d3a242c3cc89169cf7028404f879111ee0b8400d802b013a0a8c48d82871cf63cd40c68ecca52f10244044e4d85ce0b8c7264fb191121fdc8c94e298136027417382e31c5138e671c82e51f614a56050809b0aae141a949c25103f54a4645f814711ed48fe39290e29e7b249c1f9809b0052006c04e83d7079e48fa79dc7ff1089389604d809f013a389479d82e51e794a3e1f8809b013e0d7c185527f81b200a40c4928724fe2442945c71925154a364068802a1b7436c450528b875e1cec3bd88929f9f1c3c7e752898aca141a943c0a1013a480293fc02901b249fc0c052858e1e43e2941c09b013a092c0fd52818aa2190293fc09b013a06c40d581f6a4fb026c04e81faa4f721ac450527984fa09fc384476580d209943b2451b8a36113433c8492892319e424852778242209a93ac0990a3220ca939c321042a45a2938c0f301fa354a937c265051549b611081daa4d71c6c3a852698222499e10d80eaa4cb0444931c21d01d5498629984a8a4bf0c9c179925d84e20b7a028c051011d496e3ae86de9137226c4435259a0ea3fb433c9062a4af199c92ad08f0e71494e2ba85b508be1c22924c06f249149463818696a49f1b44926c777111d492e78b9080a4271ca4909524980e61702922c6cd01d938fe18983151c7d490634682bea47f05740fe52138bba484a8acc04322b148f6917878ea35b46b4052523b81de48e601c80a6a46f027c19880eaa46b03e403d52338656104a918c137210d489e22492258ed21e02413c067104d487602f8034a4271d6486f51bb8626099c17182d6a2b30ba40529159069946de2d491b58a6212a28b6c52b22d94556102915502e146ce11083310825466e1b8881aa20f1024883517d817a07fa8b7c32b0839457629a90a493bb191433149cf90b221724e0c64522dd24f62f5863c8eb71d6c3a5491f8ae617fa0b0c12b03b5056e0b0801d02b50efe48f83bf13ba1c2c49e89c10e952566385915c927b0254049809707f20fdc49e895906ee0fac40887e905de0a0c1438ed3139d432e19990caa2e3198432186a293831d644e0516d88b612928aec7570e9545261c986ef0cc9450e86f86fd0cd945063ff838ea27f08b431e511d89ea1f721dfc3bf222b222445251098dde19821dfc80d077d42ce23190d0a0d710041f450698e62170a819c75f06da1b7a818c1110c72087485a502d8eba1d2a7fec75d0aba19027f2c375080e0eba7e7c3ef0e953ef627a86029f6f18148814f9d849618ea7bfc80f06e243224c6c0b50a0d25ce32786a2877f025404b83eb231e0fa41bb8973080225641df898c9ebb13d42fe4f5b8ca600d27abc7470db93d4e04684e69ea30cc420c4f4f8e1a1d2a7a5c75f0e953cde14a83a29e4f118c3304f238ca6194401a4f17a33e1092786c24f048203aa781c34705d93b5e0e181f89da7193c3364ecf86ee0faa75fc88b0e753af61bc840907d920a6034882922ce446c75bd169001a0aba73fc09b020a03aa3dfc4530996128a119c2330f7e029272dce7f0416396a73fce7f1d9e084c7a74e7f8422083410a8ed69cbf044c7e74e5b841e08347834e1f891e47a403f4a89843a044c5444e0ba2961e2a701c6550d45185e30b8df98ae617f26f2c21f0262076a6c6c5e90c7535d605287bf046934f609b81da9a531084103918699c308441d4816c8fbb15cc30685fc83c704ac10b81e303b5)))) (q (q (ReplayFast.packedGroup 6 0x368e25b84b920e618b48374d9b8422477a456cf0b00e601b44568e0100da35fe708806d096a38326afc89b114907c60de802300320e7c0f881569ab319e44714c9999323802456cf0b00da22b47084d55862a09941748d5483eb034400c81f49aab02a405284810f1e1f4415748ad915a354e039806d1c0235460368c99896237da4d9c07300da326464a84b1192522b67b1826d1e163c3c317862d095a008c00c84fb0a023e3c850839f115a35441648d552572057c070802507f207ac16f806d24e2038406f818b0792104c6ac89b31b3e374c1f08de89aa309b47b18f0b1e1e13ec28084ad1f1e22b4850839f0aae18bc07080df01a2008c00c8d53254e35541b982f507f2055c07080df0792104c6a88d5980e601b46cd8dcf07c2378a6a8c07100da018c6e68dad1c12359c6dd8da11bd60c846a84d5580da377a6a9c07100da4b226a8c0990a2e47c24d9c07100de01b46ca8dcd1b5a38246d08595062a081404c851724ed22b631789b3115a0e84011801921420fcc1eb8156936701b485084351bbd22b620f833d115a0fc418748ad936601b493880e100e601bc031802505be22b46a88d531ab236cc6bf8db91b4636d41028d550a2e44ca6acc043218935560ca82050475354e038806d062a0c4c6de4d5180da49c4039807100de018c6af8d531ac2354471f82050a2e443a4d9c0e100da009417082df136635541718d589b5f1c648b990e693670b941748dae926726cc4c2834712653e3e01380190e1a11da787c06d1c293c2e785806d1c2a09b47878f629f13008c00c870f02b93c4e0368e0c9e173d8c1368f0b096612f40398f130c4e18c469c8f2983864b643a54f1380e601bc011801920be3c640e1862b02ba3e4c1d080f7032608143c18fc09e1709b47b18f0b1e1f18a47894f0b80e63c2c78986350c623c3a785cf0b00e601bc011801901ee3ca478e81c3040a05741d087831f853ca625b90710c623c4e0e192b88f071e0c8e14f0b895a01cc0378027004600640c58f0b08ee05740ac870d21f218d431886291e1e064c78e84b71e513c3e7cf84b71f2d3c2e039806f1e1e12dc8238f0b0c563e22787cf13209e3c3c31581931f153c4e31386331e26064c7c75305a6223e42980c0fd0cf53d8e7b1931304d93d8e6c989c700da174c7088d93138e174c98088b304da12b407180d100e601c40318027003212dc98584770e1a3fb498a906f137e159428092590902399436a86d900724ae43a59015037a4c1418a8fa5229a3d8a985c4b320a54c066c989c704da12b42e992f526014c2683084c120c509b634c84ad01c60344038806f25c612dc25984b926163b1c7628eb51d3239e476486271166159427d85011d86386c28b930d007203bc4df867926123b2a135c26d04d61dba227c679064645a48b3849300261144227817307560e9c993c7370ede221a992c1950b2a235a991c06d1c214c8696a874aa63f06f4988531d8c9a19b298dc7030dfa16fa96fc071050601b416852b9804600640ae928502b119ee18a80630f2a1e6c95c8769223619ec33b8123024a0ab43b792df110e1cdc47553198132225298bc32123bd4c5625984b920a641bc83984fb261a41b2989c4ad1b264bd2988c82525aa3d2a984c6d90daa3a8c3a58315258e4c2474652c780c64b1c1029144a61f1fdc1ca530d889a145c07180df0ce6188c2c784eb09251a660398eba8d2b1a6437e8694904b037c0688824a617009c00c870d08ee32f2984c1c925a94c1e6c985ec83eb07d405f530581be4a9a981c5fb09fe07da980c07320c53e260c98f88a5ff1c4c3a752fd89ea1a8a8aac3a90642455297dc58f0bd94be605e850aa5ef099495c52f5838617da412c1c904c113ae41284eaa5e7100488152f1841649da977c0df0046421a976c0e101be4bae214841aa5d31fdc1c752e78c8a1982972c2870ccd4b8e0368d7a9c3f00540038e1ea5c30f2c4b64eb180de01b46ca4d7380da36b26b8c0731ae212dc25e8eb09ae301cc0368d73095e35c296fc16702ca44da96ec4b71c294b5e039806d09c933061ba8cc09c273d0c4ee4dff80e601b470986791bf9364e6c98dff25ae4b6e07180df00e601bc31192db0c413e8e7758db903263da2771c8db1356173c4cf4dff81c6037c39486229b270f6496b80711bfe3fac0378f2d25ba364c07080df01a20f741308fa303260f2c46483a9083640f26ffd2d725ba37fc1ec83dd1b2601bc06f80d104c23b8c0cf88da9bff4b7496b8d93032e4b4a6c9c07300de01b47078d930b2a37fa96ec06f25ae01cc2e089aaa5b715cc2df52d7a5a6062c96b92d500de4b6c96e8199031e3b9296ed2d325ae062c96a92d925b64b1c74652db83164b640368d7b03164b540368dad00de01b40c68d94a5b3008c00c839f02b94b5e38587410e954b5606f80d104c20fcc12d50779fde419433c9076a5a70f7446d52d1880e43c4967c423259b207c453517d87f245f2965c7f707214b2619e82d0a58f01bc962c193033239e2961d2bd08ed4b068c988c6a5334a6445d52bf91c6234c24188d6a57b01cc03892bb8c9a1a5a95cc31511391d9e3b382aea1df082c10690eea56f04dc09681f8a56b09947b3c323055d20e629e8f67107101360268103011d4ace29984a48d57195435552b18d8a195434852af888e13fc6f845f98bf2) (ReplayFast.packedGroup 6 0x1b42278e0100da37dc0368ced0c6636b2676c4af1e25113e002807300da113c70049338c621d2a0facfc303e9146e03980710e5a1a5a227c26d075605cc0028dfd1d0e1d2c318851b0b32113a28dc06f00da36242578d8e889f113c1368173000a0eac7438ced1bfa1d2c31889330046070c00c815d074205643ae87610e82147410485c501c20344036850b0a36140c97c83731ae237c49578db71bb6099402593009ae312bc6fb444f82e600141d58e8704da33b46fe874b0c6224cc3ae87610e82147410489b5089e142a499c06d1ae235da227c985115e171407080d100da018c0e188d70462241c22792f903d243a41b98933110a3662743c06d004600643878c850386057271dc15d1af537f60368d7b03864b62676c00503e301c40368dcc800b07c401f8005075609b46fe8e3b0c6618c4676820901ee01cc03788b11e3d33b60398e8719da3ca271dc4ad000a0eac0398ebb03864bd43a092b89bfb07c425e800500e641826acc3a910f522c60c98e1883e305cc00280732091001625b84b302e6414425981730b9a0eac259817303e218cc00281931f2107c6002818b096e12cc0b983ab095a01bc75a81f103263c520f8cf8901be03444588f8b03e2482413048b19f12038c06893050ac900161d58173096600140e18eb4800b09b40b984b3096e17342cc82130a3a22c482888a900e601c40318fd9000a402436c86951ab24162458c173096612dc07180d1095a09b41d5851d0b9a1664458856520a122c646b82130b8a1774475873d111220fc2c6856d02de19ee30588150f5517360378f1482e70eac1368605095a009c01180191bfa05ca28dd11d116105ce1d58eb902e6124c9718ec50a0218cc70d85cd1d19124e0378e7882e738ec136806f02e6166473c41739d7209b471d84ad0a360eaa03bc31501f2018c0029169031601dc8b3867b0926004415481729d3310f4811451ba5c614747c780e301a201c403780631d8a3a6473c84fb0a0215941098ec31c360264226803901de13ac28d8ecb0db23a8c18a8005258e062c9888e8c9d7338ec03684b71af51dc63b885409c7701cc71d8eba9caf09941564e3b875609b430284ad004e008c00c8dfd838611dc95c815d0e820e842f98d330cd9373e357867c9aa71de439e4d3380e601bc38186fd0b8526ce357840724d517360c985cc908b21143ff83948d331c5c39d45cd81ee38ea1d5c62d00de354c1d584b91e5e12b413686991aa617341d584b3097237f4699860524923b1c80a89b31b9e428c0c98fa49bfb01c47f643ab80e601c47f0807300de3c7c34c8073201a09b434c8d530b9a181403983ab032e064c75c8d371f2a26cc85143ab862a354c07c826d04261a642e686052492449c8ef83a507560e9c6fe859311ae0f741e989b521fa253a6fec0731d7234dc81389b30e96038406f87610835373e28e806304261664457800581f20c5441988270efe001403d45cd8c0a49242e6807100de018c6fe88ad202a3fb479784fb0a0203e418a821320da373c7324dfd8c0a49242e6807300e201bc031900b1e363f746d980f904260c5427d850120b6395c6e7d27500721e2c05345cd895a3b8c4d585cd07ba271a6a9c26d0c0a49246a993231b9e01cc037806d1ec5354e0368e1104da181497189b3249212b46a98f8f1bf61d2c85187591e1537ee039806d1c0126ce3a381f10c791a6603689b31af626cc34c84b91d8d26ce13689b30c5a37ec3a38605249212b407180d100e601c403782c903e218f42b286d90d2a37f425c8fed1e5e41d42cc8679136137f60398db309f601cc038806f20ce3f147f08f1f1f3241742908323263137ee3a38605249212b407180d100e601bc03681f10c7a159436c8dfb1bfa3d8e6c58593135537ee03880730d2a1814924806f00da373c6c88dc91bfe16644d84dcf8b2226aa4d9c9b30c5935fe03684351afd26ce4d9843d0e8a12b407180e101a201bc825856505920dcc3ac863705c237ec7b188ad097214047d28f2f1fa6373c7324f6384da1814924806d1c223c2e136806f00da16444da8dad1b2a2294992888907a60f243fb894f21ce259a6fdc07300da38040398db30a0201cc0378f991f8a3c7c72c8dcf81ee064c01e91ad238536ce82484bf20c526ce25680730e963e3c4d988ad1a6e12fc69848ad896612e48294435897210d2316c07300da18b443688ad1b6637ea456c4b91c1918b69918db3086b12dc837426d84da3d8c78588ad086a373c25684b3097234cc316874b03e23f027e1c02300320fd41fc81569f8301bc1648fd31f4a3cbc7cfc03d1f2f03dc0c982051c313e4e134889c9b9f09b47b18f0b115a10d425c8dcf03e2038406f807100de3e947f68f2f202a03dc0c9820510f60c548ef83a525d640fa787c287072a38fe6b686669b9f12b425984b91a6618b43a54d339f1e34ca21acf0b115a01cc21a93089a730c6c8b54435915a3d8c1368f0b1a7218bc31680731f3234ec21a874b1b9e4bb48154dcf80de01cc78f8205032603dc0388dbda62e3f8221ac06f00e63c7c102819301ee34ec0388fe101c203440118019074a21ec80683c91b7a1d2c1cf843502ae0fe41b94dbd80e601bc78f80711fc21b648338323224d368e4f08347132534e631680731a7218f40f8874a8c5b01cc6d18db30c5a41926d9c0732611)) (q (ReplayFast.packedGroup 6 0xc5407e81f50f1a1f52063c4ad09fa081408d806d00c6111c024847f0c0a364c45a80cb018e1f543c681731acd22d627e820500e201b46b28d571ab60c5407e88b49acb01c40368063054e373223fc049088e01c403680631b4e166423f8d65054e372a6d3c205023601c4036816f0f461e340b98d571ab6359418a851d1d6d35860c581c91c6a35cc08d86271ac2111c024820500da13f46d380c70a3a3be46b24da780e201b40318da71b7e0a9c6ad4da7840a046c038806d01fa3be46ab8e691ac93586102807100da37046eb8df5062a03f42cc851d104d10a612f8077019235fc71a86310392062c00284291ac2145c0368dad00da377c038806d1b9a03f4102811b00da018c18a914f075237aa6b0c06d1c1110a612f8077019235fc71a86310392062c002811b01c201c40368063004a10a46d38dc51bde37641028447009203f418a87d50f1a1da413682651ba236d416f82e105f602946b0442981c2037c72c842924513ade10280fd104d396612f8077019235fc71a86310392062c0028517023601c40368e590c4e24cc64d8c89191a323c734c2130b3203f418a88269cb301b46b982051cd2396407e8dde9cd301c40368ddf062a373272cc4ad0a2e209c2c78e378b324c1a71ace2f013201b427e8e089c5f024c70ac06d1acd1f563d187d50f2935fe0648d76916b046c97d882690fb1f043de87a510661f5623f816e8c63032403b825f000a18c46bb423381e208ca318c06d193a18c436c8e1700e201cc34a806d023601c403182c91b9a37dc6dd8679088e012413288b50faa4ad2318c4ad01c603442b286270c62177c07080d100da3a643a5837307f2241c316c5991c29032603b81c904be12cc316887d019214047c840c990fa01dc0e480711ee621f412f8005007601dc08d8d7f0392062c0318e3701de03241648f6a9aff21f431680770392097c0028d7f01de03e47174d7f895a07240c5811b01c603447be920d0efe452c2278d7f1cb238d436586270ac935fe90687810f1a00ec6bf80a49cb3483418a87870fe60d3471b8d7f85c2046c906877f2296338401282e51f0a434c7bb487d8c5a097c2598005031601dc6bf80f70076488c256811b089e21f46c992fa9aff081407b803b0316046c3138eb71df235fc2278e688f43081408d87a11cb13ade07b85012446396622790569aff03dc911462d84be001431680769aa3081407b811b241a0c543bf9185229644f443e848308fe3ada064c09304ca03248e1847b24490326132809301de470c3bf914b227a1d940b7847d01920aba316c1c9096e22c47d0407784be35fc12f80051aa201dc25c88b11f4901de00280770c5e097c6a8818f023618b4109851d0b3237ee33d844e8c5b097c25c907280ef097c03b89c71bf6364a03bc25f1bf601b4002813d00de35440c788db039a08b425680e301a218b425c930b09f622cc2b28735096e01cc038802700323fb48368517089a4c544df848324b21c5423b86d90daa1cdc7a79015112610dc03b881f130e08442124dfb8c0a166492489aa9aa3097c6bf80052646064412f85951aa237ec72c862f049649244834e59935601cc03785c10c0a364c2e989c69bf701cc03788d70b8218bc46d4d518322165409e807300de01b40e688d70b82236c3068d510a024bbc09e81f7117537c61e4896c9b371bfc38383bc854f0104049811b040a05cc078878f0f161e943b58833054e05b26c7c59911ad113e109859902dd097e2278dfb000a01cc12f900d1b3600146fd8d8f00e63ae26c7cd8f031e01cc0388e591fc248343c0878d2475366e2568df11f1e00146fd844f1d96366a794c2e904ca0c548df917b083e1e3c3e587d124de0ab41c583a507bd3c2e06f80d10032096412d8841017d366e0e4825f1b1e063c4548d9b085a2094315818f00e601c40318fe120c24034832831501f6483410991309b37363c03980711fc24184806902b062a03ec6cd4df1889e37ec03984ad1be236cc76587d89dc70d1c2134ecb81c603440e4863326221592761c3151b35097e6f8825e8fb3412425e906084bf10ec03984ad01c2037c068807100de008c76193091dc63b2c12f82591cbe155c0c590a905ea0f240ed84131cb63f8478f8ff90fb240aa765c3f91d953b8e07180d12146412c2b24ecb80e64c2421d80e101be034401283732096155c0f392d507920b7c2098ff91eaa0f848154ec39d8610ec07080df01a200940e4882504b218d43a583f905be0b24039806f1e3e3f147fc8e59031e0b9c4604ec3887601cc6f88e611d734c242808db29cc3037c06881c9104a398412c4e8783e61d2a6f8c0731a75113e2278df09bfb084498b4df180e63e626edc199007636de10291869163081407b803b1161211e38b88470b39366606f802303da076a227c44f040a363e03780731e3d362691e8172889f37ec002819901ee00ec227922f0f81113e6fd800503320eae07b823484db025c134876883eb01040b9c0f1014d011639883bc800b09b41d58173000a113c6c48dfb00da37dc256851d1d0e038c068856500e201b40318023003235ec0e1931f1b5a37346c786d90daa377c18a874b073e07d40ab8d6703d6024c022914d1b41363e039807100da1a5470b8679137d36260b980051aef01cc0368e0119db37dc2578e0c889f00140b983ab00e6) (q (ReplayFast.packedGroup 6 0x16a43df4cd1850e0bba46cc88b0e7122d63028d5e915f178c2e048a9803a00c423b487d8e0a1a5a436c20503264c5a413c6d3249a1cf23b3c0f90ecd209617191648ecf387c3b347d58a6a08a431047c58b9215a42d047a193da174c4fd478b822a044431d477d896e1f6221ac4351c1a21b47084435886a4c222cdc0390b3517e609c85f88dab1e9c0b8463184ca0c84156416184460582316c659006905ce38981728beb114c71845cd8ebe1b8a2cdc0ef235a01ea2c1c52d0bf618822a0c1312311120632d84f30d4511fe1fc902c88f700ec91a443f844a106a192c6af0ea222844028861075a1bbc33f425f80b202fa12dc25b10820962064c7150c8a452439c40c78b9226aa03bc6791ecd0016037825f00ee001475884b91e5d001603b825f000a3ac425684b308f601bc0638ecb1dc9001621f80c900de01dc12f8005027a12b41168325096612dc23d847f03fe3cac03780e301a201cc03885650e961b5477a8f330d2a19e448e447f896601bc06385011e2910fe03b825f00de01b421f84b31b2910fe03b825f000a0c9403784b71e561d2403784ad1d961734772806f0a0200ec07b81991b12388a064c077000a032421f832488f701bc7c78cd0887f189c319806f087e113c1048f30889f01bc772443f8c6601bc772819901ee00ec70c432580de01b403b8d94819301dc758825f00ee031e03784b71e5501de12f8325096612dc0649051018e01dc256843f1d9618cc38585f6887f031c0028325031e22a412f84b3019201dc08d84ad01c603440388063089e10fc2b2858f0bee364c7c88fd90426147407b8d51104e402419186d920b1113e0028325031e097c25980c900ee189c7c880f70f410c9606480c700ee001412f84ad00da0c940c6844f08f614e43198c8908fd11f637c86f50b8511ee0648d76889f12b42fb84ad00da1c2c676853908fd0c9606480c700ee097c2568325087e17dc6c9844f0c0a34ca227c06d0cd6237c2338df6887f11f42fa43258192031c03b825f00da0c9447585dd19da235c313862c864b031c03b84ad0e6a17cc06380c9000a046c12f8325095e14442c7806d11b218346fa82131bf50c9603b85c5018e032439e888f105e22243fb8887000a22a408d825f00e201b403184c7088e01242c1846711be1c34389843f1b8e24cc3138324887f4214135876d2182113c6708752864b34cc23d866e819303242568077000a0c9421f818f1f1e11fe0368e0d1d9636b223ecd8f1b2510fe03b843f0e7e12b4063825f004e006423b92bd257e177446d443f818e22a419280c9095a118c03b85c5000a046c12f8027003223ac23b85f30bee10fc39d888f110e20bc23f92bd11c611f424084c70076150410982111abd15062c78f8f00c605bc3d187ab102a1da42a08ecb0c4e182c7d3454180e601c40378fe91f4209ac31585670b8511fe06388eb004e00642568477087e01dc2e28f8f0bee1cec44487f7064a032437e866d08f624cc3a586351f4111ee141839d25810c96002818d018e01dc12f84ad004e006446d83250e7e177496192be864b00140c680c7095a081403b811b04be009c00c88eb08ee17cc2c7816f0f56205421f83250a3a182a21fc7110e2a4af44714325895a031c03b8005031a23ac2f9858f1152081406484630b8a046c12f873b111e221c41790850ea61d3c28f8325104e03dc26341738efa1d3a064c0050192063406388a901fe081412f84b700e201b40b98d671b9a13fc704847b1bbe10fc02382c91b7511ee0c683150b3510fe12f844d00da12dc0388dcd000a063410280ff018e22a408d8ddf059236ec3b2912a82e7010477c40c984be12dc25680c700ee03246b992d502e63e3c3a540c98192097c25b84ad1f1e031c03b806d087e359c78582511cc110fe25b8d7288531f3c15740c984be031c03b80c9000905ce21f8824819301042568f8f096e032407a80930a22038406f80d100e201b403180251ae6373431a862b0e964b7421b821304b20fe405382df0f163b346ea40c9895a17dc3a093211ae5031e002825f00ee032421480c702e611ec05185390a0d11ee064807100da373403b80c9039235cc25680c700ee11ec002825f019210a40b985390a0e17ac2ef85111f1e062c2e2811b00da11fc2cc85410b36026404a8e071b3a18a46cc874a8b3703fc102811b00c621f411a454184be001408d80770b8a062c06480c702e6144423d85df0bd611fc2cd80ff040a072418a8323063615043e282348a83097c07f8511000a20ec2a08631027a1b4443a87e505da248c8be89428c63493c39b447f81fe081403188af136a11fc0b7447b84be001403b80c9018e05cc28881c90316171408d806308f6163c2f28d73040a03fc0b788b3138e11fe3d29155104e1f0418a823b0eea1cf223dc25f00ee12b471b89aa82e711ec0e4818b008201c403681731b4a0814153c0f11df105ce03680631b5a0104049811b040a03c4153817288f73c4c03685011acd10a603b80c709f603240e4818b000a046c12f807100da018c27f8e2f085211fc6e38da9040a03c40fa82a78f1e1e343d287d502de032c23d82a688ff001402080c900ee07240c580f51ae6081477c442981923852063c0c900ee07240c580050236097c038806d00c618c46bf8e35085235cc1028d6109fa031c6e08dd71aba) (ReplayFast.packedGroup 6 0x4f3e2e485d7147122064408696a79b08b432052d5850e4b52298c53109c9297652e85d50b9630ba9e5ca7b0b9631829e4cc070b9629129e3c40710114f162e985d714054e8e01493a2a78717242eb8a04a783174c2e48b24a77f1cb43494a5d94a6171c52e53bd967a172c50853bb9c7e0e3a9dcc5bf090a16e27a1c2871e854ede0028930a76b1c6c62f53b381aa034c20d53b196a60a1c5d453af88a6129a9d6c55d09c94eae2b48c4ea753101c21153a788c603229d2c5e91ff94a062ed9280a747006c0ae890aa74322847c84b5596aa0a1c5d5539f88c613729cec5e71ff945ae395916aa73715449ccc08d0bd2139a9cbc71d109a1d3a9cac347259d4e4e38e871f17a54e463029118a71f4b343a8538d880e41747c8538b8e4e4e263ac85e721bd4e1e3ac85e725014e1606b8624a24f18148935383a23e27729c0c55123dd4dfe2a884e4a6fb15642a480eaa6771cb4384862d8cae18b232cc65926752136426859e91371c4c44d4e7b8aa639ea995c37526554dee148829b00694de620d8339066a1a529bbc3750e3e21aa9bac7e510314dce14d83a2a6e30404366831922194a9e38c92a68ac30dbc2b086e0a6df175c2e48a54a6134c240754e859d0a21ca92bc39124ae167a9b6c0cd10aa182a938c14724e14dae05c81fea6d30dd49b3c14707214d961439352a6c7073c0fc442f80b610ba87bc7290bc243da9b0cd6521d645229afc71d0e3e2d6a995c28726554d7640e8422a6b7042c0ff5359a3360e429abc37305a14d5600f802f02b93f862a38fe08ddb051c14386eca6a70dd4709535183f207ec9a7c05502b94d3606b8622903b1ddc40e534b826a06129a4c5750e110a860aa82a107454d1e30285c2a68b1c6c6155343868e1b4276bc1c91dad4d060a38394a67f223c434867ea66b1cb499a533d8936139299dc2b70d2d4ce624d905ea66f0dd41d7533589361a5a999c05305a14cc614f8670a65f0d1c9605325a64a29ba996c5d30bae292a995d20f071d4ca6237866aa64f1c7c3a847798ef21632992c5d5187d0c9638f83249aa7354c2c6532386ea1c641d65321973e174c5be531f8ba62f02944c09b0142033c06e9288a63300144695317a62e17242e98c26a62f30fc2e38c54a62b194c33553138592110a988c21b03f149f606780d904c249f26d1cda312854c360fc81fd020a0982985c34708454c261268442a60f1cbc15e864d0d254b3e9678750a50f4a1c39d524fa49e2292982c6af0d9d4c0634b869325f714cc25152f59f22101c96752ef850e4ba63898f42a4af1fdc4245091868e0a1c6604f43914a424444486ef25d11bae143925725ca1bac7a152ed8fca2222975c055020e02fa847d08f0e6d4b8e32982930cd94b763968708a5ab38941ca52c781fa4bda961d08521e139ee3af8e7aa5831dd439c52bf8d5a0cf437152bd850e4ae62038cc0a37f0cf48df4c518ad23142957c05f08ed4a9e1ba9326a4ef171427252738dea1bdc34852718baa1bb2934c2c90dc9216642c8886a4830a1c91ec6450e2a424291dc3750e461dba91ac36f0dc93d6e338866d08ea3d6a917cd6d072946c68d886e4a4531ca487b52238e5e41c290dc0e504b148260a389eca0b34164840519786ea465c39d51f186de03aa8efc6ad0db917361b685cca3a3155c31f51bf845a109a8d7c5570c7146b62ab86dca3130dbc8e8517b8aa61b728b5c5e721ed455638a8738a29f1ab4371514d850e45261ba838ea2671d5c36e513185064c72895c2c50dbd449e1168e4ca20f14bc07550fb8a424432862c363060d42a619e8306a0e30af434b506986c61b9282fc72d0d21417690d88a6a0b700144cf505986ea465a82bc7270d3538661f88e189ceb39d439d4ebf901e1c4c75f4d5581e63552827c0051351412e0028982a08f101c9255023839e3b3a806c03100420572805c02f210d3fe61ba83929fc315540754fdd8e161d643a54fd98aea00d27e1d1af0e753f063ae86389f4f0d8c1874f918e3e101c3a84f8f847a03aa7c5c13d039e07f213dc27b10e13e2620088a521c221c27bed0c921f622927bbc27f04e219b27b5cecd1ecf37d44504f638ba630f27aad0eb0ea13cc623791089e271abc8744f0b8226159277cc5510c713b3638d86af0e9d3b2e39386909d732da42038b589ceb4c3c4444e698aee1c22730c57702fa41a272fc14713d539668cd84269c9b1d7431f4e398dea1d2a71bc365061d38d6385875a9c5f03941304e1f9d9e09ec8c9489b91361cea70cc35f061d38562a885e70c7138268428dee9c0f1554238850a9bf711bc2704df5911622926f7c6af24d5376610b80ea9baf203483f4dd588021f4a6e8c0051299373e14c86709b8b0a643364dc188121f4a6dfc005120936ee04681cc9b6b0f742f74db3899a0b426d4c361061d369e204918f1b3b46943a84d998d5e4a5a41cc0fb1071363e38f91069aeb03c46ba43b383720eca6c4c71b1b9d35fe7268e389aef01a49394d738a6639d23e2c7170f891df629c877c84db01a413648ad915a36ca49ec24b1279124628f849086570cac934488d81fa22323cfc1990f3d160e11185829acf0cdc9204d65880e43c26b0c21d1cbd0f8e08883e29107019c44145f9844617e213bc32f04ed357602b82a29ab70b3c3704d57812a025c7674d518a6a0ccc0754ced8a62))))) (q (q (q (ReplayFast.packedGroup 6 0xddc3b74451818e0f5c1e188db02d225b2063c0c70b8a4b4c2f089c70e2e1cdc44390d928fa15a43e28df11d6200142f089c70b8a1cdc44388b300de018c1e981c9038609ac4aa8ee51cf24a9c07b803b02861144912547f807a20e2a3ec5e1018e163c2f840c3807a1d9406154718a2220e2063c5e1138e163c06392e180de3cba969d2d30bc2271c38b858f07920f4c4b6895506ea0ec43bd8893018e1cea969c06f00e217844e3858f11b617442f88ef2a44b489403f45e1a5c251c46c98605000a267c2f089ab02d24b4a2f0c5e1249151c6969947107aa2552a38c38b12aa062c011801902ba051c24950cd86f24332a31c75f06ce1b7aa1fc07300e201bc39794650e0a0ef2a0fc07300e21a52a0dc07300e21a543568172a8230634a085415817a142288cc761223124f63ac893c9e5303bc7944d5580d63552877c20321dd444604a91108f0703dc3c151178cf2445c03b5411840a50aa978c09525e1396672c90c8a813126c2f184e486cb0d941aa80eaa7ff013c04753fb8cd64b8c23553f38d5a1b3a9acc3f50e953e9e089918a9e2f3c5c39c4e61865a499271bd3592839194e0588e368543016402e81f680a31c3402883f7053a19b41e783d30e0a40b4150927d20b6194a028c05107f202f414c8fa680a301443ae855728ea1b9436e833d0d5a4704730904b209e1c4c7bbc401259d39860288557252a1d74372836f27f646c436e947528f24b8c23680351eee17cc9f986130a6639841ef4f778eba1b941b786dd0496393485a93ff09fe3dda9fdc75d0c72190412090b4a7e73c34a0480ea91a7026c050850880a3518ca3a94790bee0144011806d00de034406f815d04c2413c002932d11a54f7e04e80a10c05014602891c0a6b722b47085341a2da487c28140518c9e518c02892e328f251d423693df261b15ec934c1d71f790eee16183bc80a34d04336828325c651e4a3a946308da4f7c014870d287e506c27d84ef22da51dc0289317264a1c4c9f9817ba80e5042028d2e328f251d423693df0e1a014409a81330e120eec1ef4051a5c651d42fb846d28f24f7c27d817b22da13fc336802907be501c02890b103fa1d1c934405189f60a0c01485f702764c34069805128f94c3627d82830bee03ac1b786e50e8e51c4a0a417b805215dc9ad812902f64c34075874724694d6e8b6935b0b7d297ea148a5ea6b71cc41ef5341a5c651e4a3a946308da4f7c095813103a619b414180290bee50fca0d84ff09f613bc2c1916d28ee507c16f80eb0d4a0dbc35686e50e8e4d6c0ff822d26824fec60853df806a517404e809b019e03649ef505f859e10d2361c4a10d86417aa3ec435282b5054634547b8dfe1c0409d547988ea4cc2a31d2e30c9e19ac3368475283613fc27d84ef28ee416c050942d27fe03ac7c7836f28c551de1ad86c10dc151d6386947387e63d2aa38c4ff09f6517c0dd8434a8df1cbc15e9300a6b710d4047804d26b54fee20093faa8db0ad414053b58e264ed2345c68b0e1151ae1f9825103fd51a6302863ca8cf08a420c53f3a6424fcc98f9361239e18140b1941e8c2f17f43018617044603aaa32c72f0d2d4d0687a888914be2df43fb9340a8c7022408b531fa63e2f8a717c0d51c5d518610b9086a8bf07fc0fd812b22c5517602e815c870f0e1c843545b8aea1182a2cc09d210e037c01a53498e624d22a2bcbfd28ab171c603544187ee07fc0fd814f28813d562008f552325514e306944f03ce18f2a28c5c90ba62fc2a27c60d123d51363028752a8970b8c21154498bbe183431e54478d7a1a92a22c2e310e1510e35686050ea939a63968e68a883027401a543f8c9e4c7435e941b0d4a50d613b9434a87b1d1c0ff500ba0160b7aa16c0a1285950ee3a386dea87310041f350c7a80e431aa1bc5270c4550d634a93bf217d4f5e0eb93d6a18f15cc8634327864e0cb43525433864e0b7a9fdd05d27f550c610f8182a85f017c3354181843e04c40c048d3a852234aa16c455006950a6a148e8b1af2064c73b542b823605baa14d4291b2206647705429831a063c6d547f98ff20e3a9c2c0d327094ed638e93b4a5b74b6c92454279e92108479c54259f4a384480a8f2f10f63fb2a11c1d303f2086409d54218e3e3f92a0fc5c50b824c5aa0ec4010849506e32789730d5209c4a07541982423ada8e7d149239e3f92a0bc1d50bfd505687a8fb116f9504e39794070e11500e200940286530ca434945ab88a6502a139c5a30b5609caa08c7311cd13dde32786a91eee503e35486c105bd194e33687050ca2194c1d1940d829e00d2a05c381070600d2a03c385280d502630a8e4ca80f0e1c01a54058e9e1d5438d840118414f969f2930ca80710245dd540188021d4c8d283e8a79f075411e81f8a7934f3c9e453ff83a6053411e81f6a7fb10243a847d58c0a3d9a022c7d50c42186c1138044a7f749ac63853f9847a08aa9fbc0bd0a0d4fd62008d9d07d14fce60c85d317e94fc62008750a7df10041f2408184ca02029f6c1d50c054fae20083e5234a1d529f4c805114104b6096812f0e114e4e3899392a7cf035c07382609f1f091c7c753e5843a07e29f1c22303f54f868c9840104f54f7e13081f6a7bb193c6e253db9f6222929ecc4011bdd4f5e2bd85fea7ab18540bf85c2a7a710245ab4f679ece4bfa9e8c40721d1) (ReplayFast.packedGroup 6 0x545669a805f29ed544e25f8d34aa230c54157453d8a2214f2a87c51310715436271850109c9542e2648d34aa13191491d55078e1a1c2c5765505842250aaa81c7452a03090ca7fc6150c7953f62008808a9d31c6478b52d3a9e653a437a86f925a603aaa7dc7450dba46c4a7486f50df242d407585330b7153e602991f4a9ef1c348fa54f5810e11c427354f38dea1be410e82190b794a9630992a4a9e353a43a2863d0c82185484454ef944a0a1c53a54ed8bae29aaa75c14715414a4609e87490e1e242c9484a6d8bae29b224bc6f50df2125c2dc852709c953a637a86f900de01cc2df50318e8a40c2a73ce610db940c62ae920b20623ff2a72c5d714ad538e0a38a7aa9c329e40a38ba8a9bf1d142af82530c81537639783bca9b7195435250a987fe41fc21182d3215153662d490bea9af04b401a41618c0605842fe54d581f2470a0bdc17b0069398629a8e60a9a714d42968e02963f2c7c6f78b20a9a3019407c8313019947368e691c2909b1c744268752a99f10241bc83e4a99b195451054478caa511aa65c7cf29931e348ce54c7825604bc2ff54c58aae140aa61c6bd1c05530604f83331f4d52fe62f85cb14f111862788460a97b1cb432c9491006952ee2048bb6a97303bc03f54b78a4a12a2879d07f07fe43caa5ac80510960ebc37885a0a96718e4089863ca963114436947f18f861fc2a57d4af033e064c77f54af9b0a06546ee54ad824205baa55c3f303f549e693c82dea953107c8c34ec99d92166475d54a7a4f2434a8e6d1cd0695529626485f4a947113428b848ea9431c6438b8bbca93f0de41f3549d8446076aa4dc227030d389e04b80951c4d09b618d826ca86300cc018838924314546102915102d944e6029909b011e13643204fe587f23f724f9c7590c8104fe4f98aa9027e2a62098c1312861244e027815c9053061c0c280d3003a023a3b5c52b08b6480a007c829091e003c00a889c827f0de438f89151226526c1c89499027e1dac55b8817283a108c1178231031a3f9486d88030ef62034453899f07ca1d440e883130a4244e2a4dc76b0fe9526620f8f428ed710241ba871f210a20048c087510ea60ebc4cf8521041e05a40b288508853019c03483b084db09b4214456f8f4a1dac2b7942aa92f06aca4ac12903094b2e0a392caa927017c1515409811a5022a48c657093e1a5a93dd27b0ea5523e38387010b7928262eb8a08a77b4f0c9de48518c1607443da8850a91b1b3c42dc85b0cc1522e33584fb281d522615e872f28fb1954349537990d2228a7a1cab707b23d0c5708ab726f222243fb8ed305060a74a3e548385063b4a7a1cab715ce1c4ca418f42a90f13e42fe5483956e4de4444880d0fee0fc41af9487060e0b4ca4488712905522655b840907862aa2a43c283052a51f2a42c215081e443a7a1ca851e86520e1e78a98a9031ffc8c9547da3262a62a0dc68d09c54de61ec88a515cd4d9e2f48f9ca21f0404289910e86cf0fc41b3875f08854b6e02f942ca39f1c7c8e74767862a1d9a86dc71f21b643c2969ca890a4a16e2291c217013a044c2915287842e076a3b6c44900961db28eac06523a90cbe04f832f01d5493628b844d0919382e08e820303a109fe16f827f0d4507d60fa8e0b1105465e32786a4935726ac40c49c38e32270c8cb517581f201fa88bc3fd287d416e356941ea05343ac8644d339aca4b34a0e49c79126207ca0e49c385060b424dfc985080e259a4dec401113526de28f8265222d26ae406899f86ee0f9a4c3c5690b3925b633c817292ab21fc40183b0926f118c29c84de915f12cc82845e18912122c89b45c3901a0f92201c1cf231d031e039806f0bc2271c06389ab080626fc49b89c3130e25542e1873112da0dd435788a5000a3d9c444899f0c0a1fdc457936711b5261e4db83cf130d26de2f089c7126e270c20189bf0e2a1ce44439085078226cc4b645c38bc2271c49b89c3080626fc38a8739110e421406389ab00e601bc4db85c30c0a3b324dbc0c7136e26aa49bc93712da0f0449b896d137a25542e285e1138e100c4df8715018e26ac82d85e30e76236c4448147118926f606389ab0e624b6a4dbc573136d24de039806d000a267c49b8005133e17844e38403137e1c5406389ab00e201b42e285e311b634cc1688283137a261c1e78955028e0dd494349bd85060e9420189bf0bc2271c20f908107be26f44444d338b8a17844e3833d06da261c8408893103e4ea24dec85f053a27744de49378aa61392201c0c7135617844e3807300de146c699931b0c0a1714a0d40c7818e100ca3e895491671b44228d24d0e71100e20189bf08a225b406385e1138e1c5ca1f83c907fa236c1e185d1130e1cec1bb889321fe207c0c6842488a3100c4df80c700e601c41ba86950d5a11441d488b288a301c420189bf00e61a5435683a5018e163c2f089c701c6037c31190e90b261654814845126f122ce22889871f224fa48674403800a267c20189bd0d63193c99444038bc2271c38b92d312da52044aa87391126207c447877706ea031c459807100da45d4141828705a224dc228833d06c6261c21389c32582100c1d486d11b9a1ac444a5481818e51f6969896d02d20f4c46d52d38bc2271c1e488db210622243fb83c30782255406880df04c2031c03690c9254f063c0c68dac9be3)) (q (ReplayFast.packedGroup 6 0x4cb628982151065499e19c926683d710240f5532587e6110a11cc04f047148d619686d906e5448607f9120a43b1b2429786a8a3b713bc701518b822a462a041c08323b548668ba800705591a2e1d482ac8d0f1a1c34787088d0b1a14345518b865a462a901c0f7033e01f28f8c021011d448e2578fbe8f4f0ea431842af8caa1a7c349416f8b6217ca00ac68d0a66480a009c013002a05bc3d382ae8563448c15851b5a4324872869c227030542f600882aca16b03ec03f505f85c60d327c9c0971f25415e171886e8107000c00680829fd33dfc4cf4fd187f2434a7dad32d26493e861b195269b83455442c8dc09ebf500c2d780c91e8710042048bb48b5f1004a5d45a58b5e16943844f3d880210245824e6b88122eca6e0c6450d0136f60cb819d033e39aa504ca09169d36d62b98f5c9b4305fc39885bc93cb27940a38a7c9abb03e40cb91ec82e3064c0b84cbfa1821db2612c0fd01d9289e6a78d3b0cf2345a4c1c05502bd2266a9c830c8ddb34dc2c38cbe8c430164a7b45ef88aa11da2f2c7270b6b1af4a3e4583848618ea21bc2430c7909e64fb8147153907ae2008a26827f1c2c3ab874b0eae179486f85b50c4e0f7421b81eb027e426c02691410a12160c0fb8ad684e7195482b413f8eae179486f85b50c4e0f742f783d507b20f2c2e285270c0a260c09f833d022a0b241b1835b0b463b4c30c8899184a2c6c51e8b6f0dda304a09fc7570bca437c2da862707ba17bc1ea83d9079609e421b81eb0c0a1c2c36f82d10d5a09cc1418621039e35741fc8f43080204fa6aec3fb03ee14048e08d5c8c4318842008755113e20348c7899f16bd18865d98dc116dd168e31088bf01d509e63ab85e5225616d43ab90df0c4e1b0435e82790b4636d213cc70b04f20f2c15f44378c4e044c0e48437043a09820f5c3cb0b6a1d5c2f290df03860f6c1cf870b03d60174a2e9431025a193c23b43db821e4ffa0f5d1c10eae179486f81c307b60e7c0ad81eb07f216d431385ef0b46149c3858dbd003e007402d83891b421c226ded1c10eae179486f81c307b60e7c0ad81eb07f216d431385ef0b46149c385815d005e04b41518da18caa36847de86209b4318140728619057e0b4419e8899184a10546098b6f17662c6c233828708123ed2612d2d117a922665fa92d117810f6e1ed88988bcb16d42ab85e48fb30c9c36086de8bcb1ca437f85270bc916d64c187570dba1afc8d886e50b6a437c79e92650e521bfc4f985e5a17a188c1118fbc8b6b16d43ab86dd0d7a1ab42e285e523821f6490985eb110a30941e586050e9e227c6d08a4f149a28a42b486451b5b0de443f4c25a1a230926d0c6050ad24e5c0b490d1177d221638e93448fb316d461890d10bcb1d5c36e86bf23621b944c195470bca088c8f845e58eae1b74372954708c616d435e86ad0c0a179444292132a861f6452448999f9e0fcc0ad47d9867a17143858e990fb21d3c44f88a7107e207c6128bf30ad2109c9cb818d0b1922162da954118611f6638d8c328bcb179427a85eb2a7916d63ab86e5059e221444c87570dba1af42da87d91ebe12dc6ca48998eae1b9436e86bd0b6a417c6de95470d7e46c44c182270b5a46d4075488593061d5c36e86e50d7a16d43ec8dbd2a8e3d7c25b88851bd60dbc72348858eae1b7435e85b50fb23d7c25b86e5110a0ea41628dcc910b260c3ab86dd0d7e46c437286bd0b6a1f646de954724ca3d7c25b8dad040a03fc288836f058a42d46e682231b420c8404a8885090622627afc9830eae1b7435f91b10dca36f4aa392651c1a3e8407b9235216a391c113822320723cac7af81931fd20b247e8803d23d93fa637283a9058a3fa291ac757246946d69c295430c4536f63ab86dd0d7a16d43ec95451ae241442598e0c9ae312dc6b845b5a36e46d42da90de8fb3260c3ab86dd0d7e46c437295451c021f64aa38dbd23e1551e00d802d2a5211da6ded0612a8a380407d87570dca08041138229043a3c7c8158f9903260b146de55458eae0b3c37245e58bd6179430d55438eae1b944c1861106de42d2aa0c4f52a7b48046da521580ba48524c1c0050eae54f4a9f86e5067a1c2c74c898325a20f2c4b2553f8aae031aa9ec0c70aae031c9098757000a266438e86050e161b9436e863f1d321ab4116938f13054e9612593a4935b17244d6553ba102438483f4917a52a245aa9cc01b00560d8c151527d8e8e49f2a9bc2c3061154d61b186de8d57028404f86aaaa671c0438286909f933f243534e3786ee38da944d28908de234a43ec70110f954c63af8fceaa5f028404f86a8aa5b0f0c3cc552b8142026c2a88506a0d31d1c834549d806600c41c45309806215e455ec603293a17f255dcabd1bde2aea276c3f926110d96276860f0bf90d561aa836526fa13b42835529813e02843c8552787ea0a54183538f88024e3ca0e49ab93565072a92c7450bbe1902a8ecc9d2a3a350aa91ca3d0c1a28eaa90c52f0865538e385870f29c62eaaa8ac4b7097a5452838c6f70dea126c838551f8e8a1b92a8ad5151a75547625b8d3aaa371c3c4648147128d348e07d80f91a4547968f28692a2e71c648b99148aa331bbc1c7530986ca4c22a78c363248d456e6938d05195a456c68b52a5a9e253cc12792a4aa2f094431e514fa29e1d3a88fd11f0cc14a963a292a501d5) (q (ReplayFast.packedGroup 6 0x8d407e8e4f05ea39241f091a91ca536e6105818b1b7238cc11a80fd1c9e0bd417f8e4904ce38f26dcc13d02c60734105818b05fa0c1418182c71b723da473b8fb29b73099c1328fd49af3062c2c78d79217a1e9486087c11bba37cc0df8d6305fa0c146e982671b7137ce70d82fd060a3a741338e929bbb37746bc820b0242019c04a818b1be606fc7458e7781fa08d26f9cd6309fa0c142808e051b721db46f94ddd81e206fc70d83031d4103c66b183031bb9010693185df0316163c1709011040603c46ba87c1008200e43d290bd1af335e40d581bf1b2135e673b81b51af14046317858f0bbe062c80890bd1dc206d42cd8daaa023062c3d190110f1a0b3c1668f7b233a3da2aebc409154540463d290c10f821e1407890111b5557561f08e9caba71a34252855d0d915746256807ea4c7100c1fc83f524c62a5aae6d4b304b218f2931c40307f20fd44f8926324262b7aadfc22d28d1498e389873b11121fdc93190c8a9d70fe43a48747296618f410b825a9d7f53ac4fd4403a23a100a69ed18f16ad100e1fa83f915323afc39883f11a7a0fe43968ae7156e2b8c5548d9908062b94adf858721913afeae683f107f22adc1fc83f5153215cc75f85ff0c0a4bcc1bb89bd113e1fdc2c383909d7f073c75f86052b9a0fc41fc83f515322adc97991a52b613afe1fc8d3d15ce15cc1fc8de50b7a0fd41f885c5039e3afaae7c0bb00c13afe55b8ebf1531573669e83f915cd572e7eb886f1fed570e1ff949e9a7b1ca43a395c31a7a437aae4c401156d571e842926aab8b3a349538ee49a7b177495487290ae64f7c1fc87491eba3ef427a86050c3234f40ed8d930e1200743278ee92282434417e80b50d4e3d142b255b78ae656daae1c7470e853afe75f95b088071c7c204889b0e761814444891f101a100aadbd5b70bf9570630691aeab7f101c38f87470fea1fdc84288190ea2108cadec6ad067a1b7aaddc2c7077956e613294cb0d1556de2b9891f1bca16ea814d02925e556d61418dd4ab67135430f931aa50f513c30692870c7d56c6200899eaacf145441c40f1840603c2345c3210d1505c61028170a61313c498454d1812e534281ac21d2069545e10781d08ca70fcc32955038dee559a6c6c7612a2d157e2af8d8ca24714448914239838208e291ac1152469537e2ef9502a97300e4a5c54918bd2537aa29c72d29210cbe038832e9c2b1d6470a529389b64a4a713c0931c4d078610f81e0a80b4bfca0246178ae6185a022c53500894dc628a9370a2b303cc8ac53d58e8e514a52ec73127a9291e5238a5ca5431d5c8bd4e078ec24a82057c0af1c0d52b633d942a8beb42fc2fa850681e303c411a50bd841652b21edc1bf07b533863d287d1217a338291bc221246d559e37e87052acd46be3ae91aeab5f0cf429c86d2ab5b07b428355ab87fe4b32ad4c8050759569e2048f12a5771c9c98e82c325751f8627387e109c956960e78602a59b0de491f41898e3a10048d392cd0ea5060e0c183cd0311568e2a88502a6c704f49b155a18d5e20226e7c46f1b9d567e393864d263a0b0c98049c78e26271c39c559d8e4e437aacdc6af0e363a1277cc5e91df15666125863e909f16840d287b1109d565e4e390f4a3a31d748e8559588ee01642835593850e384a36dc6db0c01564630b84f701d6563e30c9416ab1b193c994805082c313d40b0857b02b2017402a9140a6f3191476693791b11562e35486a32b130ccc3644fcf8ec23f3a742ce850d9d5236357948c948f174c2eb85c9148d539ea7386e48fb7025c3ed558780ba11daac2c3c90782056a96ec64d25b9560e0888260876305a41d85581854a433aabfc37707250afe19a82be84db09a41364e099c122172abed0ed075955ee357924e88a31c5422886ceaaf32c241e58b3caa330a1c42f87f72a32198a736c6430dce39b43525577a97655d63818fbc9f633ec487a557386ba1d7c99254679d121aa28afc3390452457c19c9466aa6b064c0ca8d629b6f064c6db45ad8b5a526aa3ec7572a694eee1bb93ba80af193ca5d86712282015c17d947caae311bc33845ab80e616aaab7c1db03be088c2fe556d80ba403423b556b818a128aab4c01f005e056290dc0d524353d6e01780331eb611da7ecc05d1dd104be0978fd8aacf031425355658e1e502c384556388022ebaab0c6a909fe0c32aafc611282d55768478666a7f700cc16f833309014cc632e94baa52707041ed4f2390be1fdc949866288d74fec9718f2308d64cc2875d14921d63e427a2c6c11e89556e1fa940b074555661fc81f8aa031d1ca80555786c6478a9aed35d0da136361298d8caaab051c54f5263828e2a5a62ac5d718a9441e0508071066e441a296c0a10a5a498a62ac5cb18a9554e2a8850aa6df4dbc53755518446421aaa7c3f303fd5236322948c9f270c6c7c953598e1e4d62aa6c40921e1552ea6795498d5a0b4c8cb4c4b9fda0ea479749118e22312c488554781fa4432aa2c3af0b2643c2aa1d4cf231e3a4416b55418812357aa9cc40906f205a42e8928a9897312c2e4880d2a721bf4a67840905a643a435686a498971cb43118c4aaa731cbca9c553d829a45f2a9ccbd50c471cb437f8fbd1eba0754a698622a9ef0dd49658889210551ee0c3947aa97713d4354547d817e04248685397821202fa9a2c2992639) (ReplayFast.packedGroup 6 0x11ec9c08ef904a6090c302860f01d6100493d864305b252ea23dc56915423afc4fd85cb21921ff442190b30b1911261419192886f0b6c32e946c88330b6c140440389ea380a1d5c1cf13550cd635692fc865f55f4212431d87962a9a188c2d307d101f676790e10e6d005e00b840307f22b5a00bc0170b0e01f20cdc6390c821814182407d833601f41ff8379002e484c201858f07ea0c445cb83910fea1fdc84288012302206483f949f1aae1c7c71b93f11aca50848d38521063e0654a0c4311833601f43a380170b8a1c641ff94e90e7208b4443863d210a1814979419b80fa0fd40cd83f90806005c90983110c0a2d742c39029155d0c463a385c50c7a08b42c38e3716b90c161168d3285ff18546d042f9832a35a212dc7470dc908de212919f1149066e1e483f507f2100c00b807d079608dc75f871304b618142009103114e207ca0e819b13e1096e1fc83f51d7e1cc400b85c507e21d1c31e95cd02fe086c2e0948f215e0ef423c82a5057a371413c8dc1253d08de03e840107ea0fe41f88403002e0f2c0ad8731074a17143a382370c0a18f492494eb2b9a03640bf821b1b42523c73e8e71077a15dc2ba82c7058a0ad401a8d6f1d3e00dc6ae4237846e2e5c2eb89e6846f40a456f420d918a20620bcc3f90e92042c12d41098c7a06c410c95cc81e31b1c701407d87e2100c1fc8ab4808301cc272904a802f005c1e49262802f498c00b83f907e2484c3a385df0c8218e4302822d008234cc02089bd155d01065518d8f157d005e93183c908060fe4931804103ba005c2ef807d060638b417f8f410086062c1f882e1082a3d340788f39040e35d2078c01724c6177c20183f90082077403e82f51e8e3d3418e83031c4e38b408a818b0b1e0fc46b081bd036207149248f611d023b542e090af1cb6367ca828067046e03bc3d280f11eb101f693183c924c6177c20183f90082077400b8f490316163c1f884151e9a0c5c03e942704a635840de81b1038a49247b085c1215e396c7408ed51b3e08dca15806701f23d643d2809901e314648b4407d8b1e0b8418b818b00fa3ce40de81b1038a3a0476a8d9f08f64494a82407d840e01f2020c5df2a01005e93185df0e8e010431e81b10212005c93187470bbe010421b92492966073c0c5858f07f20fd42e090af1cb608dc07883530bbe170429292490316163c075801b0052057c8398ec71e5e41b428c94ac8213005c93187470bbe010421b92490c7a52cc0c5858f07e205e42e090af046e44d4078d013201e083477f4017a4c61d1c2ef8041086e492431e94b3039e0fc407881790b8242bc0848525046e481420c8335002d05e60bc8414821349240c5858f0b82149490282f9060a3cb4107851902122154a688310860b163c0c590bd0f461ed48e542f99ffe3bec106c20f065d03c693185df0e8e010431e818b0b1e0fe41f880f109fa0bf417c820d03620c141f08fff1df60cbe28c867b21790c460e28d90860b0f847fd42f9a07a40bc7fa820f0a32182c42988550f4a534485e8de9216e3c12078d2630e8e177c0208437249218f4a59818b0b1e03c481e820f03623c142e090af217a08dc3d5902f102a042628c860a81e3498c3a385df008210dc31e94b3021203c211dc28f052e00d211bc747060904260798317041a498c3a385df008210dc924863d2966062c2c781b1038a17048578525046e08ec08482f9060b455c22d8ef905b21a94363921e85f33c947028dfd1fc508ee7968e0f1d863faa11bc33d065e54da084c0950a324db497880651b2103c618b818b0b1e398c0de81b1038a386c7108d63217a03e486092f10f0a1464290920d1cba399c8838e4280fb03f41a587f104750106020862f0c26185404a92630bbe062c1fc83f501e2019403e81091c663a2c27e82fd060a0c0c4c185011f363dd47b48f7b02323e34133803d244e5352084d2630bbe1854309862f008203c403e818b0b1e080c07b82370212388485e87a90f4a430488d87c10f0a08ec17c8e4f05fe470c71e42f987e253542108e3d1ca60be416184151c923cfc72141098c5e498c07880750bbe010430a861300fa08dc0e680650316163c1fc83f507e20b8404d84fd05fa0c1418189830a020424011811901d60c442db83ab22ee019404a8f05205e3fd47dc901d217a1124133803d0fbd16de04a8ff11f66403c8038eff04ce32fc85e43ab81ee080c210823b239a1f0477587a5217908de1f881790356105470d8eab05fa575203ec07503160fe41f8813d023a00ec0e6806f02f216dc93f8415075603dc11b87c1230a01f43b68e53204e1404259901c8edb1004aeb43ab812a3e547c1820d1c66019427e82fd060a0c0c280810901d60c447cd8f751ed23dec7c684490a2e099c07c9136846f080c1d540f1808218bc93185df0316163c3b68237218242f4078476da4c6177c31780411af2047404a818b0b1e0fc43e087bd0f4a42f43b68179036a10546b18de905fa0f846e9476d9b22388427e83050a023c947758f110892011c3b282c71de508de93185df0c5e01046bc818b046e03c63b68203046a03f407881b51c420c0c77f476d9b5606d47704237823a01043178615012a498c2ef818b07e2019c1058db91bba13f418283030a020f2420a82371f363da43b68f8c846f08d411b80fd0802400a6eec3f11c66)))) (q (q (ReplayFast.packedGroup 6 0x174430ec5c90bae235a14ec29d1da51746039806d119617420cbc197000a01cc03688cb134909ce0cb8273032e009c00280c713a6413c98c89a50bae174603880730d2a1ab4002804127a243a488b896484e7001490b89a513a6031a0cbc0e101be09cc0cb875721be1cac20d8729004e0014020806f018e274c98c89651332165620381691e11065e13983cb0c3a174413980e10ce6038c364802701be0344039807100de35a44a48261242619940cb8ef50cf23cca0cbc0e101be106c03681970b2a26fc6f5466580e601bc0368e01032e3c7a2e8c27301c219cc07186c900de01b41e5861d0ba24b840cf8d948c3b038406f841b0ce6038c36480270082239c46486af080e41122e8c19503263722139c2730ba2009c00280e101a201bc03689a911d6275c332861d018e274c1b98da3295d19960368073000a26a4272853909c6118c32280710cca0b44141829527762572332c33d06c6278442d86d28c3b275c322806d00e600144d484e501c2034403886650c3a0b42332c9d7128601b4039800513521394271846300820a0c3328867103e3b8c2a989e0926301bc0368dbd1afa06446b5427380e601b449885d1004e001402080e101be413c98c83d5079637444b2841b080e09cc4d387572452450c4cc82831c0909ce33980e301c21b2c13986c92089174601380050e2a17446ff89370e72224c40f8e4f2632268476982c905324edc020806f00da0d1ca578ee29c9f01cc03688ca9bff009c6ff931913a6236a6ffc7150082175c39d80c70eba155c8d786410c0a08b472749d380e601b49d64937800a01cc03689a713a624c623784e28ba324dc49893a70ba237fa729c3ff289641fa6ffc3c1008245544439085000a37fc7c8896492634e9c0028dff134e374497789312a7e4be46df4dff80e601b427145d18c8a4554444885f1bfe221c842807300da4e9c1e084e3008200144b285d70ba205a44cc92490c0a35926ffc02700e601b498c8f2709c524de8aa888910be01c403689dd05064b2449b4dc980e201b46ff8dc88ba301cc038806f0ba23bca49bd155111e1ddc38a80270da224dc35693190bae2522013c3c9004d393e4438893210a207c213833d229d364e1fc8306804f00146c9802707ba26a2013cd931c9e364c002896506ea010438c807100da009c1688283229241643fa85c5210a20042038d652a8a18149248998920b1d748f140279b2600144b28041067a0b2401388192751009e6c9800512ca009c482866d0c860dd438c87f710fe16048734905800a26848b992ef0506241449883631c55009e0028d9312ca1c6407180d1004e00641e98dd106ea394c4d0847725de43f4498813d120a4be48be824b0ac9394e1e98d931ba200144b2948322e5393e1e98dd09c5b0cf471548cb91961392715c3f9017a0c3a713c1c322f924de039806d019224dca584d93818e17a4039806d26fd264e17b8372931f1d749ac498b8bce031a139c07300e21ab435782731349261632284830cc2273c6c4414b80e601c4393814a92c74d1c6c9494980e601c492c49018c8a4cfa465c551018d174633c8f1a8a374bf43818f5c8083031c2e8904b008226142ed851a808301042e8890113261c4c39d8887210a232c02085d11202264c389873b110e42144a4898b12c6416c3a8496387fa50fc204896292931b2c07180e100de19cc35786c912921664799494980e6419a465cecd11961d3a480c6cb2096038c070938b0bce262c36486af20e9232e356941f131501062e2904b00da1544020451ba09601cc03792492636181428d89930eb21d0a28dc51b1ed6262a2e8d04b131e24040638e2b13261c4c7168985129217142e88ffd0496232a4a4ce2d130a38ac4c9904b0aba1cec444883f1c4e412c2ae807300da17a446585691c8625240a38e4989c2118c2c64e438e1e38f61fb902c9c5b412c036855d0bb60102715d04b0aba01b42f380409c4f01b402048af8e2e1c644b3477d8efa383445790609ae31a8c354833324f11df63be8d711c01383e2a5855b0b4538160b491ce966b172459a45838bbe160a6f9c7450db9376604e8dd882771be437d813a9bbf1d1431c4ddda62e351a6e9c017061d371698e84769b83414c83184af20dd36e6a2894549b57024c04c8e2a82f74d240bd4c5598aa4dba6cfc4952a6536463848d798af615e401a4d758a2a47826b4cfa91f3219e47b941098eb215cc394860d021216f26b1c641043a18e26b0c64f1abb03c4ac54d5197f631247c48b8299c30ea48b2831719c21fba16bc26906360b5a65fcddf0d9a383256ac65d05b61a9236ac21107521b543454a35a15e4efa515c09f1aa126ae04a91fa9307034c0738564924f0ef41e290d290ab174c594481580da013ca6b47dfaaaa27e23e0c7c1146a172451547c18b96175c5e9407b807603dc0cc807a8f57025c18991688f5304542b247a58eba155c33dc6e50a0e041c2bb4593a0ba37ba2c8c5910b263c022dbc7010e0a1a4a2bbc50708f7097c281425387f2094c573855720d2094e1fc801715aa1c741fc8adf07f22bc41298acd002e2b542b483f515420ddc1f88abf08f62bb42338401223e190c27a94bb25fa0bf435685070a723a1223dc64f09ea432c336425387f22b9c56f874707e20fd41fc801715aa1c742a8856915420ddc4918927157e) (q (ReplayFast.packedGroup 6 0x3c04180d1031e00347b78e83231a51fc7b2400d80e218ac7f38e9703de003472240d180e201b46d2862b1b95020e07180030012124c2ed80410282052c2e28005042616644d887150e762224443883f1002020c0a3894f078243344b340838c16214c8b38fbf091a15ac2c6400f80e601c40368fdb1b863db40c78e9503de3904006c03910710026039807100da002400685110a26370c7ef81930c563db2006c07300e201b46e38fdb032614747b7862b1fcd002601380df00e601c48bf86270012064c7b6851d1ee10026039807100da372c28e8dc2800701c40378ef50282124c0a580e30b8a000c00480c70bb626c434c87170ad2221c86c87c50a3a167a004c0c700060024006814b0082050424980e30b8a00142ed89b10d321c5c44390d90f8a1d9c7e1400d80820504249814b01c617140028231045e031c04185db06420c544d887750d31002600181410926052c07185c500e601bc0368d8b001a031c2ed89b10d321c5c2b48893110e1ec486c81a30b3e04f428e8008801b0504249814b01c6171401380df01a201bc03681a51afa1ec413088930bb61a644d8400980de01b464380731b16000c1398005008203840688025045a08c4117800f1f260c8418a83231b06361c6c28d971fa2121c4c981fe800701bc0368d9501c601040a2822f04620504013807300de008c0cc8003001a00f40048e73231a3b9a004c5c50011003607181410b8a001403f87810f121f2441d800d0012009c039806f00460064739918d02ba3b9c1c5926e801b124c07180c70282171402087150e76223c3bb800500e601bc2a880091e3214549a18544801314744b6400381c605042e280410e2a1cec449881f0e6a009c002806f0006002400682ad1c46024c79491d50642108a156c06f1dd90036002800900fe1e043c68027008201bc011918d1c360b2404980a51cde0cfc8ea4009804e01bc011803d0072386c8c68e1c8007038c0a085c500821c5439d8893103e222441f837b001a000c01f844f01c617140028063001215a42c6400d81c60dec33c81410b8a0104002807f0efe44f424491d5001a4f44156448981c605042e280410e2a1cec449881f089f0c8418a842286f709cc013800501c20344039806f0046334c73992d9231a07a47738ed1007a02548ea831506360c8c77e8ef71e42121c4c941458282038c2e287150e7622443d78027000a037c068807300de06840d2803b028a3b744558260828b050407185c50e2a1cec44887af0342069401d8027000a037c037844f22fe51c47954141804e038c0a584930e6220f4475804101be03440368591028e05140a0895d078225ec2f0837b04c24a9c227437b8082038c249814b0e6220f401388eb0b2205140a0814712ba0f044bd85e10e4622dc00280df00e601c4037806d00c6176c4da856902d2213c7778ed91b0212248bf8ef101f64894325837b12a9213e071814b09261cc441e802711d616440a3895d078225ec2ed89b502d215a402081450282178439185c5000a037c039806f10b63b7442788aba2fe18ac78c950f1e39216e071814b09261cc441e802711d616440a3895d078225ec1548169008205140a085e1116e001406f806f00c612243b487811d6242d4772917f1e55178645b807300e201bc036806303320634118822f1b16360406382a90556176c2f089b4907b124c4c580e28e63262c4ed45918926038c4c585910926038c013806d0046006447580c70bb626d4398819302d225ec1e08e3a8e63124c06385510926038c0208591018e176c4da85690e4208b42e28731107a421486c859f0c0a39349ec89e08e63124c07185db136a15a42e2807300da39222c8c49301c6171401380df00e601b406385db0bce23ac4da85690b2245fc398897b02d206843d6883f1c911cc607180c70b2218ac01384930bb6179c4da88eb0b8a008c00c83c102ba257446287ad034201cc76445918926038c06385e70bb626d401388eb004600642c8897b07820574746459180de216a139c49301c609cc24980e30b22262c4914591804e22ec483814b123a037c068825900de420c4438731253216441e088fb10b705a47724731920e009c45d9083111220fc07187350be215a424985c500e601b4332c58d08c615442704591804e22ec020822f046215a439088ab00e601c4037806d00c605140a09299033206341e08d8b1b0223ec245848904d60aac89b44939b7e124c1ea870f01c60fdc2c88027205a17da2c8c0e3000a052c4d2849307aa26a42e28041078225948408887210a26cc4d34493829600140718493004e0f7c03785f70be61cc44ce860d251d124e6e8802726320014039806f0046006439f83cb12ca05740a3899d092605a44cc92130ae6258a0a5c07300e2052c34a86ad0b22413c1e583d51ba200144b28041004e4c642e8c3750e3e101c7c8889f11424e343fb880523320eba2c8c07100e6052c34a86ad01c6009c0208591131623ac4da865528ca25ec2038f9111422014966459181c609ce2ed80c6832f18140b9414b8082100403880730d2a1ab407185c521d1038e139819700e201cc34a8027000a010407180e101be0344037806d1d4e052c397872d083617444d488eb12f626d4272840702d23c146c38591033e3c1c81a8eda8ba3038403980710d2a038c753872d004e) (ReplayFast.packedGroup 6 0x222440683e505a64a5c3568c351b32536c619494f83c207e24a6c6ad1469045e61b8bbf186a045c5f949498d8a1b1c075445588ee11542834947880210245d6452b8d8a4ac42958e0286f70dec701494386a60d8407549378432061a498c0d701ce0962491c3f51e6d009601281fc923b237c3e94907ab5e4be247dd14921ce0a0c09e88ea91e70a1c9dd400f8e4a003a156c893103e22244068c3d17ea0ab45e048eba2fa46fc71548df91be2e120a0c3f9028109ce6228c4317ee2f0c1398b7e821b043404748e7a93a55aa471c2b70069237e1438b3091b7088498848d78a021902465cacd0b922b02464c557115f46bc45786408007000c51548c78006383a462c0031b2123060018d7882f7000c0bd423b800608ea45dc0032b2122de0019236915f000ca7348ab80064622448c00328cd216e001955a8a5b000c296485380063d6a097c003025d18b6001862c909f000c99d483f8006559241ec0032ae520e60018f44904f000c8ab481d800646d23e4c00325b51f16001918a8f6f000c933435580060d52276c00309d91ec600194128b47000c2d1479f80064a923bac00329791d9e00194c08e63000c81846eb80063e9a34dc0031cc111ae001846a8d33000c7c746178006185a332c0032859192e00190c68c3b000ca20460b8006502a2f0c00326f9164600194068a47000c7f0449380064dea246c00324c90cae001832a8913000c73f448780063c32228c0031511113e0018e46887b000c8fc4417800647aa1aec00306b903ae00180ea8827000c8444035800600d21d3d48110cd0dee85f869a86d31914390938286af000c05e917d25f2505429181fc8643108c169833d08e50be62bf8dac855b0ffc83f842305a60cf41a38473165109ce1ff871906ee43f444b92c129d204f40e78347045a5564595426187962c1a0f8c803247d076e1eb8fb4834b0fcc71a41458fd2218c83d866305a6190c3524141817a0c3208bc3ff0e321ce456188891126203440f907f08460b4c19e834708e62c9a070c327020e0dca06fd59521a101ce43a934280e3000c6bc9487006901be19e811680db000c74440639dc620749a1402789ea3d7430090950af6076a012d46103fd008e0f7815a8033000c0aa940c801b000c05e8e2b06ae0da48be81fd1bb2152c27793f6800b1d7420b4003800a0f6400140058006008c00c80e1000a0f3c0ae4005800a000c74c80de800b037c001843b01be000c21580df00060d7c002800d07e607fc27f870d0e1e118c070806d0786018c012806f004e23ac46088df0dd6231a037ccb119d20ea4a8d402580321c3c06f800306be009438682a3083e01c40368144800b0014001800d07e6037c070841f00e601c4036802300320f3c21d842b07860b240ae84e109c614e42e281ff028213f474c806300de0ea40a2cce7191a33cc01e8db680df000c06f843b085600640708023079e0574002806d00e6138400683f303fe13f474c8063083e33a465d8ddb1921018e039807100de01b40318cd5199632bc6698c87199e026428b80f7007606641039145064233320a0c0df00060db419e897b104e25da063c76121b9003600183cf001a038498c80df00060504063843d08764a02006c0df0006006401180e102ae0504037806d253206940a2843b0019069606385db1b7d050649180e10282000c1e188af034a232430e88c706ea4a6487f41a59246000c1e1814111f6241ca7b88f28297111c4db4145800601bc036843b2851037e06380050aa2037a070c3d70005037e0a08145000a000c06f83c3128e1c640a5888721b24b5c1eb88c7018e000c3b087190b8a176c4a7856902d223cc9c8859e81bf069400183c30006038406f80c711f61d84128841d26490696002814500e201b496b85c51385052e039806d24ee1cea0a2c14b13ae4b7c0a2414b800a01cc0368dfa828b00140a08003078625ec039807100da009432f8145283e1384168949312464fdc34f8472828b276c9a9895c82830f3c0014005a09e000c00283d707860f3c98c89651c962532071c147220103460b38215251501060c98d68804f064c0c68c84801f05a41ba9256801b36f417c893080134dd483d4003804e000c00688c70012235c2b4814101c617140a588e30e2a1cec44487f723260ddc141887f0c8a3b4c46f400d8006009c00488d70ad200340a080e30b8a01040a588e30e2a1cec449881f110e2004444880d000a038406f807300da0e2c1e088c9082643341ff8dad2b86109433b879f1bc5003600180270012235c0a080e30b8a052c47187150e76222441f8735092601cc03685690cca17c2004c0270006124c07185db11b5000e24980e3018e176c0a58145136200242e281410082003c44487f701a2000c0c681a50782259c15583a70752059438a8193045e08c4449881f101a009c00280e101be01cc0368023082641fc1f38d6f1bc6108c0e8918d0cf219dc3db87bb1b6221fc8b387f320be15ac0068450834b43244a74145800603440c680e30b8a052c0a08493018e176c0078889107e01cc03685690cc903460a080e30b8a565c0204083a27a1dfc8ba400f8e761a6438a89b0801b14442464009818e000c071802701be01cc038800922fe189c0f881931eda020c7b84009800600240c981f08013038c001800904e6009c00280710046))) (q (ReplayFast.packedGroup 6 0x363e25695149b1b155c28545838c2a160a6c5c0951b5515be38e9544824b04942b74d878e4a52d2428c20f10a135560218d54917715cc45d4853803e214a6c2c3152431360e10491208f3f176c3cf499d933a52fa6c0c11325a5215642a8b4e9afb02d46d44d799266142a6b5d02b1bd612cc80f4d69a09a401c3669054915f155c94a88ae99d311c466ac0b900c1334e3878fd926e63ba2667c46908e220fa665cfa5084240fa646c18f1e5d30ee17792ed0e6d30e62e2864118a930c61a391a697eb1b3481c44618cae1254234857908c12fce15b8db30cb109563b0825527012f2e2e485d714b52e1e2e48b86979328c42038a3e88cb0ebc105812108c92f0611091dc96fb105412e822a8eeb126c3ba4b298b922f2a0bac1751b752c9e2eb8a2e960f175c5204ac58bae29a2544c70707064ee248ec55d1239292e14c8e2a8b87170c44f41538ebe054a515c7f51002433a4f0c8c103b2180a4edc6ad1169275e8408893103e4f44290904727520824aa340d18e6a0342328c65113ad0e1e1c383bc93af11b433549d3825a05624e1c69903fd0ed61da82d0937f11bc9cd49bd8ec2424a4dbc4e10ed6140a14fd31d25c60a7c01a49b588022dba4d8c221248526a62ad854b01d5269e3ae9556934b43d4449881f111220342008fb1288a469a4d0c5c929c91a6e34d8638933b175c2e48a58932715ccac7427f84fe1a9a4bdc0d3269925b635e86dc923f1724614491d8eba4f3421248df8bae174c50b48cba27e109245ac75d2359186602f9332808b185430c804490df17242eb8a18909f0d8c905483d8fde0d323eec12b03bd184e3a3863e8abf4e142af45efa326466c8d345bb9f224afc9d445638aae38ac9fb92f900be17ba1b3c575109d0d76095815883b70a0c716411781a22b340688c3f02ca045c0688c4503b60f3c5c2825107e61d7c5e4840906ba2cc448e914d039e1fd4a2781f9100230bc2ab92cd0c82070c529435d84a20d9c23f86f92abe107419c946283b7034461b416581a230fc0688acd01a2059462281170aae2e143ae8bfd17920f7c1259599253a18140e1936122fa237a0b2c0d1159a1c3c71e811682a70db48f140d1822e054c06881650b8a2b142eb81db0f4105960b280d121ea2224406918f299e073c16995771585076e12a929c82cb0344552415381a2045c0a98ac5128e17145588237045a4a720a9c0d1154a251c0a98ab081a30d7406881db01a20d740b283d71b1e18142dd8563186116ee5259539184d158e48f85730b7637e21aec0d1022e1e640b283d704a21d7c3ee85c5148e363432086130c2a158c41e835d089e1b7a3eec25112d9059606883d70e2621bc1e78b5881a3232c4a3811701a230e45fa81530b8a3ed498b83d316fa1f7444f8fb702c91f763fb880d229a464ca678b2905060b4c1fc90c482cb0de438c88031112227c86683af22aa1d441528163129a30ea0a9c3792102363c9e895972516054c4448521041254e40b2880d10a250e2068c117128e232c38c875d01a21f745b480e3146e092c4b685c525351f763ae897b0316092c0a985c5116a18f20a9c3792102363c9e89597251622244498521101a207ca679439234e0c4c3ee40d18eba0de40a9897b146e175ca9c90811b1e43a494580d1111214840b2880d10a2527a0a9c3f702a525ee4bd85c50bae291cae08a4892f7363c4ae959692db225c6c741538496054c0fc81cf231e203c409888b114e43d488185c528d116ee2fb81810b8216ec24f916c92bb08b444b495587f23b7a071c5d701c5232e08b8713175a2f047218b5910de092c389886f0eba2efc46594491779232e2e489bd112f18148e8486f92aa038c51447dd81fa44421f2c1cf2ab10ab63b082512649045e08b8c491792102438f87dd186d09ce1698e6c822f045c5658117154a09cc437895c84e72b0c08bc11704e60ab41bc89930b921c4c2c390fd264244745bc42ad822e09cc1bc871307ca161c87e8b7a84e709cc08b8bc716b22efc15685871ef90ab65e082ad07fa251c3b08251264a4bbc1af8b06855b3c4c87486ad12d909ce08b8bc316fe10247be889704e604f40a381cf07e646845264117822e0ab46248bc90e3e10243eec7dd102625ea3eec8a70ea237bc3568403188d0ab608b82ad12ba17142e4899d10de3d8c3ee8c2c90df102438988cb1026229c3a88def0d5a21ba465d18f039e232ca278ac4933b171498f8bbd0fbb513c30687dd2b6e379422d85c092cf1954a5d495d954a2b2c20490e90d5a569c437c40315910f4620483790e264f4484090471112221c4498d8f04122034400881f0a42533c1d691a701fa3e4a156c11710de0ab44b383d11f690ab608b886f0b9225744d0918f039e267415688a4933b0fdc4ce8153049607e24d0cdf5101d267688e8a4692bb17141fb931f12aa25745de486f822e21bc87a8889101a0fdc387897b213e2f024ccc6ad080521be08b894710de2f1c4c9d0f51112262e406897ba31e533c4bbc1cf12c70b4cabb486fa1ea43a47898889110e224c356880d1002207c389896312da533c9d490cd068e21ba4b6c4031789259e2e28d8d07a21834523496589fa07fa4b1c40317f1257612581530c1a1f740ff84fd0c75045e5618c37022e0f942e283d11f6a3634302954112ab175c51443e5977e10241bc87190e6e) (q (ReplayFast.packedGroup 6 0x195443b81651e4224cc45684190032031422d86890d45106632a82b7083104d608383f707a60f541e7870f0aea242c2d9829105360b0c1cc8e671cba291c09a8ed48b670fdc1d1890b19aa39da2bac3cf07aa041c0b28f1b07a61c3c1cd85b30aea17cc3d088ad08ba116c795457587360e8432a83cf0e1e1cb43848575107e0adc7148018907f0b4491a93be8b670e6c1e783d502ca19541e9870f1e4116ae11586870b4b250c16843978caa09dc34286a4820f0f3c1ea81070caa16941cb850109f61aa416985ab052a0fd4187833d155e43cc55f45ab8caa3a5c778802a872f169432a83cf082a0f541e98107159a1db478d8d6b1db6128424f90c3159a16cc38785ab072e175445845ab9e3a3b6a2d2c655107e0f3c1ea83d3020e2b343b684151e3616943808381072e0e64491887719a637842d58e9e9bc3008402c9595061a0c3c16282ae99a735ac76d84c10b6616c474a8de292473a5c27a8ade8b67396c80f45a5907e248c38783d507a60f3c0838acd0caa3c8478d883f1dde39bc14d9595074613bc3a385b30be616946f045b3886a18e485f90c30b661c22458c933207d20fe38783cf07aa0f4c083839b082a1db476d872d0caa3c723d0c5f31c6222b2083c3d5079e045c1e984150eda1e8476c83cf07aa0f4c08b8f29082a1db43d081071e361c3c41f83970e9640fc4998635116216c474f483f8e5a19543878cd31dd20fd400f8e9709f640fc2d28e9e820f3ca41e783d5022e0f4c38784150eda3b6c793870707020e641e784150eda35ac24f872d0caa3cdc16293bf065a041c1b988772b9e216a083c0cf020e018441f4f379ad6127c396865505a2359c355883f00c21a9405d82769e4f10546b586550b4a3c9a796c2d1246a1a52795c6831c053ca61e7876d0e1e0f541e983cf022e19541cd8dfb073e3c6c79284151e4f174c81f4f2592663c86260877d0b4a17ca72ece5d0be5378620a81650eda1cb46f08ee9003a4a1c56f4f1d8e1215cc56f4e5b88ce29d26f1cde31cb635ea012c3f71cee01640124f1b87aa0f3c3b183d30e1e43e47da85f71e331054789c76d207d3c4693094b70db9370e41c8dc29e1b42fca624e85a2da3a14740c0331d013c1e7a184671e0316bca0181eb1e864b9c38985d9211d3aae7558de9208240dc01d95669dff4aac2834d639ac609643204ee78cba3b9a77ec32706e53bee3b684151ad5199633285069df310543b6901f20563a2c6b584b1252640fa749ce932b953bde55a953b154d3bce523903e9de31954078925d0d513bbe77484770dfa39ba776d14115ad3bae2fb8fb5207d3b9e0368275013e391224ed16d1d0a117c24e958a9dcb3cd446085fe9dc7494c2d2863a9dc3022c4a44edd88d213ccad14edb948e3b662f9903e916337ac7c28f0911623ab276ac41503d640fa768c02d1ccd3b262f6903e9d1740ac74590389d87196c737d3fb1cdd3ac606a80d70d9109d6036869d01b609d2740c65b1d013a9e19683729d431c7c3a895a91141370620495628977370425d9051096a412225dc4bb0962418274fcdeb207212dc8154e9d8ba6500a74cc2770d293a5e3548e470d453a5631a935896fb4f2420387c08a6f13bc29b461ba92a1f7430d8b7c9d273fdc80282e51ca93a3606a80be9d1712bc80f4e899bd640ac25c903e9cef182c9fd8e769d0b1294959916d01d209fa741d4470caa530c35e94349d03503c3514e7f81ca034c1b94e7d9ef23e1c3668f809cef1c14737860a9397252434a49ad935a272a739c65b1cdd0b7e16f8e48882703ac209849909c905eea97817a84eb196c72282750d9139be27986a89ae713746b98e1c958b2b148c894ec88831104a554505a2da14120c7c4c1031e11da646cec7191a38426f1d2c52b8922b6456935a9bc337846f184b3097a40926f0d01b1bc212dc80b4de79bce36523d0c5d50f41399e32a83669cbb1cb432a85a50d2d0d9e73483670069130672e84c1097e12ec70644c19bee13048284e63a78a17545084e338a0645b43be4e219c4254d47194e618166159272ed05320de12f47084e5ba54e3652625d03f1896509264cd05326b632647084de79e5612f478a4de39bc612bc6f34e4f84361072726c0d114a5392e33286a8826b04d47084e49a43a1a92723c33305bd391635286a7014201b2720c05d13a504d609a8ec688a7414c708935b097a52dc837418f88a610d209ac18f026938ee018802102b1326625e8e3120dd22b64568c989c470994a6595109c3b41d480a86cd20dd383e07491789bff119c2b4911e9bf70174ac3803102b1216642c87389bf3175c51e4df585060bba6f2ca8f25de29fa6edc28325d137662048dee9ba3027c04d830c9b971d8c7a7491f8bbe247a44cc09f013622641854233807208ca6e4c5d30b922de26e3c7190e7222243fb858721cd09b608e826c923f092c94e44058ba6247a0b5c40502d60eba6e1c8ab0dc536fe06780db06e536f63b584de9b63174c0684dab8e321ce4443880106f20ffc1d7819529d136a616994ce9b4b4be433293f6920f241c7154da388c604f47f94d97a33250826c8c2651fd912269048a928433486c24441359e5e061ca4b882904323b1c70881991f4904ce0c28187292e04cc09a94229aeb285451f92ef140100361fc800c90a704046ba41098bba0422015c02b10a5) (ReplayFast.packedGroup 6 0x19541e98e6f25fa380c35282d304ee0abc34a93bf0516497424980e503ba51ea145c07707a60f541e783a30e8e0d741cb828a86bb13442aa8efd05a10a2e14087cd099a142a140c2d11cfe0c9c85381870c82297a11cc70f092a1a0c09c849282ab05545334049a04237b4821903b0092543a0aace7d033232fa067cd6f1d523abc752803f2acd00a6014814f02aa0e7c1cd83a10caa01dc1e983d5079e1c3c3a588770ec6154476e8019056e0a0416e8419082a05641b980cf0eea525414584d9047235e431a8629139607a4115428b882a0b4c2a88877027a19541ae8463099a1a5c4e58711048218ec302828b082a40fca018dc10e7615a43bc435d882a0b4c2a884dd0a06554c86884790d3e07bc31d860506ba0a2e5be93bd0f824f2414593cb068e4b421aec4151c3a40fca018dc12756211a0acc0d30166435c28384f5201500a603b8029010e0f4c387865513a61bfc1ae8fbd02b2154456b41598e1e0f4c32a80770052021c4e986ff06ba3ef439682cf01160e7c1d083cf07aa056426c84592ac210543b682d3072e40fa22cc0bf082a1db481f93bd1afe0e5a0acc70f07a6195403b8029010e274c37f835d1f7a1cb416382cf01160f541e781592a4e0b4c1cb8f1904721a5422bc69f0a050e5e20a8b7d0f824f2456f828b979620245fa90f282b3056405f95530be231546b98c66819f195415b828105ba4d5a014c3d500520f3c1cf80770e1e0312014c3cf082a0e7c1d0865500ee0f541e9870f019e0174720815906ba1cb40148129051635f4ab082d305b21db41cb84cb0be23a549ac8629045603ac4a48536872f1cb420a84ad09ca1a2434782d1067a0e5c3e090f327910e5e6f490371f72410428a947e85170f4c0b0870f0caa390439686ff2ad20f541cf839b07420f3c74b839709de0b443a58e7f28663bf43b186250d4a1e2c35685c5026b1db48748ade819f0f4c71d83d5079e10541cd83a100ee13842738499093617c4a4a80cf1d2a21dc38790d126b21f7485886290b55033e1ea83d300ee138424d84e70be238ec1cf839b07421c3c8688d7921624bac34382d0818b154490840ad97964f2a052c1931e1101de78d807707ee0f5405683d3079e029402682cd018a07fc0fe83a30482093c918808f00a64502062c04d0e1e0e6c0aa814f03760f6c0b2808f08aa033c06b93b300da3c1c74584a51dc612a2052cf1b00ee0fdc1ea80ad079e0f4c0528117018a0a2c14a81348517045c1fb870f07461c1409a86570f4210541fb8e9f086a07ac74a8de3030207e209ac41508c63c0424e8e9f1d12140431981fe818b01dc1fb8f1b014a0f3c1ea811707a61c3c06287a1082a1df426083670be616c474a8456818b01dc1fb8f1b014a0f3c1ea80ad022e0f4c38785b30732031420a8f071ad6487c1b340c58cb63c8406288ad0be618cc4b2945a818b196c28240a580ee0f5405683cf074205540a78165014a561c015845909e61204354958b1d6241f429482d11b4a3a9a052c07707360fdc1ea80ad1e360f4c1e7870f082a3c1c6b58deb203e0d9c90f84bf08be3c9481f407787aa02b41e983cf071604d408b80c5009a0b3c16682c7082a041c052846300a61274780808f20563eec72a90051fae3ac413294cb00ee4112052c4150eda3eec7568e55200a3f5c80f804905d203cc132828b0f961e3c05240c5879e0f540568135022e3c6c38780c508c615d414a83f50746105438286571ebe3a7c4998e888caf45b475986a28aeb0f3c1ea80ad026a045c0628f1b07a6118c08b84151e0237ac756849d1d3e3a243198f85033227dc4fd80c913e9127624e93ae818b04d405683cf018a0a541fa83a3082a1c143b68d6b06ce14168b685252b15031606280ad1e360f3c71993970a9200842528efa818b0f5408b80ad1e360f3c387850507ea0312282c505082a15d43b68d6a8aeb487c22f8e6e8a0b14143be43679bd6407c25e9038826b0f5405683d3079e04d402683db022e37ec2828ef8826b0e7c1ea80ad1e360f4c1b382c520fa04d402a9527022e02fc9cb8eb11c6613fc353436787420f5405683d3079e0b441b392eb05ee0d4c72481650cb637ec9a08ef886cf0f54056839f1e360f4c09ac70f022e37ec062cd790a1245b445640ad9e360f4c05682cd058e03141fb804d026a07fc1d1890b0482093c4a485b6826b013402783db029e023c882802b1dfd031605682c7059a0b3c1e983d5079e0134062810787ea0c3a062c70f018a1c1c38085b70d8e49e40268673082a1db474940c5809a1c3c06280531ddd031606284151cba1db477940c5882a19cc396876d0a120abc74940ad826a0a5408383f7015a0e8c3808f1b121614ac715917d0482250a056c135052a0b840628f1b020e0fdc1e983d5079e1c3c1c5839b02aa053cac38033005a195c71580bd1b4a0d9c16290a31266291ca4a8ed51f46388402180ad0f1e1f2c6c8828a88af378c0f54135818a04d408383f70caa39bc012937308ed04d61e983d5020e1c3c0aa839b0742031401595871da217cc22b91f5079e0594240818f0d0a3cb2012c38307021c141fb890b1d2e13d401240c5820e3c6c1e983d5079e04d414a80c502ca0fdc38785750f43428c8be457587ee242c260877d0be63a5424f81ff016e216a062c135020e3c6c1cd829507ee0f4c1ea83cf0e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec8aa83af075a440c3a885c5182a058c1528605129903162008e6a80ef01dc00483d5079e0f4c942927d019e03147da8c550aa651dc0aa8c68818b0f3c1ea83d3019e002420a807728064a1493e80c518d2154ca3b84ad0d9613d40b09037205e143c2748821106e14fc07d81011bd20b3c80141618aa613d428385f1016622ea0aac4f5254622ea062c009079e10541ea80cf28060312067c3cf019e3d0c1e9807700120f540aa85af0192118c78381650aa643448f941558012511ca61827712220aba067c3d5079e105400483d3019e1c4c0aa94ed14122b145938df922aa2224449880d103e394a0aac009079e05840aa41dd839e55da0b0c5530e261cec449881f02c2108c19e86e10d5a43a20b0c89b21d21814356851b1811055600483cf082a031606280cf87a60f5435e86551d064ce462a85f1207d01de1ea8ae7079e01dc1e98009019e1db42a9871315ae13d445f816121a215dc238856106de39dc356825b07460a0c56290e8824f13ec8b840cf80ee03161e783d502ca10541e98f071dd501de00483d3079e511ca6186bd0caa21dc741917b04ee13bc27a93390aa615843a385b728ee4974075861b0745002614e800880534aa427a958a8013002403b83cf07aa00a414a80c5024e500c1fa93590ec6055463980cf15e1055638d8def113e228c453885f101a1ddc40f815521522fa49738463120e2aba0aac85f183a19140ee92e6826b1adc886412795de31e463880cf89ea15449fb40c580121c4c0148295079e031406786af101222cc716876c819f0f3c0048029052a0fd438980c5077e16bc39c8d5f1012222444986050d5a1acc35a880d103e033c11b842301fa082419e952705a642a483593ef12e2049c89d40cf8a363032062c3d3079e031406784010e722224449880d103e0fd414a82e107a6202435b86b92152469ca0e897512f228cc118822f2219033e5dc929708121ab46af86050a36303a062ca7717d6055460f402987aa002403b83cf07a600a40629403019e1c6c09a8a7b18fe2fbc639864506f231ec88e8c61247e15a491641358e3637bc357889f11461ddc42f86d1026a191497381dd068e0be458941dd85f22eea09acb5126863072067cc2119022fb45a9834721e64b4463c8c7105a618142a893d721a2146ca5d933108e209d2062c3d5001201dc1e783d300520fdc3878135019e3d0c2d780c908c60314868413580521c4c39c8889026a07742d780c90c8a15fc6d691fe83bb1c4c39c83f7082a1c3c6af88090c0a1ab40ee874b09021d8c714855118de48f4064828308c6554c2819105017213bc73b83a3029e00640f481ef1c8a18ec16e85db01d6525411541dd9126207c44390851bde30340ee8423068e2c3a0eed3a9068e28340aac5d707a104d639c8893103e221c4008889101a3d0c5eb8c0b1abe20241bc93ef293e08dc8d38521075e0c7c09080fd222205a4428402980522b7c57384f50aa215dc083c0d51d6209fa014c0290eda033e6af80619012012630286ad0a3500a6389876d15b22ad455389f10e722024a748dab112608c477b83d1103e48f435780ed0845009605e84692aa5002603b802900c20fdc4858009052a0e8c3838701052a19547158141017a333c16282af0a11002603083d507a61c3c0128291073200a41fb890b0536399c00485f10b8a0b2416682830caa01dc25683cf1cde3a5c2a8874b092613d431a862903fe07e484580a3016613fc0e781d30e12252438886a505a6012479e8c3b2805012620a80cf0092041c0aa8c72820f1cec444880d07d10026387802505220e64014806107ee242c14d8e6705860b241668283079e105432a8077095a0f541e98e970e9613bc3b1855109ce139427f81ff03fa08b4243818104720cec169800903d62df464640099d564ef49e480ad00121092012c07700c200a432a83f707460e0c1c08e6f1216009401a8087810e3352030c06100ee0a5401483f507461c0438388770caa0f541e9870f020e04d414085f112660774163868d199e1382140c10700c201dc1fa83cf07aa1c3c2ed9210820f018414a8077026a077416282c70d1a543408341dd80c20a5401483f507460e0c03b838110ee195443e8495006a021c1fa83a30e021c1c66795ce826b018414a802907ea0e8c1c183810e0221dc32a80770d26367c16280350176041a057c6550d4a09dc3494061850217140ee86c70d5a0f3c1ea865500c2497409a406180ee0a041ea83d3005201842f8828b10ee19542e281dd0d8a1b1c35683cf015e0b4413b8135a97604d2145c7cd09b2554a057c5511cfe3a9c85380e1015e141c73b84f50746189430940618caa1cb424d86590d2e3a5c16182c7051611c427084fd00c10a2e43b870f1cee399a140c1dd0d8e1ab41e7865500ee0f54145828124ba1db4a5d880915bd0a2e32a82b7058e1a3474b84e309f61392140c0770caa00a40ee86c7079e0a042a8835d1e5a1f3426b8eec85031954737887705160f3c20a83d507a653d430583a30e8e0a040458d6318aa3c4a140c2d1214e038461c850709ea0a02145c3d30e1e1cb424d8a891cd2196434b8493006a0b1c238950d00c107761ea865500ee0f4c99c81dd0be219541e786a504ee1a5426584d32aa60384168829b1d1a49720eec6551c061a940ee82770e020aba0eec6ab0052) (ReplayFast.packedGroup 6 0x110c98982cf07ae33c46828d2d193a081c01e91871b6e066466c8cc7030204a49a845fb818e095c1f98f4b0e6a39ec1eb83d106ab17dc6a340c784ae18d4063433184a202f4a55822311fe0d542fd8473055a0cc416f4635817a09442e6c3f307ae517c70c40c784ae197c2e685c5018e18a62a88db08b9b1734314873d1112546440687f704ae1d8486a863504ae1d841f9874b04a2446429c860b07fa1c4c156833d296234b42048b108c53095c3b090d50e261cdc44787770c5218d619c876107e61d2c12886352626341231ac76107e61d2c15682cf193a094467883d70c6a031c2d6841d9f3e336219cc229083a0cc419c86a48c6b1d841f9874b0c4e351a314c2570ec2425486a85cd04a20fcc88c8e071eba14e42a48b9529621b3c19e86ad055a1a9435188b709fa07ea2e6c25704a247442ab836d0b9a457c156460ba1924d8c4cf4397851e0e5a2ddc75f07e2182a2dbd0e90092226a12bc00904ad14de81586791fad139683f928d21990dae29185b6863701dc97e88130d5a14da12bc36b09ca0c6c31482570e321ce4449881f110e2004444880d22e60a0c6d7837505c21db431a80772152005c2dd46358e321ce444390850c6a2aea314c31b09ca0b841b59115114a224c40f880d0fee18a412b876d155a23e421284231abe2024438919301fa0d0c10486b3050a1f6a314c25715450c6e27282e104ae0dac38987391112221c449880d210a200440f86290cae41fcae183ff219a0de48778425084601a4134831b01fa1f6c54f86b31f21195e69e8b6d0aea073caba462984ae1c4c39c8887210a2d5c20092f310121814356851b16b9139612b836b0e261ce44438893210a200440f862925de3cf453f865711de2a2c4d984e48caf2c7c31ac6550ae918a61b582570e261ce4449881f111218a431a8b6d04ae1db454f932f14f918d64068077152118a65ab8b6518622bca2ddcacf20fe570c866816b05ae0474748436b86d62b5c1b587130e72221c84285ba8c3702ec23b45bb8b762aa4309cf91009235922ddc257156d0dae389875d04ae155c1b583630dc61ab42918739110e421455a8f91154d16ce449881f110e42145ae85bb16d9148e94a85570eba13d430590d10a0e016405a830305fa1b8cabb889103b220e21b5c36b0b662a1222ccb0b0b762c62078c6550b6a13d498480f11c0652ec16d803508b22524291898c8c1713d43a586f90dee17f430192fd04461b0441c89a913190dae1b585b789ea1e922dac0bb08e2450212bc257293116ce9778a988adf1d2c37c86f70b55095e12b88410dee1d841f8908d0b5615d4553425784ae3f3c2b786550aea37922d5d2fd1eba162635687d48aeb2294444880d252e533c35682d30d490dae1b58a968adf3f3c6f2865f0aea45cc97787731b3215ba2baca9d1b322a7a12bd29504ad15be54588f104af155c2e686ad04ae225c7b34257848a095a2b0c9dd2b8e217229fd085100215ba298c2d30a6114de4538f908a631ab4a6d45058caa1ec2139cf89080209ca274c2d327dd139e1698f8889cb45cc1ba93c728424ea42038d65219e1acc10992c729d11376579816915f10dae9778a8286b30dac1ac879901d5135e9e189a125de21ba249c3370925116600e845886af0fe41ab412580ce049224ec90b138512562ab88c6892714ccae9445981b22782038cf3500e110663858ddc880b12b46dc43f581d235821eacd6d25c90f4e33389dd1736229444485891e450f4639a932125de21521e0c40527824bbc6e443a383961df21cfc01b0d320a821c3c52f090d07860f0838684af095c41c439d89ea4bf4ac5853501ce1b6a1ccce9d128d0e5e16d956086f719541bd43839c22166c732438187022f4c3908bec87031c8c3928c5e86bb13d4865433ba45a56aa17cc47711a50b7e2f085068573450428385552b0d0ad642485a0853b14c43f0429b856a0ae416f429585a643ca148cdd71005018e1168062825f00d409781290b790a2e39782bd0b690a0641c86a482c30584a97427589ea2af211cc9490d4908be29a958a82cb118c29c90d082c31c0c9ef40cf9b7a140a03bd5c312ee41fa004c3c1053a0f3c067800900ee390c3b640cf80ee00244c780770012390c1ea8161155e05940678161001201dc1e7841507aa1c3c546902d073a0e7c1bc822f045a47443028d6521b6227c453818d101a207c7298e8e845f1c7c699938f0c0a1ab428d8ade82cb01dc004870f1c7a0f4c1ea89fb02c3002403b80cf046e08b444b8d5e819f01dc0048e43019e0f3c1ea8abe819f002403b83cf1c862a8c1e783d3001201dc1ea8e4313d6033ca4f81cf299e0b4cabb8ab4819f1c4c40788131116229c39d87510bb21ab4002816480ef0f3c062800900ee3e8416982e107aa0f3c36583d3019e2f8c4e28c1914de272438f907f06f243cc4078813101a20144538819219a0ebc8788f91084a0c8c0b385212a8d033e1e783d3001201dc7d082d3019e0b84365871302c208bc593907f06f2203c406880510320ebc118c195084908be2e28713145e41fc1bc880f1026222c40288a722aa43341d791031f2215bc53582a502c618143568a3514a9058644d90e921ea14844448893101a207c212842301fa0c641a687eb2a760fa44b589aa819f2ecc51e87132a720de4a678c01101e204c4458805114e)) (q (ReplayFast.packedGroup 6 0x3b8499e417582a2197c00a84d7223a1a543898739110e421432f84d70bae548c5328a2d1366298a093c151024e154412b824b002a17140ba87470c7a181434a87350732357a0bac0150cbe0544093855104ae092c00486950e6a0ae40ba82a304e2197420e86a482eb095c0a8824b05721a5471480150cbe049c2a880d10ab200242e2817521420f041d181ff029a06fc0d5806d0b823bf48fa82d10a1213cc471916c8747092c0ba90a11c5215442e2873509fa0e8c0da90af0d461076356839910110e8e28084fd223a092c15c85590a920e8c456806d1dfa562c35182d1093e124a0bac5871a0a33c466381bf0356107464e412784ae054400a85c51f3a181434a87350cbe049c0688e9d1abd049e12b8151002a171412586410e8e4a0c7ce82b902ea002432f808d074610cc093939909fe12ea219c0150b8a054434a8257049619043a382b91dba4a0c7ce8175011a0e8c01a806d273210cc25dd55103f510ce07084ff05a20adc11743a3829a253c0e6438385b6050200ac0090d2a1cd41ef8257002a0544125917d037e0e0a1cbc3f925f20e5c6d2439f890e250c16c8472802b1a5439a8009002a0f7a093c2a304e248aa037c5070d461aa40598002802b054412b865f002a01bc27a8e291d8602142a48559024e195470182dd0c222522093c1510cbe1a5412b80850a724474068873d111e20bc09384150d5640fa093c0850a9238a427a86271eba1a3c38180df9aba1782042c4f501bd01be042873d111e1ddc00484df00de14e436786ad024e1cb4057412780de002400a808509be1cf444787770a721b3c35684810caa38c42a3406f824e002432f801501a21a5412b8151010a137c38986550496190431d874705720e7c30a806f090211dc28580e108ce35a2037c8770d5a252445980b3011201ba1cfc25702a2092c09386410e8e0ae4042863b29a6005476184a30cbe034476184770975049e12b8151010a197c00a80d10012137c39e888f0eee195412581270a721b3c3568e030d4a13f4169873d1112217c4068257038607dc0e784670cc21bbc1f5412782a2177c32f801501a2095c042824b024e1d1c31f8ec329a61894072822307460e7c23b412782a2177c32f80d10746095c2b78150810b002404287130e6e22245ca95191689021632f801501a2054412b873d1112223c42f8777010a10cc29c86cf0d5a14ec23181268a77119c829443384963e940c586410c7641bc3a3853b0572063c16382cf036a06fc7f68e1d202a3cbc76385350866046c81f8ccb07524542042c6950cbe005406887130e7a223c417815104ae092c2ef80850a7252dc20a86ab1f0a40ac0e58deb037212cc7848f9f2ab91aae6e085af08ce41e2042c1510bbe197c00a80d10e7a222442f86950746118c97393af1d8610542d78477010a3a7a2b7c24b057215ba1d1c503217e0e8a2b7c65f0abf3b0c23b401582a2095c125855127024d9c3a38e29057200540bac4f50c1e184428380b301d63574381926900d900560a88257049615449b3808d0bd21a5476e800902ea1954a0494d321ca157c3128efd0452089c26f8e1d002a312a26fcb4525de2e520bac15104ae092c9c0873d1112217c3a3855126ce02342f48edd09be18540ba908703f6054412b855126ce092c9c08747057238a42f48edd011a1cf4444885f09be05d4036822f09fe3d4a0bac14d02e9137e8a984df08c61984321822f09de13fc9f18624845f08bc3514151801205421e9c4f30069054634a873507be1aac0a8825707f21a5439a83d30ec615ba1e9cbd51b8e2e3a0a8c6ab04ae22941e88889011a1a143fb84f50d66054432a849b0c46196474b415184ae1c4c34288a511121fdc35984f52402075c45f925507a20f4c014828302a201b2359cb871652453459a46ab8d2a095c39a87630d66425c3558d468d671a1434a80c50b6d05460a88ce8870702f4170818b07061aae0e48e268d2b00240634687a7ae01c2341c2c50d25195e07484ef04fe173627785290a05151e74c86a4847f04aca2e40c78cbe095c06385cd07e609249d1824d047e02f41af8e1908e60b6407584ef282a4fdc2a386eb09024aba2e6c257018e02f42e64233831606fc0e18fa5207e39947088207046517ee3af90d4857305449b540d389ea02cc15c954e818f031c2fd82572a5a034c11f82490cae1a1432a870309ea3d747de81e50302450428390ad2b6650da32bc257049a08fc06385fb0aea13d497e94bb1d2e25240018767003e562c30092ad1f5d034ea9680c70bf6034c70788790cae1c0c37b86fd0caa529c21986890d4d195e19c8e0f04ae15d416ec4f525fa1a3c4a4958a81a7095c32b82dd01a602cc1eb868285bb095c32b952d05ba0f5c06382570d0a1c0c27a8fbd27da075c34180b900d90b7616e8257018e0fcc1eb82570aea13d497e94bb1d2e000c017822326a10b761eb80c704ae1a1c16e868f0aeb15d45ea468f89ea075430046878e063d74342c685171d0b7612b86570d0654b406385fb07e60b7434781f926a200bca638e97018e1a1a347c68f0aea2c9a347c1cf0e7a2224406868f09de140c35486a308c60b4c4a48ecf01922e6a347c0eb1aba1a2627a8687971e13d4342d2ef167d0b7627e86a91d2e1a8c16e852912921b22341d43d295604aca2e9141210d195e1f9841f0e96) (q (ReplayFast.packedGroup 6 0x30ac44285850b8230b42d18b248b8310041bb86451bde227c42f887f0afe19822d1c9971336004c61588850b0a164461783cb28fa2ef435690eb1f220a0c44f88a7101a207c85483f91581164620089c71f124bbc4048d5f258203f4104831f0d5e43ea2c2c65f17e2153e1ec837b8786045a039d51900e5004e2d1801307b22fc2009c5a30a9e1614616859118520dec35686731336265c00985b380122de2009cf91114e207c4508805113e1fdc20390eb06ea439ca108423084a0a1414490cf23320814a08811b06861e8c00987688b47161461685a305c20dec356899b132e30bc389924f10123d9c39c8317042a223c3bb86cf0802443a2d1c59118520dec3568b2500122de414385a3177a43ac5f8869507b230ba2d1cb2500122de42c88c2925de0f2c617459188664d145928585185a164461783d917e22ef4326866d068e00245bc8283257116465de837b0d5a5284004931d16f20a0c8a487f5210a4ff22c2c6bd06f7157c617800916f20dec592858525de30a22c2d1970caa0deca1a897286f74d142af8c2f01a21cbc15e837a8abf19542adcecb217e380a2a7c3cb17790e162008b6887030c5472b41f1a59607c21b5c1ff03f604ac48941dd8a9e0e1206fcbdd00df2f8c27a806f17de530c5f6911d0eba148ca62836b17a60e049428b1308c62d9c2b4958d17d215dc3228df110b901be3658aaf17c613d44bf81dd177626f42af86f70c22183c06f806e8aab1bbc2748e6c83bb107ca01800916ce0774302855b17c507762aa800916ce0ddc9f5875505a6227c40681dd2b6115f6116941c8ab7156c2af8bba87eb1e441fa925c861b0a1c1864577850e40622bac7611e9d15be47384a28abf1d84013c68f004d156e2aa855b113e4fc488e93928ab70ddc40695b112ee4fba2aac6ad0d5e100c5f6430d80122d9a0cec2d9061906466468191033a36522a3c5c7140912a625484a701ae47c22a2c5290d9114ee1af8a4a89bf53bc50844d7805e007415144bb8fbe1abc13c449f849654f224ec567047a3142249c5292b1511d60ba92f888e31daca5b93af0a0511b62e1875088b34b8ca3c865100691156327948a886f1ab420e44338c9a1944a37441d8c9e4bf220ccc09068e2cfa1efd503275e19aa1d1c46d08ea164215cc3f9049602f42ab82b908aa36321c2c8390db905160a2934284e30e14138439f81ae13bc2a4857684470e8c1cf822287a311c405c914087833b0c1f984f5003e02e474b91410a0e1c0c2fd80ff215a3d721d1c029073f3ef40eb8ee6873338249734369850e0da21cbd1410cae398486842f99086163213fd0bf0bea1422138c28f086d088e7ae92fd29763ef44bd82230005091e3569404847f4bf47de8f5d0d7e1b040ea897b0b4508f67ae84f5045d08ce27a90d122823a5c00f939683e713d474b41458d5a05120f6cec30109065e16d8686831f155423b4161813e026c185400d850604f4006414f817611c4aa9402d829e369200dc01b005a0be20a8d3df06ca03aa044c28f0f921e5c11d401584ae022405e83f905c2005434a87350cbe00241b188991c5611cc14182d305b210540a885570aa6152c452888907be203434c849d03f604f40e7930f264241ac11941518112005412b836308e64fdc34f86e08113005404485530aae00241e88695002a02242a98e830cbe03442ab8735114a223c417855b0a72095c0a8816109ea063c3608617082a1aac764418f89ea058497e827f0d4e1c0c1ad907d0c06075c03680b90c3245020a8c009002a02242ab868481db090412780ec81131cd434a8089029b00241ef40898112005412b824b253a171434a80090eba1c4c39b8893103e221c8428889274a197c76180850b66546422c412780da4bf2044c6950e6a002404483de81ff11dcac3936a818b1fdc406860a81130224004801504ae2294a3b88890fee1acc342816102a9022612b8015011208f412380ed28ee06f448580c481db1d1c0f98507014213bc6e140c58d3213bc0934089832e062c00a82570d2a02242c780c5059e06d416681bf1ab60b1c12d8f2f1fa607e47f68bc104ca1b5481f4089802a05340cb818b0d96095c39a865f28ee10648378fa501fe054404482cf059a06fc6ad825b202a3f4c0fc890b0d7a20e40768733279e074c8008ec30afa49e20a8c151086a063c26080b90be9065e0e580c58d2a00540a6865f032e1d1c4b68e85082a03440628e9e832f095c32f82b90abe00248688684829b062c00a86cb095a02340a681519c2241bc07d91c50f1220ec2a2414d829a00547ab86bf0d5a096c00481b9032e026c0a888aa832f1a2428341518d2a095c20a81ed032e4fe20a6c0150bc651dc12b808d0012070c76b81ff029a195435e92fd0ae9053612b80b3121600544db84ff024e07543424127907209fa00ac257024e00540a8865f029a18a4714800925f24fdc277817504820e7a0bac0bd07f245f411f81fa829b05447148257024e0fe400a865f04960ae48be814d00da18a41cb4127824e002400a815104e2154400a8009024e05d4138d3c525de237a0bac25702a205d412782411c52049c00480150cbe135c138865512924ce2138c015045a1a5438987391126207c444885f04e216149734271960e16bc212417582a200542e2863b1c52049c004865f09ae18540ba86552672) (ReplayFast.packedGroup 6 0x2bf40e7949f101a2064211833d101e20141bb95810c3102e630980b716360fbc3008605060a180c2bd857901e2002457e837707fe04dc05c82a108ee088c1ee815c84470a8439381f703f2026c3a3803521be132c32c40b98c0615ec2bc860101e2002457e872704461fd4873813d03ee07e404d80b901661d1c281803521be42ac26786588447180430283ff2585065e0048afd050645243fa918100ed04de393870b25124c7422c864d22120a0c0eb857b27ae04b43fc8603045a4c0a05bc61307de0f2c078870b27ba22fc11187270caa14ac0cb94bb00120fe416c82db026e231414b80b6826f0e2409b92b7025a1a649f240b787f2007405b8389061e1c2424685f903f5065e1118655117e03c4147819706c20b72111c0f1044613dc0cb828f852e0a3c343419787f20c3c18380b7032d13de45f80f106c213dc38184f50a360b7429493f689ef17f4a0b84f71285088e07883f9017a13d48a093f7045e149c38182230b6a3c2c32d80fe8c272cfc60484010a96076c07843ef8e161d5c1f7874a8a9700245c743f78802076a1f7c3ef0d5a03c41fc83cb161a18a459f43ef81e20fe41fb8afd167e2c6c1f78b49226650ec19e83cb161a0ffc660842305062064338866d101a13ec38195a52b850fbe07883f907de0f2c58643ef81e20fe458d83ff0e3e0fbc967833d28750fbe20380f107f20fdc57e92a10cbe006c7ab943b0a960cf421185ef21e62064142831f0fee203445590c9231e080408e954281e303c43128ae104ae2b9c31d86ad0d0a2b941f7947d15090fbe0788ad71552526455b83ef0c251a1631d86ad15ae1abc2018ae28c7703c456b862915510fbe44f87f70c4a2b840788aa9229a0fba314c71f081218a2312c0f115521c7c56b84090c4a18a63a8898b113d189621b8ad687e30a0c0b2c347257103c63148a8501e205944ac8ae7114a1c4c44390850c4a18143a995c92a621d7c54c8f4f07e1189656b80f102ca25645738f5d0a361be43568f4b0c4918a656b80f102ca25645738917114a221c2dd90852b922adc030c06125e50fc69778ae082cb0f0c1e580f102ca372c5704165956e0f2c57380f100122a6497792e9150a0a0c0b2833d09ce0c1a0b2c3cb15ce2b940b28ae315ae266492740f181e20fbe0048a9881e303c457183ef150a005c568872106ee4f7457083cb15ce43f42c580c882cb2b5c38a94b102ca03221f7c38b07de107c17083fa87df0f0c55b40f181e22adc1f883ef0c522b841e38ae70c6b44c49ed4629950a4bbc1ec8ae68c4b572440440f195ae189454282bd2612005c397862901e2234c9ef91a309924942314c65528dd189620f82e100120fea1f7c3ef07e62a6230bcb3f18c630245c792bd17a9182e27791fd12e517d60c5859a87574cb48f34393a7ee10f42fe432180da08f20edc1db027a43243fa87f723022064190887083b702f41fc917d03fa08b41d5400f8c16003c6108393067a076c9f082d318f22bbc2398b53068e241464041db87260cf41c5800f184231e457781db16a64ec41a38c7d1902482c02841db83b60e4e0078c210802108c40c880d10e2267c0e782d32aee31c2140c401017a0a0440c87f7101a43247c5899e850350748d3822d067a3b7c71581cf2b69003e638860b15de0e2c00783f107862fb438f84090726204c140918f027a53840e791a08727229c3a880490ea50a061e18bed06f2003c3ff88130726185ca67400f95de182c63c876107e62d4c4ef838b0aea31f431287fb0fd2003ca3590d5014602cc66885f505a6236c14086a92a421a92312c57518fa0f0c8a68bec8c2f0b4c1f8828306be0c1a305c009175115d61f98574801f3f3c31a813d0c16003c1e180de8c173f3c5d483f30ec23d3c63e93b1027a55fc3fd8863188e119c333400f8ec23f3c5d482510aa24e04940911914f2317c4ce86050ad2003a2facba9055a0cf4128876107e607fc8be80a316a63d3c63e93b105e2246c3f345e3a53e005475f45c7a80600547a144a990ee25220c2c3a502d2062c25685c709524ebc25394b7006206146f345c783163c7c49b949710523e6475d81991c01170e90985e71c2a154414e44558e2a24048aa40c797de031c5f3424988aa2fec1e78b8315960fcc2e18c49114a222440687f70e26038c52882490c1610241e18bc688ab100422a841f0b86312440486ad232e00241698d5088ab170c6248acb0012115213dc27b2191170e61e8acb0eb2170c1e58bc70e3e0de42e3801307b22fec2f185f514a224f4302856924f630d418dc643063517d60b4923f21b62014302881b1195178e1e58bc707b22fec2e3801306f2170c2f58a51247e200c61a880d00ed171e38587590bba30d49ea874a8b870f2c2048bc68b83484c00945b38e3e0eb49f490f088ab310c5c192ef165e11542c2c28327b5115605e873502820b4c70c8d50802716cc2e08bf10b0a30a4009875f0b860db481986e525c61152009c5c117e22b040d28ac1185a30bc0098c2b0d5e20241fe88850b822fc4459833d055a309a2e1c58527ba30a22e0c013110a0ddc20085c11eaa1d44141889f114e203440f93ef234e2b04169833d05c6364c59245c18b0a30a42d1c6ad0c9e465c16993e1050619b22c2c0131856266c4cb88850b0a164461785c1185a1d5c2d182871eaa56f42f745a38026)))) (q (q (ReplayFast.packedGroup 6 0x7a41d3870d137a2a7a1d3cb95074e07a65ba81e9171a172420085b6874f2e8c1cbc3c3002907a65ce911d1729055e095945880ab015409581e902ad0e4e1c983cb14250e4e9098a190e4a241419e88b50d5a0b741b68a148713193433587bf25750e0e88e80268033505427983a107060062043c3f9017a021c0a043398e2a216433f42a380660084151432d81f246ec01e922086230cf435692ce814b37ac0528f8485bb101c96742d58be231546a342a1a29a1c7c1ba87f50ede200487592b9239e4d848678323068a084c2cb852126d90a3e06a832d23c908fe03284bf01ee442c0d442238b5217b20e0c551004d06a601f9202832f14d407540b98252013c0d480b8831f07049ff415d86ea28ac873415585d2166a078ca6d18f502e6004815c80ef019410485130f5646148e34061998e1d2a013c061016602e4631854b00c21c7c0138c0907fe01dc07882d3232e1ab487582e3259d03c60138c0929064f8205cc02700c20e9403b82e10cbe02e460483ff0e3e0de407894cf2b86025c16a90ef00122e3c30b914d050e1fe41a287f526c2473c87588010a42019c88895ab26d903c60308077101e0dc48a6854a81730184059c4f5081218a4356851b0d4e181416990f1234a533a030c061017201dc078806101662f841a382e117aa17bc143806d17bd02ce05980f180c2009c5d940b380c200245af8bd5117e03c403b930d08b22f7c00a828717c64f84169819680c301840aa88bf01e201dc1708ec309ea4c3411182bd0caa0a7ca5d8e97003e09f411f80b30a0e063c8a0423f88061b1432a872f09520b7411382290779088e0aa807705c2002403683cb01e24c340138763047a3b9c1e88223047d08f627a92fd047a08bcac586f90c0214a4ad6874a82ab319c0aa83cb18d10556013807705c210640048b8f249e4bbc35686af18c64c1c632406d80da3b4a030c155079601820cbd30d09ea52ec448870307a204fc7ae40618012065c030823e832f5634078406180ee009c0308c19032e2e7c14387d301a725dc9f0406180ee2294977888701a642142008060847f009c03b8c1318ee2e647be85871349088e03b8223001e049c5cf422380ee009c97789b5264216da0cbc027080230620aac3cb00ee03c46348009171e4bbcac68c62824f0a1c1d389dc81a7009c5b7407d8e46101c35792ce804f0f0c013406d89ea0fd2013c197117e009c078807705c23b0c986829f00d9009e0cb807705c203c445f80270ebe51d42fd90951d8613d406992fd27da20e2013c027078601b2013c02700fa065c21b929680fb01f41e180b980122d7a03ec3c3032e009c32784f50e2600a4a5d822f0c022ca416981cf00f901b6013869517be1e6405c80f1032e01dc170806c817318a40cb406d8d5a4c341118126804f009c1ec80b8804f065c013806d051e0f0c037406d81e21c341f9875a804f009c1ec8c76804f009c078819700ee0b8476180d3044603c40cb930d117e01b497e81552975088e1e883c082ab1ab4078819707e638d498684f500ee0b841bb809f04ee0ccc34e8e47117609f40aa93ed0d1e1bfc11489270c52037a0aac077050e12a4007849d0e362702069c24d01a5009e0cb80f10ebe42549ef85fb047e009c3ec8993092a05520cbc009171e01dc0cb83d918d2088c632931d25de318a111c009171e0f64634819700ee49047698c62832f065c1ec8c68832f0a0c00493db171d01de11182a101e201dc1f9819709ea4fdc45f85bb060a14a418886f90e8a1bdc7ae93ed1aba0ce4276431189ea4fdc1f988bf060a14a42dd80bd22824c343a583112976562c16d8623072620741e78388872716ec27a8d5d27ee02f47158653088210f416e43118e0a1bf432e869d103a0502182c0bd22824c3427a92fd15aa1a9c38187050dee1bf416c8fbd07262074187419780ee03c4150853b032e31a434a8c628543065c03b8b3f169e088c586869516920a3e20e86ad0c51088e1e18076832f0f6403b408783fa0b4c811407780ee021c0cb8077010e088c07880bd051e302415084f52282530c23180c918290a860788223181200245b792e9050638ac19e8c170ec6493c84b86ad0dee4bf2147c08701e20a061fc88a5138e10044448893045a203440f8edf0502108a111d3dd1826088c0048b9885030cf40e7831108e5088e1fb80f0832f306400480f107f20a045cf4137a1921fd48c0837707f2050471582d3067a0fac72c81cf045a3b7a05cc009173d02de1ff81da810f01dc58d800915fa021c5a680f1167e1004ac684f51692530c5a5871b0c8a02dc35692fd0a361a9c381860505a63ef40e79400816f1c6c1bb926b113e1fdc43f85812191021e59f800915fa10040438b4b09ea380c3568809169d027638e87131679021e59f840127b2227c40695b112ee21c203bc3ef0c2602dc58d808716960f2c5868b4d00ee204c45393d8810f0f2c05b8613161a021c27a80b8810f184c05b8b1b161a03c40048afd07fe065c0e7949f101e0dc4873813d026e088c043809c844702dc1f780f1072e184a04ec09d01e2184c0eb862d016e2c6c58683ff039e527c40988a70e4e118401a82b70d261ab47c84137816e2c6c0788613161a0ffc00481cf293e203440c8423067a075c04e81970e4e1c2ca1881371b8a2fcc01a4137816e2c6c58683ff0012) (ReplayFast.packedGroup 6 0x1f8c8c0906a89fb185c0a384fc8c2f024c04b88cd1186355c40887e919a23c0c470843911d1151e1ec89250a8e009c42086f913720cc47ae4547928a009c04980970aea276400483c312be4cac4be44fd9efe355a261c00912bd03766618cb90d9a332204fc09f0142036c06e8fc889570c445c243d381420f4a237c5db004d065e10e8196886b24dca4d863c87ab0f548a643f19ada4b9a183c9e9028e2a3a05fc0bf002e0c1a1f2c435275e130218dc00917150c0e004862285430dd48e990e6842f085c0f2893083e7482c2ae938b0bce0b3c14e8fc082f305e41ec83cb082907ae30b8dee82f307cc1ec92130e161d641e5874b02f207ac6f5859b1caa0bf418184ab1fee401485c8fba82f31d6438583d907961d2c090804d059a0b3c41482c704fe07ac7dd902b200a39547848fd71aaa080410281791f0907ce1508865106207cc23c81210cbe484c2a384670986281c29c81ec854304841ec83cb140227fc23386610636281a0f9c1f3242628120f9c121026a283c2338a0706ee1c744c28dff141a190c393865903e504d64d39213140a1c7448288b5067a1ab41ec83cb14020b744ff412187ca092409084f705ad04860908a37026a0e5c529413582420f6451b4121801204841f88a5307ca092446a88d1019e04d450185e5149e1914150863a826b048417080cf07ca092446a88d106ee10042f7919327c237543fc87f505a60c4c10180fd210a511c527813524d504861f88a53083e0f941248009019e0a1c1428a0328fa0f2c0f586ad14520ddc38f938f02424b3c07e87ed27d50fc61f283f108de2294449881f138e469c6128f8887e3002497480ce87cb11bc1f88a5309fa0b5c4528893103e222440692ef140639347be813d07ca0f0c51b43e5a83a56c411683e513d913f638683f114a6009c52489ed223a4f744de8a471406269451b43f187b228dc32d84070012033c46a88d107e20b5c84884fd149e26cc32288a126ee15fc2db44fd8ce628dc00480cf0cb6101c1f882d72122280c32e871f06ea0e9420a84fd21d604849f590570b6513f6393852b0caa0cf438586ad0d9a380c7658693207215bc16184fd1ba51976203871f00fa0b742118a4f0d5a206432a86a5101a36a21f8d3dd14060fc4769465b946e196c50183470012033c5018a370bde0a1c188465b8cb60fe44f6465b9fba009a329c6430cd918ee1e58a288c6b1024993462da89a18f2314d22f0aed179635e85e484331c6499b4217842e08622e1d38b0b85189607a923888673cc421941a9897e06a2311c1e91755186636291da82b315640ac45639152392a229c4ad08a5153e9ee856289d312b4731416b8e4a05aa273d41d21da56aa205c4010aa90c461d5831105ad020e01e808307010f1e5fe834716610c461e58027078e0f0c31a84f7114a22244478887101a1ddc8428d570492139c40494fd25fe102c4c08bf92af60c4498244e784921ab4357919709ce2fe21e3c4f7159a09241bb870d27ba2cc461b89bd17fa0d1c8d388190c9e52ec40684e887570b5c1d584f704910eae16b86cb27ba01b45df43118202144c1d542d78c32153c5fb840105ae311438993db1f124b0414182d3067a0b8c5638d9316550b5e2a78bf708020b5c1e58bc30e3e009c3ab89590aae3d5c18886e485af0b5c5fb8623178618941e38c448c4b1c4c3118bc305ae2fdc1e78b7f01c60f14526462385ae2fdc1d280d107b2311216bc2490802188c3128c4510121abc16b8c408c4b0f2c311c027022e2f0c563837908020924311872718824f6403e889f114e0d1c00487f7103e2cac47d8b7e8c47484c00987591786437c00485eb16fe07c4526461980122dfa16bc4010796311440486ad291104867c8889f101a570c107907f1142201420390cd075e0b5c0908e908c2f1914357889f1142228c42f88610eee4b9c6c484af0d9d184e39186af0bf517963ab912b0bc90e26393852b071117ee20393948bf341ecaa493428be3073c7f445bb920e368c47545b7a5ce217c43a885d210a1abc6f7948d1d9a26cca4286d08b6b1004611454b993a149e69d84b31a69132e508814716051256422858c8433079410c430d861a2c4a237c009019d11868b980ce8727484c01340cf8726288c0678a2508c2287c358849513cd033e1c98a230a4e286401380cf142e11bc50f8467130a288439387590996437a237c46f004d08f611e839c88df3f74769835d1435033e9c585511c2a179c51086050a96287cab8846f059a033a2a5c39314463b3444f885f26f24b9c23c939e8a771d640134527804e447450d43938a4e009c23083931449149e50f84f78872009a265c461144a1d6438585dd13ce286450d909713fa1184512871d0996069450a44cb88024e5435686af299a4bf224ec22d13e5118600a8a1b0786118450a449591be1cf44478777092a1ab420e8a1a892b4f744fe9343142a15d450e447780122e12239d42f0cd910e63ae85570dca0d8c239870d08721d742ab874b001203b41fd44738c9e4ca4386875d0e964744482800906c60db409f958d07f5118620094fd0092357a220c401164510f638692dc835b06b490a430d861a2fa221bc8ab120910662ab802687ff1d7401343f580122d921f7d0770e9a14da1f5c04d06d50f06390848b130d07a60f48b94874f1c3442041e9804e)) (q (ReplayFast.packedGroup 6 0xb5c203871b1f224b3c2b0889f05c62034a6743c78e3613dc12486af0bf613dc12483c70ef6229c6ec43c7812e0e1406483c502420f1c23bc39300250f1e1ba83a5128e48fa1e2c3dd012d0e1604b800907b22da21bdc3470bdd0ae61e5809681a30a1c70240738d5e01ca064c3d9012f025c1bd80d10786025c06488a51126207c1248009078a0ae45b4838526160a0457b42b9812e0dec16b92ef078a0f1c58a82b91f1214c4a7e43c785ae4ba414188a5111220343fb809521910f1604b837b01920344004824905ae2a4c55883391f1253f42988ac883db01349ff81fe81930dec16b8097002a0dec04b81ed0192009c54085231585032604b837b0192009a15cc00905ae025c4978af7165a2c543898590819307b416b80c90242092c4528887210a247c8e882b90026181438b875308020f1458a41ed914a222400482d705c2009ca8c8b7b0aae07b21bdc37b074a197c18884f704920dec00483c707862da21e3c097114a221c84294fd27b21ab49838b80875726cc2db437b812e197c1d587190e72221c8428889101a197c1d58117aa9618d204bc477159a0e2c04b811717fa092420081db16620f1c8d385ef102e0a0c14384ab210a0b5c6ec86a4822f2b34013857506f5025e61b8477004e1c0459884f705ae0a1c08b8acd0e0a025c5fe470584a24a748e8860d078a17ca380c523187d1bae07982e906951b965418a9725de2b62370d52b00351a9698e800e874f4f9c8a3431b874e315c9ee831a874f1a9400788a511121fdc0048b8b06360e9c1b18ad3089238aa1d3cc5d15a600245c583a7180a1a9400792e905062294449881f111e1ddc44487f710be16ec18d46a58636314c7f28ad28b6f3e446b28521080e0dd440f87ff0ef6108c2129149219e03f410486a486370c6c62b85b700122e2c59c83cb179e0e9c60286e1229916de18d8c571672003c00492ef17150c6e59c831b0b6e29641d38c0500122e2c1e58bcf26d21b863fa87f7210a206433f45b796720f7418dc00f0b6e0c6a1d3c3d9001e0e9c1cb8c56874f003c0048b8b0b6e2ce41d38c528cff26bc6b284071f5a3e44290842301fa082418c86bc8b6f4f6c14195710026174c569870d004e26f44d28c04884f040428985b687031c6c357864510c621a44ee83810cfd0ce63578645074a229419c8f6b2af648f4404888f070221a43bb87d11b124c1428881010d090bc67299148854f0af41e4813129b908fe213842305e2081c1534049809208fa2c8c0490b211b6e02489d68d8f012489746c58092360a360c04926591afe02491bc8d7b01249b6412580920492359c049226d1aae02491d48187012406146a780924dc2352c04925ed1a760248eb68d3301243b8468980921d92342c0491aed19b602487928cbb01243b4465b80921e72066c049019918ee02487948c2f0124419460b809245a22dbc0490f35130e024889c85670124159448980924432145c049112903262db800905160f0c45288890fee03241438489098601244978b2d162a1c4c2c844898316122486440c9851600245c08557019242cc5bd45cd8e26038a2dbc65f00124f6c2ab8b7b0a4613d474080848b4f536c007455b8c4e009a2a7c2871c4a45222a3cb95168a4bbc6354087810e202c47544fd845a14e44f944df8a0213ec305958a89870d8c2a7442f8b4e4d2a172c2e505ce0ba468d42e599ea0b9467b43f38e8a1d2422191aa87674d440ad43658372133c2d8836500620ecc38585f2874346341d0842e86cb133c2d892fa866306e40c042ed8de221320accdcd1c0219e470b4109a43e043c8f840998e3e369a049c9fb012629141f9809911da009c3b08a67212a435427a8f5d06ca557ca5d8d5d0662056407540d3809216da04cc0270126054c52240938126299a04ac13d010d024e00480cf0126025453d84f709be025e0698dd4812b284400480cf068e17bc1418ed309bd024e2008009019e076c4fd404980922224084409189de17343514049901a02640848091111220340498095012e00243af82ed21261be437b85ab00910bb626188f4812f2224004880d1aae254a04ac0490e6a355c181409381220bb444480490d2a2034049896f012a025c75e409381260e9c01340939112203404980091aae24a2049c4fd0012024a27ec889098720346ab43bf937a009a049c0490d2a22243f28093012e255c6fa864f0d964c744a980270ec208f2176c3c301230424444880d012104264528048812300241df40498092042447e83cb01210426024800911ea151c481810911de024c04b82ed0986483c8a444c3868e248414384f712310bb6024810911de002447a80910126025c17687e706e24da41ee88bc82130424024890e877f355c4a541098092151c48184c3004e025404b906b1026229c9ec83bf0caa0244024854702124e2c484871d27ea1ab42ad44c38092248402485231229094e4d3802681232494024c0910fc646042a38049132a026604a809720d502460248091128a009c2a389950126025c78189e30872276466884c2812301241298547132a024404c80931372100405e84f5060a39444d88d8a8093009c7f2854700121d6402484fd129624a431d861712b518ee04888c889fb0f7427e40498bd6177404a809709fa252c4a889530e3a500402493f48c2f025404980971e06) (q (ReplayFast.packedGroup 6 0xde009804509421c3424685a90982561c0e6401b803605fc07380d9074a011437b86f50df61d1438586f9057a41c41e494dd059e0cac114822128a64efc2de85f70c7e48d44aa82712b0a04ec01a80370176036c66c8cf101ee064c8f68ce281b7320c6448c8703ea321200dc0450dee1bd400d80db018703a4147401b808a1bdc37a87490e1e006c08882bd079209649d180eb0157128434b401b808a0af4838801b004e1d1432080ab0c7d006e386801b0dee1bd444040ab808a0af437b86f50b521a5a024c74529e653fa022c04500921c343a487450e161c3c215843b1a5a33c41af83c303c60b1416783d7061a345c64e80930752066466c8061025206041d94045804e163c3a4874503c60b1468b8265008a062c1e485df29be351c91985871a5a018436a81ab19b101161678c9d05920b14024804504161bdc38586f90126053405585db1a8e125c17f819f0b4a33c419390a681571c2c0a682cf058a078c02480450dee1be405580e714ba45b4ac540ab8e16024c64e801300f205341d2803d1a2e1bd437d87490e8a46a469683bd0c6205f43e7878d015601842c381991a8e33c42d8917f2a3902ae387934f014e32b2024c04500921bdc3a280ab047a31ba055c0450092229444787770dee0c9c72480c301c232b41628d17067a1b4436980f503c6010c05592b4818701243868c750416012438686f7064e2ba438687130e1e2e843cf80130ba6351c2ef80e314e1012607786f7008a0c9c724820b021a1a7c6a782c51a2e0c8c33c8d3b22da116c0618115104e542c267909d1b0208046a38c9d19e21adc02440c39a8612b434f8d4f06461c3438a8739110e07c410f81e30cea1c3438786af174648ec167856b0ada327407d80c2843f1abc5f341f19a8612b41d281e3059e395c64e913d007a1dfc85a410d808a1bdc193858f0dea1be4117958b1a7e1a8c28685450a6611f469d810d0b7103be37b8045064e163c37a86f901de353c2a286c922ba14cc297850d08fa34ec2dc8d3f021b1134275810c81c30bdc070410d9a76350c9269123095a547469a8053036e0432077c045222a1bdc35686a3064e39240f882f705e632b40778d0483e3217c37b86ad0d46038465689dd01df010c16782c5193a345c07786791a7645b4256916100fd038637b839701c10116167804503c70b246824045858a078c1b6836f06b61bec3a487450e1e1be48d583a51a2e32740f88d470b0e01840ad93a3043e53ec6f980451b41087e6a386d91b02353c678832301ee067c7e641f186da078c162870b2356345c0348c9d074a163c0f886d91a9e0c8c72b87d70fa220ac10f85f70c4e18cc6a58cf10a42082407b860a843f12b426784911a7507c66f9846f03c1078e0f186d903e1082e37b952e83e322d401341e386de078a0f0c1e10025078e6f986f72a5e20e42c1802683c3547464e8d431d6612f469a41218e9237446df408186c6027c1e481f101020b1437d86f7064e1bd43a4870f077a04a49a88361043e0782040c09f074a1bdc19386f50df607bc24381e30a1a0484724925f058a0ef405c8d2d193a341468b8cad19c603bc04041f187920d8c04f86f7064e1d248be8241049e121c0908e4905ee07f416281e18dea1bec1de81e1117604c2090c6f50a55032616c83270615031605e84f108d21422009c0090192004a04bc71d0812438a009c0c5012e1c9c013875903e2100490990df002617ac090871d04160ddc0a385692596432413d889f04cf1fd41698e6d0edd09860a3824883e3025c1ee8097079604841058377128e2eb40138097242607c400940c5818a2fe420080c50416025c1308bc5079a04840a38fe904f6073c16980c52aee30ca130c0c517f2082c38f80c51346025c0138759078a04840a39369049238dc3fa8013045a42142ee862c8493101c1ba83910fee049e40c81270849082e01380970b82082c2b482b916b21c7c75c8b69078a0484ad588030ef620346d688a70aa9082e04b80270eb21c2c8498a92810f04f404341a5827a0d5a093c4071006206444f90cf247e05ac2118d651f220c8c07e86070d8d034e2cb869c818b034c062800907dd034e062812701a613dc1248dd9113e229c004880d103e2bdc1c2829921520fe454940d388120de406281270e36025c16b80d3034a004c00483dd15ee0484a3e81690d5a0ebc9f4926a81a7191420481270e3609246ec8325113e01a46d6857f01a506961c98096818b049c04b80c5034a13dc16b83dd024211dc322840906ea1c6c966816910061dec86d87f7101a36b44538609229221c42b8926b050a0c7caa141a5818a10241ba81270e3609243578dd90132227c45087f7101a20148a490c910e20eb41d7811d04ce0aac1059542818b049c0d2824904c2025c38d83cb07b251f45d689470d5a4e3c935822d113e2a941fc80c484c3098404b41a5824e0f1c1888b151502069404b431188020e0418843c7812e1c2c1e3909705722a921e3c53b012d0e0632286af24d6164c9ae959b1142228c07e838110c21f5c6c4883b0a79049e25583c7024e0c42291c3471eed12ae00483c707df0ae45ac43c787de0f1c16b864500121c6c04b83d916d245341ba87fb0fea1dbc431857f0aed0fbe04b861304921d5c20f83a505c212ac35686df027e1ab433984151d0a0b141f744ab878e) (ReplayFast.packedGroup 6 0x208ca518d3f0d3e0cb468f4081aa3a13840094049861e341427f803d22ea34fc8f491d6808b006c693404380360b946538ca105c63292015c0270aa201240158c9d1a0a351c02280fe8057327400980430092006c04083b505a20afc019802b243e149a040c0d90156327405080490036349c6828cf124e6353c04083190a420a2c66c40d98086327405085c50092006c1da85290026006c6938d0505a203a4293850101b2055465640e98d1a359c01984a48157156c6a540a18e160282021c0431939028631980fb036617da021c043015619cc00d86f70dea03a408684ad099e135434b8d3b24e634d46938337088e03e4760877f0f0e208c3f9848f2946147469f8d4b014211440778cf0821b03a402180ab0092006c38582d1057a043431990ba821b006c6938d2d007a33c41f982070842062c8c340fb8e16044c85686330aca17b4292847c81eb1c2c2fb85f30c4e11f2074c0491a09020638581b902dd010e0248d05193a03a469d803d015603a40218d47095a19cc00d86f70dea03ec6938d2d0d2e49cc07c831701020cdc03f80f502261dfc6a588230a5a528c69f40fb81d2138c02140f5842a03ea054c1bd0045010e0748049002603d46a380130092006c07f8c8f1922325418b806b0962324c27d8501192e320c28b804301e60ba40548207042a32248568c9a81ff004c00d87490e1612fc25c8d311a4214041878cab05d2166c0c584e881eb322c67e84b91a0103a6055804900361c2c64e8d271a0a34b46a3803d008a12b4264849b0aa226b416880e90576506c678845101e901163a487450026544c022805d01d7161c03040ab8092006c0558027193a349c6828d2d1a9603e418b803d042a154400980eb1a8e03eca89861f1a7503ae2a8801b1a4e32740248d05062e18cc67880eb08e245b42d88d3f19b2146414540eb99e232740248d05007a34ec04080ea81f712e428e86aa81eb006c64e8d271a0a34b46a58d4f01f200f418b82150a421aaa070c01b05a102ae055862f004d02ae00d8d27193a012468280f91a5a02ac69a80e119e203ac07a87870fe603bc16840f580fe06a425691b71a8d03be00d8d271a5a20948b28d1f05c209da075c2070036349c18b80f91a76149c03f86ab0f0e147c28b87f31a9e34fc412869f1a3d03a60cf8d2881cf0a1c5bb40e181c2324c0258c8a8157187c024801b193a349c6828d2d1a7603e401e8081215a12b403f85010f0253246564081993a00f400d8d27062e33c410380810a2e13ec69f4081993a006c69380f90d561afc25c80d88093012416186f50dee017c022869709f61bdc24986a280930704024407b889e18f401340498026152c0098c9d2a26351c14186f70dea0b0c024869322da1a8a024cd170036349c385870f06ca336402485f70c6633c40c9887b08c2024a024c01b1a4e345c07c818b07920f5c6fe84151a59011638684c923e9008618a82b122e9006e1678c9d0092006c37b86f5008a11c43418049008a006c85f827f0c42140c71880310df201eca0a82f72ade0c0407080210e1e057c22284710ce61d243a2868d1a2e0184671826d1a3d01ee0228049003642fc13f86210a0638c4051870d0e1e0a8c03d404580ea0114024801300361c2c2938d3b2a3a12e42808d47195a17d42f940458092004c00d870d0dee1bd438782e1008a0a8c16592af05824c04253854a808b0b840228081059e327403dc049003602aca5b94a500261c2c07080e70316544c6a385ed0c4e18cc6a58cf10aae0824a54807a81cf012400d870b148e17cc6a340e1807e00f467d40ab859e01240098cad0a02152a040c045195a012400982cf2a3a012400d90bf0c42140a022c08105c201140518049003609fc69d40458092004c02284b3015634d206bc0130e1a350c64e84af1a6a22a401580530cc902ae024802b2865020668282e71a3d012610580ab01020b3c070801b0e921d143878cf1193a01240cc8cd900c204c406b40e1859e006c0f18cf1193a00f47cb878319b2080c0988ce281af04a41d94081822202ac37b86f50e8a1c2c162843b029a035c0708241064e020424340e182221bd437d95831c5e0e9c10d83bc81af1c2c21d814d02221bd437d83e308620ef2040c0d70a560dcc7248f510101036e38582d481b31d243a2870f193a33c46a38199032601840d68cd881af039c06b81dc8157006c04680ab004e039c06b80e90a9a17a4209829d1bbd02ae1eb86f7004e52442f487311dfa009c3a2894304864e0201bcdfd1975006e00d83c3006d01260c98045859e327201bc2c5008a1bdc37a80ab00360d6400d83d70dee011499a801b006e091402482cf0036011437b86f5193a1a5c68b8cf10b6210ac07b8cd910da34b201bc70b1f6a0d5200dc0450dee006c01b835b06de1b0c10580eb2356537c01340c393b6009a01bc037008a36fc73f80c3214e01ec00d91ab2a4a009a061c6f70dea030a03dce7f1b7e1bdc37a81150f8a0ca41b9403780361c2c0a680370036036411482250dea1be42de82210436163c0c587490e8a33c46718cd9217a430416781c30f0a327403d806081b30d4c20d403786a6006c022870d0dee1bd438586f9058a0b2416791ab28a61a5c99a81210942004c4a194df130605dc01b85bd039208ac06c85c706cd036638687490df222a407f827503bd))))) (q (q (q (ReplayFast.packedGroup 6 0xe4003801b0e921c2c387810b038a0b340dd808f009a014c18780550996010c34f8508807300e4356807f02e643a40418215000e0b3400d82c71a8e349c6828d1704c6136c269831700d2099469a8d431a76012c0808513084e111c31d911b0cba1e9c72b811919b20e940d740838d5a01fc874800700720b340e2810b011e013400e82c7010606bc00d8cad1a4e341468b95b919b1020e00d83a522b501fe2c480070072071435687490e8a1714452888f0eee009c6ef807f07b603aa03fc5c5000e1bd438586f91bbe14e42ae84d10b721b3c05640398d5a1f5401c4077803634ac692842119dd00ee01d805480cb02e403040558e8a1d240304049800e006c37a86fb22be56ec1f94045837e331201dc0070e1e06fc0ad4039804e001c00d87490e8a1c3c31f863d021e136c0e5818f059a01340f69139061e142434f804313ca018201bc08d000d00ae003870d29f100863858222800f001c20c80070036547a003c007004206c40de83d70792062c64e8049005600e400d8d23196a32bc20a80368073001c01081c90047161c6a34021805603840098007004e1d148f74007800e006c0158c9d1a46038402280490042008c01d807f0efe01943858d430d9a33c468b8199062a024c3628f6680470084003801b0056327469180e1008a0124386870f01b2008c661815b08ea0e82011c70d0e921d1438786cd19e2018468b8d4f02b6458c1d093a328be04a417d80b119b2347c6ac819300ee34b42278d4a804300ac6a18c9d01c2004c022804900361bdc37a87490e8a1c3c0118673266a1a4c34b849901b60b4468b802100c2056c9d18241049e1edc01c40218e1a1c2c387803b00420e940a682510bc5008e02280070d9a006c0158c9d1a46019407080490e16008c074807f0efe1e1c89e87f300aa3464683831504ca020c1d2814d083e10b43758d2f01f21b043d380dd1a9a336c2d685871a91015600d8d2300fe1e043c6877f0f660154679809b233a03ba04dccf32522026c8ce8ca3020a079466f811d018e0cb468440c78666065ca8b8d1481371c34385870f253e3afc22a827880ab006c691807f0f0e1fcc3bf80650e1a1c2c387831500aa031c0658ca11966026c94f8ebf247a09e204dc105013644f40f28cdd01ce33d4199869f032e33fc681820f24e9039e385883507c20e9467c842d0299032e18a801b1a461c2c04183a5029a107c1a582e105c6032c128802681971c34385870f0bc6386c65b81050d3e11ea063c07f0f021e34312405580fe1e043c6877f227a1894387815b03de1c2c650826501060e940a6842d01f1008e3a487450e1e345c6a780550efe52e403f8cad0076008c0304055862a019402a8d4b0a261b044d586171a5a338c109854119b1015689e87490e8a087474d85351a5a00e4030803b00fe1e1c3f98055074a20d4ac48d1e80ab087418a870d0e161c3c0a685e3083e09341a5800305c2347c26b8269090a1a2c66c403980361c3437a86fb0e921d14385870f02b6458c1d081ef274604a418583bb066613b40a6400781f61c2c3878623003600ac64e8d2301c20114024870d0e921d1401c831501ce107c1e183d708860d3c06383fd0fde0dd48c287d11d8201fc003803b007e54447fc87230fea20041d791c919ca32c4675815b02ea0e8201cc01b1a46344467380cb01fe00fc01c80551a1a328c0c584ff238a343c3c4850f0dad03fe03f877f0f0e452c3f9888d1a1645dc385870f0c4646ac1d283b7199a08140c9888302e2024c0b685c90e2e048c87f40cb883e0f5c02a807f0f0e1e243f9883b069e032c2a140558e1a1c3c01d8039007a32d46518cf302b601544aa83a081f7006c0158c9d1a46038402280490e1a1c2c38780e7083e0f0c1eb842d018e03ec17080ff1a160c5c1a787ef230a52e403f803b01dd03fe386870f062a0d3c3f791850fa23b04a5c807f000e00ec07c8cb31976135c1d49129195d03ee00d8d230e921d141a887ef230a1f44a5c807f000e00ec077806101f31c3c0ad81a703de327c3458ca881df1c3c65180231969039e00d804901ce0b42074c70f007600e401e8cb301523282073c0491a2e006c0158c9d1a460384022831501d20d343f791850fa247146c2818b01cd03a60228c9d01c21c3438782e109ae1c2c31182830e921d14074917325de2f9c1e4918d14e6051c03040e98e161c3c311870d18fe03a4077917500421dfc2a7913d0c8e5442077c03b007e3c3a074c70d0e1631fc38786230c8a27742a7886717de1ffc1e494e30729039e1d291aa81c332740158d431b1e036607080498056350c161804905c209dc055c01b1a4e34141718d1e80930b0c00d8c9d009202ac83e83b50772006c0158d2300ca349c6828d2d19b200f418b82110d4e353c34f81e11a7e12b428786aa81570b0c00d802b193a348c0248d271a0a347c05584ad03c249146a740ab80920b0c64e801b0dee349c68280d91a9e0cdc90e40818e1a1c2c38780e71839012664e801b005602ac02286730e92350c0748d4f0d1a34eca8e808105860122074c6f70dea1ab40748690815701140158c9d01561a346a18d4f01d303a41618d0481d31b3418c80d9095a12f469a862122b232b206cc03d22ea1e2441d8852815700ac64e82b7008a19cc386870f1a7649cca8e80812926341401e91750efe) (ReplayFast.packedGroup 6 0x1fdc42f8019168e0024a8c8b968033006403b828306ee017a00cc037017a0fe44dd80190cc6199c5cb864308c655fc06481a480bf00dc05e81411c320b4c9f78c10803302f41fc86630cce190c23180c900320d5a02dc37b182100b60038875006e00b402f83f9282a241c97c85390e961b3c356806115aa0b641ab805b07a604ac4aa8637004d017e0038875006e2d1c004805f00c24d0c032405f972e2d1c1698007050e00dc9f08064805b118c0168b4711e601da016c07b05a621d403a803727ee1a8416d807f0d5e003c0168e2b00122e5c1af8039182100b601b93f709e602f41fc846313760a0c02f87c90cce21748c0808117ba0de4204887107da2e5c0e7802d03f90206003872f0a0a04b409c81fc80ff01ec01b82d905b621d403a93f709e613bc05e846313761b4419e8e2b0506017c9dd8b970c3a121c634407b88c601ec141800927762e5a03dc03702822d1c44f887500c218d49a18bdd0786304203bc009172d01d6231853909f61b3ca4686ad1c06003a032c3bf1821018635686af0b4d00e60438136806f00dc01c8ade80ab101c3fa87f7210a20646b295bf084900e61ee803913e1014e2338012806f00e44f883c9006d013e449881f11122034a0e91a7184a4fba01cc009152e173401c404b97ae13dc5ed4039809e2b7c0258013004e00e40048a97156a2a0c0298add087245ac87b8ad9154e034456740538096004c013938b15b61c6c01c8ab50d5e0d1c16e8aa70e564e22027c04b0026009c56f938b0bce00e44278add156a2b6c38d86af08024e3c27e959a8097012c56f87130012176454b81471cea43f414186f11aa6118c233867115b1012e0139213159e012c56d8483030a0c72025c04b004e1d64ace404b804e1774567804b028e013c48683cb04922a9a027c0391569012e0048a96809303f424440459da62982021c1eb070100e61e180388077001c4208026807300dc1ec8ade806f00dc3898aa711b2203c4508116806f095c56c402b989a13dc6274023874a095c55c83a504ae1c6401180090e72221c44990850b6e2a6a011c027080e568438c8d5f1e2e181411691d1074a095c57540218e2620247be93db25821ad402382e31f95006e07e82090911001e37c87450e921bd400380210b8a00ac00d84d1008600ac003801b00461344939808d0071006e0118d4f0056001c011801b0e8a1b8c04680210e1600dc02280f0806f00842e2802b000e00dc01d870f011a056c3a280490c81011669386cd1a8500ee003802b099a00842e286f50e921d1437c803b008716fc2c380648077001c015808d00461334939803980421c2c4ce82c7144d00ae003802b07b600de01087490e8a03aa015c023000e1bdc37a802b0026008469d84b51a850086011801b0e8a1b7c0108d47000e0b3400384d309b212b40118d4f000e34ec69a8d05058e052c68b40218042008c00380750e921d14385870f1a8e06dc02685f30b6249cc6a78d3b059a035c94980a100c207fc25d40219a8e00dc011800700361d1401086df007200ec25680270c56008c00d8d4f19b2349c6a18d3b19e2019c102831910a60404288883b0cb500ee011801b000e004c6a78cd91a4e350c69d83190a2a019c3668101095e34d41318cf1040a1a6201cc10f0c4e47da010c037000e134c0108ced29b2189c28140378046001c37b870b006e00e46a384db01ea17cc16393bf021100e6011801b0e8a1b7c01b80070316072c0e281bf008635246928cd71a8a33bc31e811b0632148484c869d0b321bb201bc0390076008c00386f70dea011401b847d005700ac1638692805700ac8b68502808b001c2698d3a807700e4011801b0e8a1b8c37a86f91a92349466b85bd0c7235146a08d370632148403382130d9a040463385fd217e12b4336403988f2008c939847d000e0b1c513831b19b216646a54037800e1d1438585f30bda071c31f4023800e0b3401d80070046136c26c81cb006e00e4385870f008a132c22b80aa808b00ec003802309b600dc38581cb09b200e438792f91d7d008e0118037806e351c01380370086001c01d84db09b2015438780b902b60114024c1ef0a1501163a280490c7d010e00381cb008900de2e2803b000e006c3a4870b0e1e00dc025830f00aa056c1b5808b009e31549de824100861d9c0018dde809f00ec00387490e1e022c1638913025200bc0ad93a306d64034027801b061e171437a86fb0e1604bca79844f00060ef402191ab055a2822025c70b007200dc04980070e921d143878061015202e4678819519b100de01b803b800e1d243a2803b037e018401d800700ee006c3a48053061e0b1c081816105c206d40e5818b00961d142c38cef1a4a335c6898ce100f634aa03bc2cd000d014e003803b037e072c025801300721c34385805300ee2d4423380230e8a32f446b802680ef012c003803b037e1d2402987cd03f20f5c1e48039003601dc6598cb9196202041718421196e46cc65d40778096001c01d81bf0e92014c3e681f907ae0f240e580391a0a02042c3801b1a4a01dc17191b31a39014e003803b037e072c02580390e9207fc029807f0106161c68040838e92001c01d81bf009607fc01c950700a61c2c3878287154101fe00d8cb319720ba470d40538e162a3201dc04b0072001c3a4870b0e1e0fac75f803a8097)) (q (ReplayFast.packedGroup 6 0x8b405140e780122e941bb80e1183a100430280e7101a0f9c0e784f50c01039e304860701c23074200871d00122e944ea8819113e1094211875101fa0c6436380cd0f72039c0a38fe881cf18240048ba506ee038460e84010e3a0744705857104f6099c1c840e1806e31da06ed4bb0019028e3fb90c90146051c53a40a38fee4324705813d039e55643d987bd03ee028c101818b01ba31fc013944f046a316c07e91d10c0a062206ecb510fca258c78140db85f21ff206cd58728ba193c04140078a66001a06bc5eb019e179c0bc929e81a305e4505408b850e18a2030c02700c20f7451c80610eb2022c009800916d603446019271050e035c559408b80122dac0688c0300c2009c3ac938b0bce15441ee85c307960c6c0458baf26ca358c06bc095162d034603084f70c9e009c7ee8759001a0d7498e823c80c301840048b6b180e034451c80d711121fdc8c982830792012a06bc0610026301c20290f480c32acc60380d7180600245b592ef114a018458b40d7980e034451c89bf004d034600485cd16d5032e9c5831a800f001c2b740c7800e141205cc007212502c6003817a815b001c3a540ab800e11fa054c0071ae1028600388148137001c7ec4097800e50c204ac007212d023e0038e86811b001c7744087800e192a041c00702590206003902c80ff001c499407b800e428203bc725076101d60b1821880e70a64025ced30057005401580130ba63d0c44d90e90c0a1ab428d800c808b1c4c02282e101c643d4449881f110e20048428a3111ba2f2451f8d6507564c8c9d483150db5011687a8893103e221c84285cd146223745e48a0b147e359421190e9249608241a2833f00731484363402b80260f3c01583d7000e1a542e990f511121fdc1df929f21ce2aaa01bc007137900b600388408057009c003876121260f3c34a8a9a802318440ec8ee4801b00341ee8011005600b45d8800916da0dd451d803717fe4b2c4018096806f00b4015800d24263022015c009005600dc0088b5c806f002401b8039080e1c7c0158b9515f60d1c3098b93008a1ab49ca4045852a536a01bc039001a1c7c015803700122e5402286ad0d5e2e4c39394db1c060abc16982a509c901167c88099114e073c40f857d12a900e6013871f116a2414356833d05b900ae01583dd001900ae00680270eb201cc025802b00ea56749098388805700340138759008a01cc01c8407028e4da40ae87f700aa01a440c85dd0492108c1a3802a8097009c0398011007201dc0258bd90e361abc2914077801a1d64022814700e64da40ae87f50fee01540349085103217741248f910cfe1abc0154073807201140068287004e1d6403d807f24e2004c2f38077079601ca03fc00d00720a1c022938b00fd01ee0068039050e011403d85e700ff49c4009407b808a00e4143800d0eb201dc938801322d615749ce8969116a1a6c923407780aa4532039c03917b601cc5ec407580222f5a027c375080e1fe201cc027007200445858935008a003490982611665011601c8a07001a009c7ee8045050e17bc19e834714ca155c12d40458072281c0088a61008a28b427b828302ca299201cc3f7006d006607e86bc80230f2c006c039003200dc006958d009e2292006c019002a00644528893103e221c842888f10d2222440683a50e2600e4365802d001a01d458c8935138e469ca7e92f304120c6407e852100ee18ec3ed87b5002209bc0e8943880eb00644528037007256340278887210a00b401392ef1c862db44e3895d25e5013e44487f700721b2c0168c0b00122e448c98377009d0036006807480ef10049f783e90dde0dfc1be81d10f761ee442b82b3019a1aec0358680801b00dc00c88a511121fdc01c9193001a4322032c8a500c3222402fc80d0fee464c8648283012900e600c800900be01842a3800900c22e540168c0f003200dc45288890fee0ddc1c782830071018601b802d003201dc03d92ef00ca2c644528889101a018404a8f7c80cb006403b807b25de0194142807f126a2294449881f110e4214444880d2b623e244e392f3234e53f4107831f01fa14843ed407f80ee006403d88a51126207c447877711121fdc42f80610b7600da03dc07b00eb0024016807516d901ee016800916da00644528893103e30c457d407780be00245c8802d18160064010c40100423e22030c28300c2006402f8009114a222444788930fca1fdc40f807700f60e549748b41028e05241a3823e80f71ddc5c8814515f501de030807580320a0401b40618032017c004802d18164ba45b6405f801200b400c805f16da1614769405f9da6006402f88a511121fdc00484491729017e03082830032017c032d3db0031018600c93dd263a22944438893210a207c61893d91685017e9ee800915f62294444888f0fca1ddc2fc934305064c743578b9280b71e3431d402d804e001c4de803680330064639802d09ee31b2016c037005a2f7402d8c1100be2d1c05b807680bf016c608802d17ba00646398009172e0a1c87589db18d1016e003801918e651cc01b402d878600646398c110802009c3ae802d168e00245cb8377050e1fe42f79193045a0cf43fa91d1232a24ac8428605048d00b6200803703b601da00cc01918da3b4c003801918da00dc9ee8b47004e26f4141800900b62e5a00cc02d101a) (q (ReplayFast.packedGroup 6 0x4c740074031880e049a010c027017201b4016808100e2015c0088031016610040108043001d008605c806d004e02cc037802d00621004010800912ce0b4c13d83c90161015e040807100da4d1402b4081804e269c036c009004e01b4038808102a60fea036c02100da00440638287017202cc03783c306f600c2010c009004101b601380b9087201b202bc0b90d96015c76986690739038e1f2801281c31c9419d40a383ae0032008c0110145037e00880de8127004404940d5802216d2064c0110995031e0088a8c818b0044220400f8022003a037c01100dd02fe0089456817700445aa40b980222b7a058c0111d7d0236008957881130044a0140878022258203fc011128101d6008899080e70044611407180222bc2025c01116ed01160088b66807700445dd403980222c8a019c01117dd00c60088abe8057004459e402380222c0a010c0111541007622e80e2802b17fc0064011803a4f7400a8011004627d403f8015004200440118a3f07ee0072011c5cd00fd005600e8015079201ca00ac3c9003a008c0158027029e127c00a402981fa0c6401c40238112008601d801d804e003445288890fee0074327847300fe008c302803100520082018c033006201c2014c01d087200a432784732a52021c219839c8047007432783351ecd008622495710095007600e807f0022023401080450bae03845184021803a02340158027004601fc00893a500ea2f9c0108bb480eb008c013801d005617a41258011011a3d0c03f88a51b5e221c09e880100ea36ea046c023010b00dc013401d87860f2403f8085028e2294449881f110e4214444880d0fee002400e8d74810b3df403f4023810a0044011808d07862ae2046c01100fe02344d28a86804700440118aaa811b0214046801107922f7c011c3d7004502362e98013010a0954044c02300220f24555408580fe00442e689f480ff0024008807f153601fc0048085268a13dc327839d152d0216042807f0012193c54b8027223a1074a5d8439073e10ccac440858c9e01fc0048a97083a1ac4a5d833324ba012a039cdcf00e501fe006807f0c9e0cd403f87d5010900a69eb8f3527ba193c2ba846b08e61a1c0198293262a0a7c02583a3064200a414d841d09ea1a3c37f860124860ef41e48130810b4f5c79a845880ff009c008800900fe07a401b8b71080256845d0800d01d2100a03fc011004e10e43ae80090aae02e40468b7080cb181c1e040258caa54bc06a80e505b208e200fcdb5001900760739192802b1544012801501124be200ac0c70281004600e8ddb002a0f2400840178a0e186c2814011818a197c0328011001a4c240424011803e032404f8065004e156406280150e6a09c400880bf05b2178400b80eb01dd005e00b817f0c2a0c3c03f948f215e02ec05840ef8e6a007c00a80c501920194013801d00220e2c29c815b00262294447882f05c2291c2f980ef0a12118c84d84c71cca3b1c16883b90322166a077c0c500260054026850105a20af422940bf802639cc18480bb009a02fc2808a470be63262008c01f0a920d4c00882f51f9203ae27a800c8023152403d801f06a609c404f800d09ea004428d911d1eba180493690a50e0e0a9a032c065003d031606283c90029031e05e85510a0e369434f8ad4818b007c063806580ca007201ac3d1018a0b6c9868034818f031c45288890fee432400e40c7803e197c07580270dc2053c00e838b002a229444390850fbe0ce438982791dba031c01685671cbe4ba41c682730edd03ae013884f003d0326129801e803b007c129801c80bb0204013401d80ba002447b800903d20e5c02e8015003e09c44528887210a0324075801d152e13d446085fd018e181419c92f316e503ae45280c9111e1ddc01a80bb152e13d413a85070e0614e49f992fc81934c2454b40b59ce608ea008c01d09ea230400882df016a054202ec01f072e1cd402e8303012302ac013405d803e005413888a5111e1ddc444885f0d96007c04a80bd07f21cd404f876301220a0c7158907033a0cf436886d30d5a14e418284811f5e121c0ff81fb00ba055a048c0bd07f2198c333864308c6032497c89070a12024424385e1052e0f4c0e981fa81c717f4006401f872e002407580e3003e2294977889303d2207c61840eb804e003488e8009001a03ac00a88a5110e421400f81e906722dcc32a840309ea16ac356870725fe202430283fd054e1802075d2ef01c703ac0048af5002a1c4c07183c9140103ae004801f002a03ac0f494fd06721ab458080ed88060032075d2e9114a224c40f8887210a222440680e788023df47c4899f25e6469c08e95170f7646e48dd401f803e009c4528887210a1d7404085570e2603b48e8860523be1d3a046c40101cd007e013800907f6095c45288890fee217c075801f050e003407784630cc21bbc1c883c913c9007e075828300120fec12b88a5111e1ddc444885f0cbe1cd407a86610c86020407886230dca13d497e94bb073a3a5c35682770e5e007c13e86d1011a0cf46d9922281eb002432f846301e30fec37280ef84664344381807b1eb903ae452888910be198c333864308c608cc00640e98d5a53f2073c237224e357a070c0b30019028e6368aed0706316c38e80e1183a00245d2840106ee039c3a9889f114e203440f83e7084a) (ReplayFast.packedGroup 6 0xa1c20383750e3e033403484290542200c2c0887e819b03f4092820906ea122406689b30f86227c45082350fee20146cb402984120dd438f85211f22227c45087f710fe20148739421031a00a2092c645080e0dd438f93611aca436c93d8d33050a0a2444f820501fa1fdc8739199005304948964021809e4d848e790eb257208240338028803f007c010400da17e003209cc14716c504de1ff94f114090436113810c826b02f431e40bf816602fc07fc0bd004d0346059865880430084828409baada0e6c04d400381a2000a008c01101fd035e06b800282631794001412f8022481a096d59f000504ae0f980028253004410b412782f2000a091c135000504860088bc8823b004473f411b802224c208ccfe50005045e008876c821f1d0c001410d8306000a084d47d0005041e09f800281f700442d740f9a712000a07ad387000503ce9c5800281db4a8400140eb802210fa06fd2170005035600883fa8197179c00140c98bd6000a062c5dd000502fe86f8002817b1d6400140bb8e7e000a05cc72b000502d6394800281671c9c00140ab80222a8a054c011119d01860088060814f00444c4409f8022306a04ec0111825024e008825c8123004451f4089802227aa043c011148502160088b74810700445b840818022290203fc011176d01ee0088b0480eb00445ab407380222ed2038c011177101960088b1c80bf0044500405b80222c8202bc7410005014600192130195012e0018407093a164a022c3dd000500b6004802c8087000c3ac819a8073004420093d2805b00440018039079600b42008b568073000c008802d080e0f2c9e9403780061d642d689370c7d00ce9098002805f000c1e583dd066216b4084402d80060f2c81c802b80221052012c55f0005007685f801d0945008e1e58002803f007c6fb80f51c01008683080f11c19007e07480ef2091005e4ff82871461004601b80268007009c01b8002801f15a438e876e800700840288009002e021400b805106ee003c0018039018a03ac00f879112e600ac16986ad0e3a36749f74003801e005c02880030022464c3fd87f50fee1fa48429181103230c403a80eb003e1ac408b879112e6018405f846305a61ab42b4871d092a0bbc17588710e9e052407980a706821034303805a8023520c007c0170022009414380c500a20ddc0018023001e01941cc81cf0b163fa2011c017004e0314011809d00dd009600b801106ee00cc8c98e130fea003c8c0872f0caa0af407586a91d2e02a4169802f00ae387c43881cf07fa03e46cd83c921a5005e028809f001200cc01693dd012a0ddc0088763002e0a0c8c98e130fea003c8c0872f0caa1864012848712aa45f40e780831d9e0b4c05a4017817a4f741fc819d01d64fdc16f85510166005a011c0c50012008c01983c900ae01c406485f10029000e0288003060500ee07585068007014403980d506ee000c9f7943905a6073c0758fc700c9000e0ed83770716203c1b89193050602ec0018043002100ce0448051008a0ddc02f803b009600cc38f8003871601bc075810700ca073c00187d301760042032c0eb01f202e4381822e80970144022805f01be0ddc044803b0e3e01ec025834706860d24a0e807f010e1c7c6ec86af113e228404c87f7100a212c877936921ce5084363858700ca444a01dc073007600e438f806f01d6003c3579365013200440e7864f045e03e202fc08900a201141bb808100e600ec38f805f113e3764043c06f001d020604481db008901ee03e92f5001e1ab4076404580120112037c0eb0caa380c35486ad05a611b2025c819102e2034842949f2a9a073c30280f8808b0144311804b008a00b407d80230e3e148a028c02700120144043802100ba01bc0408091086d01be8e881e701f10146028806f0fea1fdc8428819080250748d3822d067a4744a21925a80df01440108401087200441bb86cb2192464c0a38287012601ec05588a7049601bc373944d23a101ee1bb881f102650748d395b127de03f41018313069a1fc411a406f8b02247c04e86f280a300240258051004e10e43ae8011004202ac2ab8039050e464c3fd886312da15dc00740518042118c02885530219014602980510021005e07580f900de01ec00b401f8c9e03ac00f87911d2e08bc13e810e822f03ac4b9864f0d520ccc92e866e822b03acac54113852256aa088c37706d1043e02b843c821b03ac28140438e36010a085c3750e3e0cba001c64f039e03ac05986a912e60b4c356800309524fd400f93b4810b188c011808500960d1c20080fb26b9021604280208117051c04540b181d602e2037c06f016202e2084c42f002900de01b83d90041040e17690da8203361c45040ff80122dca07dc6230d5a1abc076800e81f303ac0064013898a004a07ac4af002503c6259801281df12dc00940e9897a004a03cc0790025039e2ea801281cb173c00940c78906004a006c601001902e6301800c8167075400640b189f20032048c60f00190206308800c80e31834006406f8af20032036c57b0019015e2b9800c806b14948ec402d805a188c0488020805b0084006808700ae1ab436593dd002202f427a914127ee118c29c8529291a003c4b380350d9e21d4439885f101a421433386610506102c715804b005a1ea202bc02107f2003404383048087)))) (q (q (ReplayFast.packedGroup 6 0x62c01d956d1d463b1c013802f006600d473c403b80a6000475a90090026002401194971e2a00d6016834709b900b6004802300ea05a4030402980121ac40138033031600a429c91c11da6041416683df01c6023c05d900d01b100a60008027006600b48e0864f020a137a00dc6730016031c79992611e3d0006011801b004e000401980610e3a172c2b4802900f643243fa87fd1be2210c321858d08c619ac039811100a603cc03f4029823202aa00dc01b004d007e05e802f0869006e00f801b0052004c0008023125a2c242b485cb0e3a0e2c0c58e3708024324015822d0fea3ab481f8df126aa4034a4b80bb0c8602840524029817a0254011818b0716056c01581171d59007e009800100462f4438e856906ee432496587f5113e46042058df080370834618400180021fd49b440018e3e00041ba880121b2006c013803300c2003c0b4923f00ee15a4965859f0822103c13585a10f5a181c33b81a1034603dc261401b8002172c00a4001a1ce1fd43fb880110320004a1084070461000687387fd10861fd440083750002163437485690852006687387f710321fd44009085284205746b28f91080e059c2908323084600642124001804e00cc87387f5210a1ffc1ba857f003602ec065801f02ba1c7c7c882a50de61ab400086430d260c6a00fc7fd0f5e1fd486c81690e4a168407881a28037009c05e805521cd002e356800b01da002c01180010d5e006c3588be68037000401186af0052000401186af07ea2c440228a33001619cc045802708c603e437e86570229002e00f800b0002008c357801b0b460fd200fc00100461abc00d8be7003e2c44014c125004d007e000864500461abc00d83f5008a007c519401b804619cc35683ff0035007e0a392d48017000435786ad0016008c004807500e20ffc27b81090dbe01cc03d82c9058a0a1c7d586791f89002e00580010d5e1ab401180ed00e1002e00086af0ce61ab4011807107fe011c36e40018012002c00086af0d5a0214076800b00021abc04283ff074a19cc356801b820e1b7436f8047058a41dc3a6802b0a6d002e009800100120114067800b080e1abc33980c3171a009c0b480e5018e02f40818d870c0a206c212822d026a18fc01780351e3d002e00080090d5e1ab4022801301da009c06583a5019e009c05e8b8d02d2101c2e5843500563c12002c5810afe0fc41c8400180020014005864506ea1c6ca84911f0fea162c8734005805201a400280010c8a0dd435b86af0d721c6c203801b284201ac024881910fe165c009801e805300041ba86b90076101c867810b100620143fb881b229200a4211403b800219141ba871b08120eb4401887f001715a400a4005a6ca00061d286af0ce61ab4000800b013e0ffc36f86dd008a0d6c16782c5012200ec33c8005020e011c0ac90650e9a14dc0758e4f00823c7a023c52522da129422f86a28077002c00086ad0d5e027c022809107fe1b7c16282cf06b60b2436e80a70d6e1ae438d8fab1b9a00ec3a68fef082e11441138f7305163bd201dc3a505423f5c09e80eb1c9e378a00ac061002700cc0134005813e001404e400b8d5a465c169800b0fea4604a67400ba9064522000c00106ea004c00590ce8027101c1ba86b70d721c6c33a8015101e20341b888051032508421291990025005638d86b90d6e000403486750076533c00a82e325a100563028375231e394c0e7881910fe159c00a403b86ea0e3c02791cf26c24ae43fa8209068a1dbc2cb86bc8027101c1ba880f102620341b8886b114e2064873811f1aca109406984228017200c40287f7101a206c17840018d5e1ab4000800b013e0424032400b89ee4f7402d400186ea1abc35c871b080e004c03380010016030421491cf100a0a3440d87cb107a108a009c6ad0d5e015c01d80b5080e0dd435b86b90e36006c86794210cea0aa433c816300d6181410980491032206c3fb887f105a0e448a48567023e011c14685bd0f8e1714237914b0c2e1a24a1580790896004a024c4250092108a02bc3750d6e1abc35c871b0d5a015c02c406b9a660124968405789ee101c0228109141624e402b4059880e011402c93dd141e24fc02b4059808a101c4e88a7300af006c91f403b80762cec9ee8c58807713dc0848b36803f018420383750d5e1ab401d842310321fdc1c88057028e007a02bc045028e296a01dc0610e361ae435786b7080e4d9401d806900365084154864506ea01242128d331032084c3fb880d10fe0e4408f954280930814024401b8ef62014453881b0ea6109400d8422807719141ba84070e36042c1d685b30412201c402886910361a04211806b0091007e27b83ff00c201140048109019e295c50282870dbe0cf495c401d89c2007a006c12d017e072402b80b30252024c097811b01f20314315801d01a2003432a80ad00b200ea077cec5011f03bc6bd4059811e016417e856281df03bc75d400d816602fc0e48129012603e4097811b018a18ac00e80230ce6003400f82c7059e0b348c1811702773f5c72a8fbb1c464012074d01f207203a46f54129804e093c12080bf0c6602cc02b91a3012a2524057400d839204a4026800d003d04b63269329017e009c06281058ca204b2047c105011e097a092c0bd012a2ab2066c2ab06323a82014c645024a0a1414480fd0052) (q (ReplayFast.packedGroup 5 0x155c4578905236202ec1678039005603a404b80072b2a0e1c00f4029804e00041ff8021819622ba00fc033003a18fc454809b21a6378a008c0010042007c0118075004e1c7c001808300660184012813100210096322800b018e19844e7867c8043009c05e8045019e008c065810f000200b400d855d1f8200aca4d80391e09007e01380bd0006020c02980cb115e0002009c9a70001000e27b8001808a007c00980010012033c014802300060a0c010802480073b4c0014029a7ba000a00fc001004e00cc52d85690e3a239400480cf0026000c0118a3306ea008401882830ca621fa00bc119004d004e00080a90006022422c806d014602c2001c0270026000400480cf000602441bb801700be564c04080f300a623ca00bc0bd05c20fe40938e3901f1000e00980090002033c1fb80010012033c009801f0006008c00b802586f627fa001c375080e1c7c05b8003068e424403e806f14e1000e00180f30aa2032c0258a0c803f004c0008009019e007c0118a32803f021c05b8a73010e283c14380208027000400480cf117202244fc89f5004e00cc4f7802313d2101c124909101ae00a409340018012004c0a380008027004c0118038802700042c380128037172c0304013804a0e94015801b004e032c0c5801f004a0e940098937045a3c140b4802d171a164c028401f804e03d400dc025003605a4013803303160e9400f802b1e11006e013803301ce006c0c58025074a000409e8b8d152a00bc00f818b1bc60b3c16682c7009a00ac09d402f80c20e940c5861315f20fe41f581331bc5006e012802700660034017822d0036002c00884e70635006e006822d00364e34008401b83160e9449b822d0036164c030401b82d2006a017cba7171a002c0638169020249aa012c027000200cc012802315e62d9403a935f068e4b3c356800b027202cc05740258002062c05e809500460c1a000c001004a008c0048027017a00bc04a8a8e805f009c01980090046000401280390012008c05e818b003e00bc04a8a94805f062c0b480bd012a00ac0ad8e70804b0004012800900460fd40178013171900be1bc80850ad2044c07082d30c860372012c009004900a62a88042804b00040128027006603e405c80290b960144030802f16b500a607c80b9019600cc76394971e5e00b4014816900a200be3098af8805303cc5798b630016018c07a4025804e008c012811d22de00240148001031600cc0c3802f01062d842ca8b88805f00040c580530072407cab68eac804b00a40048023000200bc0418b6115fe1c7c2038347259e01f401386ad174200cc012402f81ce000400480230052) (ReplayFast.packedGroup 4 0x43ac1438136802300041ff810f002600440034015802600041ff8003004601140038015021e006c0108011804a00440304025828e1c8c1ba856902d24b2c3d688031092068c0d0923f00ee167c2d080f709161a148c295d1007a00fc06d8ff880431c8c1ba809111ba048452b800b25ea3e4475080cd0ad2227c45088a705524ddc3fb88051096207c324867721ce05ac212859d0292050c07e86070d65006e1ba80010b8a006c048812114ae14fc53488171239006e008801a802b008407380148043001c00983750006008c02280910242002c87592f51f223a84141833d113e229c15287f7103e0b448738425009a04f494f822d03ee073c04c4015800e004c01080110029008639183750ad205a406392cb0569004e00980250002008c00183ff00422f7a012c0070046000c00980451462051c039800107fe19cc0138033179a22bc2ab890508e2031c05d802b059e100400e90250136023a00fc5c507fe22bc013401380020ffc009810f0256009a009c053000e23cc0298001004e00cc4d3808d0e3a0092002d3691e76014c002858c8023002c2e84007804e0114003815b002600cc067802300020ffc0148011116a155c45789050cf61ab401b82cf217e378c077822d271a0c1a003c033008a033c011800109ee0ffc0149295116a))) (q (ReplayFast.packedGroup 3 0x14003893b141a00460a38010801b0034000401184920062006c027001a03fc2ab8005115e00cc48280c91e220b3c13c815b01dd003600680df004e155c019890501924744167815b00220074454805d021a378c09182e101a900466768f0c8017002c007c1310001002e0028007008a008c1bb808100fe03ec38f814726d23fa4150827b0fea34e44008464800b00540058013000e001400a800b000e004c02983d5000201140918026800b051c07383750009002e000801f002a004c00380110002006c3228375008a002c013800f109e1fd48a6805e8017006c2b4864500164ddc9d0401b87fe043c02280610016) (q (ReplayFast.packedGroup 1 0x44e68a7100222f92000c00b001a001c0028013004e005c58782870bde0cf448280008027014c00380131c7e4522009c007050e002c022800d002e) (ReplayFast.packedGroup 0 0x520024001800f00460114003800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35703 : (runProg 6 (evenMask 217) (s35703,get4 s35703 0) p35703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7683 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z705,Z4771,Z705,Z705⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5618 u48 48),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6867 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R Z165 u20 20),Z3837,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z859,(R Z4925 u14 14),Z859,Z859⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨(R Z2637 u52 52),Z7064,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4070 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨(R u102 Z1963 102),Z6386,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z540,Z4421,Z540,Z540⟩,⟨(R u121 Z1270 121),Z5358,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6751,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3352,Z7456,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z7775,(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z4794,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z5645,Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z6913,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z910,(R Z4950 u14 14),Z910,Z910⟩,⟨Z1808,Z6046,Z1808,Z1808⟩,⟨(R u117 Z2764 117),Z7124,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4111 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),Z5244,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6506,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7277,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4490,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1328 92),Z5403,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2213,(R (R Z6777 u52 52) u116 116),Z2213,Z2213⟩,⟨Z3422,(R (R Z7481 u52 52) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,Z7793,(R u1 Z40 1)⟩,⟨Z788,Z4833,Z788,Z788⟩,⟨Z1652,Z5693,Z1652,Z1652⟩,⟨(R Z2506 u110 110),Z6964,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z303 7),Z3982,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z997 84),(R Z4993 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1836,Z6146,Z1836,Z1836⟩,⟨(R u117 Z2855 117),Z7160,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u42 Z444 42),Z4245,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1186,(R Z5286 u45 45),Z1186,Z1186⟩,⟨(R (R Z2054 u38 38) u48 48),Z6674,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u92 Z3116 92),Z7316,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z587,(R Z4655 u48 48),Z587,Z587⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5447 u48 48),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,⟨Z3471,Z7547,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z87,Z3778,(R (R Z7825 u52 52) u116 116),Z87⟩,⟨Z809,(R Z4877 u45 45),Z809,Z809⟩,⟨Z1706,Z5814,Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7025 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,(R (R Z5036 u14 14) u48 48),Z1076,Z1076⟩,⟨(R Z1867 u116 116),Z6270,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7198,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R Z492 u106 106),Z4308,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1220 84),Z5321,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2075,Z6725,Z2075,Z2075⟩,⟨(R u126 Z3306 126),Z7392,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u29 Z1461 29),(R Z5491 u48 48),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2276,Z6848,Z2276,Z2276⟩,⟨Z3524,(R (R Z7616 u52 52) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R (R Z7710 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R Z4777 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5625 u45 45) u48 48),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 Z2420 63),(R (R Z6872 u52 52) u116 116),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3859,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z884,(R Z4932 u14 14),Z884,Z884⟩,⟨Z1779,Z5970,Z1779,Z1779⟩,⟨Z2656,Z7076,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),(R Z4087 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),Z5213,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6402,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7263 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z545,Z4448,Z545,Z545⟩,⟨(R Z1282 u93 93),Z5384,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u42 Z2151 42),Z6756,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3359,Z7461,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7779,(R u65 Z28 65)⟩,⟨(R u71 Z751 71),Z4801,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1633 92),Z5674,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2486,Z6921,Z2486,Z2486⟩⟩,⟨⟨(R Z270 u38 38),Z3895,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z932,(R (R Z4959 u14 14) u48 48),Z932,Z932⟩,⟨Z1816,Z6066,Z1816,Z1816⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7140,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4191,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5251 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6578,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z7284,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z574,Z4506,Z574,Z574⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨Z2220,Z6788,Z2220,Z2220⟩,⟨Z3428,(R (R Z7488 u52 52) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R (R Z7801 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z796,(R Z4841 u45 45),Z796,Z796⟩,⟨(R u1 Z1666 1),Z5705,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6978,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4997 u14 14),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1845,Z6166,Z1845,Z1845⟩,⟨(R Z2876 u127 127),(R (R Z7170 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u42 Z460 42),Z4262,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1202,(R Z5292 u48 48),Z1202,Z1202⟩,⟨(R u102 Z2058 102),Z6698,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3206 126),Z7349,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u92 Z591 92),(R Z4667 u48 48),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5452,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u42 Z2245 42),Z6814,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3489,Z7553,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,Z7833,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),(R Z4883 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),(R (R Z5821 u45 45) u48 48),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2596,(R (R Z7034 u52 52) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R Z5042 u14 14),Z1088,Z1088⟩,⟨(R (R (R Z1895 u38 38) u45 45) u53 53),Z6314,(R (R (R Z1895 u38 38) u45 45) u53 53),(R (R (R Z1895 u38 38) u45 45) u53 53)⟩,⟨(R u57 Z2940 57),Z7209,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z503,(R Z4340 u45 45),Z503,Z503⟩,⟨Z1224,Z5340,Z1224,Z1224⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6731,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3319,Z7407,Z3319,Z3319⟩⟩,⟨⟨Z683,(R Z4736 u14 14),Z683,Z683⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5497,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2286,Z6852,Z2286,Z2286⟩,⟨Z3531,(R (R Z7625 u52 52) u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R (R Z7721 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1572 63),(R Z5630 u45 45),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2431,(R (R Z6879 u52 52) u116 116),Z2431,Z2431⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u84 Z892 84),(R Z4939 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5994,Z1790,Z1790⟩,⟨(R Z2660 u116 116),Z7089,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4092 u14 14) u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6430,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z7268,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4461,Z550,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5391 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2194,Z6760,Z2194,Z2194⟩,⟨Z3378,(R (R Z7466 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,Z7784,(R u65 Z32 65)⟩,⟨Z775,Z4807,Z775,Z775⟩,⟨Z1640,(R (R Z5680 u45 45) u48 48),Z1640,Z1640⟩,⟨Z2497,Z6940,Z2497,Z2497⟩⟩,⟨⟨Z287,(R Z3943 u45 45),Z287,Z287⟩,⟨(R Z942 u20 20),(R Z4979 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,Z6110,Z1820,Z1820⟩,⟨Z2831,Z7145,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5256,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6602,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R (R Z7290 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u92 Z578 92),Z4602,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R Z1365 u28 28),(R Z5435 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z6797,Z2224,Z2224⟩,⟨Z3439,Z7513,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R (R Z7810 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z800,Z4846,Z800,Z800⟩,⟨(R u1 Z1675 1),(R Z5794 u45 45),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z7003,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4001,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5022 u14 14) u48 48),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1851,Z6202,Z1851,Z1851⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7181,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z477,Z4279,Z477,Z477⟩,⟨(R Z1208 u20 20),Z5301,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u102 Z2067 102),Z6714,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7371,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4681,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u92 Z1432 92),Z5478,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2252,Z6823,Z2252,Z2252⟩,⟨Z3501,(R (R Z7559 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R (R Z7846 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4889,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1751 102),(R Z5830 u45 45),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7044,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4056 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5054 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1902 102),(R (R Z6342 u52 52) u116 116),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),Z7222,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4349,Z518,Z518⟩,⟨Z1228,Z5346,Z1228,Z1228⟩,⟨(R u57 Z2099 57),Z6740,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨Z690,(R (R Z4743 u14 14) u45 45),Z690,Z690⟩,⟨(R u126 Z1541 126),Z5589,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2291 u106 106),Z6858,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3548,Z7639,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7770,(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4790,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5636 u48 48),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2440,Z6895,Z2440,Z2440⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z4945 u14 14) u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1797,Z6014,Z1797,Z1797⟩,⟨(R Z2664 u116 116),(R (R Z7105 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,(R Z4099 u14 14),Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5239 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6446,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z557,Z4478,Z557,Z557⟩,⟨(R u92 Z1316 92),(R Z5397 u48 48),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2207,Z6768,Z2207,Z2207⟩,⟨Z3386,(R (R Z7472 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R (R Z7789 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z782 u14 14) u48 48),Z4829,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1646,(R Z5687 u48 48),Z1646,Z1646⟩,⟨(R Z2501 u110 110),Z6950,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3973 u14 14),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z948 84),(R Z4985 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1827,Z6126,Z1827,Z1827⟩,⟨(R u63 Z2843 63),Z7154,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4229,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z5280,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z6642,Z2030,Z2030⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7303,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4643 u45 45),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u92 Z1375 92),Z5440,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2236,Z6802,Z2236,Z2236⟩,⟨Z3446,Z7535,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R (R Z7817 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z805,Z4871,Z805,Z805⟩,⟨(R u65 Z1695 65),Z5804,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R (R Z7020 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4018 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1053 117),(R (R Z5030 u14 14) u45 45),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1859,(R (R Z6226 u52 52) u116 116),Z1859,Z1859⟩,⟨Z2914,Z7189,Z2914,Z2914⟩⟩,⟨⟨(R Z488 u106 106),Z4295,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1213 84),Z5315,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2071 102),Z6719,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3302 126),Z7384,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z638,Z4687,Z638,Z638⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5483 u45 45),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2262,Z6833,Z2262,Z2262⟩,⟨Z3517,(R (R Z7610 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨(R u65 Z851 65),Z4896,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5845 u48 48),Z1765,Z1765⟩,⟨Z2632,(R (R Z7051 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),(R Z4061 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1107,Z5199,Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z6366,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),Z7232,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z529,Z4359,Z529,Z529⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5354,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u121 Z2126 121),Z6744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7435,Z3337,Z3337⟩⟩,⟨⟨(R Z701 u110 110),(R Z4748 u14 14),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1546 126),Z5593,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,⟨Z3566,(R (R Z7671 u52 52) u116 116),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7701,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4772,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5619,Z1558,Z1558⟩,⟨(R (R Z2346 u110 110) u125 125),Z6869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z3841,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z864,(R (R Z4929 u14 14) u45 45),Z864,Z864⟩,⟨Z1773,Z5954,Z1773,Z1773⟩,⟨Z2651,Z7069,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),(R Z4071 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,Z5206,Z1116,Z1116⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6390,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7259,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z541,Z4422,Z541,Z541⟩,⟨(R u121 Z1271 121),Z5360,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2145 42),Z6752,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3353,Z7457,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7776,(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z4796,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5650,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),(R (R Z6915 u52 52) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z915,(R Z4953 u14 14),Z915,Z915⟩,⟨Z1813,Z6050,Z1813,Z1813⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7126 u52 52) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4114 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z7278,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z570 u28 28),Z4493,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1339,Z5405,Z1339,Z1339⟩,⟨Z2216,Z6779,Z2216,Z2216⟩,⟨Z3424,Z7483,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7795,(R u1 Z41 1)⟩,⟨Z791,Z4835,Z791,Z791⟩,⟨Z1656,Z5695,Z1656,Z1656⟩,⟨Z2507,Z6967,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z3983,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4994 u14 14) u45 45),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1839 u52 52),Z6150,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2857,(R (R Z7161 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u42 Z450 42),Z4246,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1191,(R Z5287 u45 45),Z1191,Z1191⟩,⟨(R Z2055 u48 48),(R (R Z6682 u52 52) u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3118 u116 116),Z7332,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4662 u48 48),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5448,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,⟨Z3472,Z7549,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3780,(R (R Z7828 u52 52) u116 116),Z88⟩,⟨Z810,(R Z4878 u45 45),Z810,Z810⟩,⟨Z1712,(R (R Z5817 u45 45) u48 48),Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7031,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5037 u14 14) u48 48),Z1077,Z1077⟩,⟨(R Z1868 u116 116),(R (R Z6286 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2928 u118 118),Z7199,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z493,Z4318,Z493,Z493⟩,⟨(R u84 Z1221 84),Z5322,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,Z6727,Z2076,Z2076⟩,⟨(R Z3315 u127 127),(R (R Z7393 u52 52) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z679,Z4723,Z679,Z679⟩,⟨(R u29 Z1464 29),(R Z5492 u48 48),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2277,Z6849,Z2277,Z2277⟩,⟨Z3527,Z7619,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3589,Z7714,(R u1 Z10 1)⟩,⟨(R u7 Z716 7),Z4778,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5626 u45 45),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6873,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩⟩,⟨⟨(R u84 Z186 84),Z3860,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z885 u20 20),(R Z4934 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,Z5974,Z1782,Z1782⟩,⟨Z2657,Z7078,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),(R Z4088 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),(R Z5214 u45 45),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6414,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7265,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨Z1288,Z5385,Z1288,Z1288⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6757,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3372,Z7463,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7780 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z754,Z4804,Z754,Z754⟩,⟨(R u92 Z1637 92),Z5675,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2487,Z6926,Z2487,Z2487⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z3899 u14 14),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z935,(R Z4960 u14 14),Z935,Z935⟩,⟨Z1817,Z6074,Z1817,Z1817⟩,⟨(R (R u117 Z2771 117) u125 125),Z7141,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4192,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5252,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6586,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R (R Z7285 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4594 u48 48),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1361,Z5415,Z1361,Z1361⟩,⟨Z2221,Z6789,Z2221,Z2221⟩,⟨Z3430,(R (R Z7499 u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R (R Z7806 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z797,(R Z4842 u48 48),Z797,Z797⟩,⟨(R u1 Z1668 1),(R (R Z5789 u45 45) u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2522 57),(R (R Z6980 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3998,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R Z4999 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1846,Z6174,Z1846,Z1846⟩,⟨Z2878,(R (R Z7172 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z461 u14 14),Z4263,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1203 u20 20),(R Z5293 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2059 102),(R (R Z6702 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7364,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4668 u48 48),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5474 u48 48),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u42 Z2246 42),Z6815,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3491,Z7554,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R (R Z7835 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z825 1),(R Z4884 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1741,(R Z5825 u45 45),Z1741,Z1741⟩,⟨(R (R Z2607 u116 116) u118 118),Z7038,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z4042,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5044 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6318,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u57 Z2941 57),Z7211,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,(R Z4341 u48 48),Z512,Z512⟩,⟨(R u84 Z1225 84),Z5343,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6733,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3321,(R (R Z7409 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z684,(R Z4738 u14 14),Z684,Z684⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5500,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2287,(R (R Z6854 u52 52) u116 116),Z2287,Z2287⟩,⟨Z3545,Z7627,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7727,(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4784,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),(R Z5632 u48 48),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2432,Z6880,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),(R Z4940 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z5998,Z1791,Z1791⟩,⟨(R Z2661 u116 116),Z7091,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4093 u14 14) u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5220,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6434,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7269,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5392 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z6761,Z2196,Z2196⟩,⟨Z3382,Z7469,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R (R Z7785 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z779 u14 14),Z4810,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1642,(R Z5682 u45 45),Z1642,Z1642⟩,⟨Z2498,Z6942,Z2498,Z2498⟩⟩,⟨⟨(R u102 Z288 102),(R Z3947 u48 48),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z943,(R Z4982 u14 14),Z943,Z943⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u63 Z2833 63),Z7146,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5277 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6614,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u127 127),(R (R Z7292 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z579,Z4610,Z579,Z579⟩,⟨(R u92 Z1370 92),(R Z5436 u48 48),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R (R Z7813 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z802,Z4847,Z802,Z802⟩,⟨(R u65 Z1689 65),(R Z5797 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),Z7005,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,(R Z5024 u14 14),Z1023,Z1023⟩,⟨Z1853,Z6206,Z1853,Z1853⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7182,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z478,(R Z4283 u45 45),Z478,Z478⟩,⟨(R u84 Z1209 84),Z5305,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2068 102),Z6716,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7377,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4682,Z626,Z626⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5479,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u42 Z2256 42),Z6825,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3503,(R (R Z7562 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R (R Z7849 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),Z4891,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1754,(R Z5835 u45 45),Z1754,Z1754⟩,⟨Z2613,Z7046,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z337 7),(R Z4058 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5193,Z1103,Z1103⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6350,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7223,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1232,Z5347,Z1232,Z1232⟩,⟨(R u121 Z2121 121),Z6741,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3328,(R (R Z7421 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z692,(R (R Z4744 u14 14) u48 48),Z692,Z692⟩,⟨(R u126 Z1542 126),(R Z5590 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2292 u106 106),Z6859,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3550,(R (R Z7641 u52 52) u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7771,(R u65 Z20 65)⟩,⟨(R u71 Z739 71),(R Z4791 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z5640,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2448 u127 127),(R (R Z6899 u52 52) u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),(R Z4946 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1799,Z6018,Z1799,Z1799⟩,⟨Z2665,Z7112,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5240 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6450,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7274,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z559,Z4479,Z559,Z559⟩,⟨(R u92 Z1317 92),(R Z5398 u48 48),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2209,Z6772,Z2209,Z2209⟩,⟨Z3388,Z7475,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7790,(R u1 Z37 1)⟩,⟨(R Z783 u48 48),(R Z4830 u45 45),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u92 Z1649 92),(R Z5688 u48 48),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2502 u110 110),Z6953,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3974 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z950 84),(R Z4986 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1829,Z6134,Z1829,Z1829⟩,⟨(R Z2848 u53 53),(R (R Z7156 u52 52) u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z436,Z4233,Z436,Z436⟩,⟨Z1177,Z5282,Z1177,Z1177⟩,⟨Z2049,(R (R Z6646 u52 52) u116 116),Z2049,Z2049⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7308,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4644 u45 45),Z583,Z583⟩,⟨(R u92 Z1377 92),Z5441,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2237,(R (R Z6804 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3447,(R (R Z7537 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7819,(R u65 Z69 65)⟩,⟨Z806,Z4873,Z806,Z806⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7022,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4022 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1056 117),(R (R Z5031 u14 14) u45 45),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1862,Z6230,Z1862,Z1862⟩,⟨Z2924,Z7193,Z2924,Z2924⟩⟩,⟨⟨(R Z489 u106 106),Z4303,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1215 84),Z5318,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2072 102),Z6720,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3303 126),Z7385,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4702,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 Z1439 92),(R Z5485 u45 45),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2273,Z6834,Z2273,Z2273⟩,⟨Z3519,Z7613,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z853 65),Z4901,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R Z5850 u48 48),Z1767,Z1767⟩,⟨Z2633,Z7054,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R Z5200 u45 45),Z1108,Z1108⟩,⟨(R u102 Z1951 102),Z6370,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2953 121),Z7234,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z532,Z4362,Z532,Z532⟩,⟨(R u57 Z1250 57),(R Z5355 u45 45),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,Z7440,Z3339,Z3339⟩⟩,⟨⟨(R Z702 u110 110),(R Z4749 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1547 u93 93),Z5595,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3568,Z7674,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z7703 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z4775,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5620,Z1559,Z1559⟩,⟨Z2401,Z6870,Z2401,Z2401⟩⟩,⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z873,(R (R Z4930 u14 14) u48 48),Z873,Z873⟩,⟨Z1776,Z5958,Z1776,Z1776⟩,⟨Z2652,Z7070,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),(R Z4074 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1119,Z5209,Z1119,Z1119⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z6394 u52 52) u116 116),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2962 121),Z7261,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z543,Z4434,Z543,Z543⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6753,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3355,(R (R Z7459 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7777,(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z4797,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5672 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u127 127),Z6918,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z917,(R Z4954 u14 14),Z917,Z917⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7137,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4115 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1149 7),Z5249,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6518,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z7279,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4494,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1341,Z5406,Z1341,Z1341⟩,⟨Z2217,Z6780,Z2217,Z2217⟩,⟨Z3425,(R (R Z7484 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R (R Z7796 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z794,Z4836,Z794,Z794⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6968,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3984,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4995 u14 14) u48 48),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1842 u52 52),Z6154,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u117 Z2863 117),(R (R Z7165 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u42 Z455 42),Z4247,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨Z1196,(R Z5289 u45 45),Z1196,Z1196⟩,⟨(R (R Z2056 u38 38) u48 48),Z6690,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u126 Z3200 126),Z7337,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4665 u48 48),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1426 92),Z5449,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2242,Z6812,Z2242,Z2242⟩,⟨Z3475,(R (R Z7550 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R (R Z7830 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),(R Z4880 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1720 42),(R (R Z5818 u45 45) u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7032 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R (R Z5039 u14 14) u48 48),Z1079,Z1079⟩,⟨(R Z1869 u116 116),Z6294,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2930 u116 116) u118 118),(R (R Z7200 u52 52) u116 116),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨Z1222,Z5324,Z1222,Z1222⟩,⟨Z2081,Z6728,Z2081,Z2081⟩,⟨Z3317,Z7398,Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4734 u14 14),Z680,Z680⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5494,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2278,Z6850,Z2278,Z2278⟩,⟨Z3528,(R (R Z7621 u52 52) u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R (R Z7716 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4779,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5627 u45 45),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2428,(R (R Z6876 u52 52) u116 116),Z2428,Z2428⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z887 u20 20),(R Z4935 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,Z5978,Z1787,Z1787⟩,⟨Z2658,(R (R Z7080 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4089 u14 14) u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u118 118),(R Z5215 u48 48),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,Z6418,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7266,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨Z1296,Z5387,Z1296,Z1296⟩,⟨(R (R u42 Z2160 42) u58 58),Z6758,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3373,Z7464,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,Z7782,(R u65 Z30 65)⟩,⟨Z758,(R Z4805 u45 45),Z758,Z758⟩,⟨(R u92 Z1638 92),Z5677,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2488,Z6928,Z2488,Z2488⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3907,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z938 u20 20),(R Z4963 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R (R Z6094 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2825,(R (R Z7143 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4196,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5253,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R (R Z6594 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z7287,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z576,(R Z4596 u48 48),Z576,Z576⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2222,(R (R Z6791 u52 52) u116 116),Z2222,Z2222⟩,⟨Z3433,Z7503,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7808,(R u65 Z62 65)⟩,⟨Z798,Z4843,Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5790 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6983,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3999,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5000 u14 14),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1848,Z6182,Z1848,Z1848⟩,⟨Z2888,Z7174,Z2888,Z2888⟩⟩,⟨⟨Z467,Z4266,Z467,Z467⟩,⟨(R Z1205 u20 20),(R Z5295 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2061,Z6706,Z2061,Z2061⟩,⟨(R u63 Z3231 63),Z7366,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z594,Z4673,Z594,Z594⟩,⟨(R u92 Z1430 92),Z5475,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2250,(R (R Z6816 u52 52) u116 116),Z2250,Z2250⟩,⟨Z3498,(R (R Z7555 u52 52) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R (R Z7838 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z827 1),(R Z4886 u48 48),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1744 102),(R Z5826 u45 45),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7041,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5045 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),Z6322,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2945 57),(R (R Z7213 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4342 u48 48),Z514,Z514⟩,⟨(R u84 Z1226 84),(R Z5344 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6736,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3323,Z7416,Z3323,Z3323⟩⟩,⟨⟨Z686,(R Z4739 u14 14),Z686,Z686⟩,⟨(R (R u29 Z1473 29) u61 61),Z5501,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2289 u106 106),Z6855,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3546,(R (R Z7628 u52 52) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R (R Z7728 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4786,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5633 u48 48),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,(R (R Z6881 u52 52) u116 116),Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),(R Z4943 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1794,Z6002,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z7100,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4095 u14 14) u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5235,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z6438,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z7270 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z553,Z4463,Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5394 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R (R Z6762 u52 52) u116 116),Z2198,Z2198⟩,⟨Z3384,Z7470,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7786,(R u65 Z34 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4811,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u92 Z1643 92),(R Z5684 u45 45),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2499,Z6943,Z2499,Z2499⟩⟩,⟨⟨(R u102 Z289 102),Z3955,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z945 84),(R (R Z4983 u14 14) u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1823,Z6118,Z1823,Z1823⟩,⟨(R u63 Z2834 63),(R (R Z7150 u52 52) u116 116),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4221 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5278 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R (R Z6622 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z7293,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z580 92),Z4614,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1372 92),Z5437,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2232,Z6800,Z2232,Z2232⟩,⟨Z3443,Z7531,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,Z7814,(R u65 Z66 65)⟩,⟨Z803,(R Z4869 u48 48),Z803,Z803⟩,⟨(R u65 Z1692 65),(R Z5800 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7007 u52 52) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4003,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u29 Z1025 29),(R Z5027 u14 14),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1855,Z6210,Z1855,Z1855⟩,⟨Z2912,Z7184,Z2912,Z2912⟩⟩,⟨⟨Z483,(R Z4286 u48 48),Z483,Z483⟩,⟨Z1210,Z5310,Z1210,Z1210⟩,⟨(R u102 Z2069 102),Z6717,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7381 u52 52) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4685,Z629,Z629⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5481 u45 45) u48 48),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u42 Z2257 42),(R (R Z6827 u52 52) u116 116),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3505,Z7574,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R (R Z7851 u52 52) u116 116),Z141⟩,⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1757 102),(R Z5838 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2626,Z7047,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z338 7),(R Z4059 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1104,Z5195,Z1104,Z1104⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6354,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2949 121),(R (R Z7225 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z523,Z4357,Z523,Z523⟩,⟨(R u57 Z1239 57),Z5349,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3333,Z7430,Z3333,Z3333⟩⟩,⟨⟨Z695,(R Z4745 u14 14),Z695,Z695⟩,⟨(R u126 Z1544 126),(R Z5591 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2293,Z6860,Z2293,Z2293⟩,⟨Z3563,Z7656,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7772,(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z4792 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5641,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2449,Z6903,Z2449,Z2449⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),(R Z4947 u14 14),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1802,(R (R Z6022 u52 52) u116 116),Z1802,Z1802⟩,⟨(R u117 Z2758 117),Z7114,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4102 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6478,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7275,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z561,(R Z4482 u45 45),Z561,Z561⟩,⟨(R u92 Z1325 92),(R Z5400 u48 48),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2210,Z6773,Z2210,Z2210⟩,⟨Z3390,(R (R Z7477 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7791,(R u1 Z38 1)⟩,⟨Z785,(R Z4831 u48 48),Z785,Z785⟩,⟨(R u92 Z1650 92),(R Z5690 u48 48),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2503 u110 110),Z6955,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3975 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z952 84),(R Z4988 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z6138,Z1831,Z1831⟩,⟨(R u117 Z2852 117),Z7158,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨(R (R Z2052 u38 38) u48 48),Z6654,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7309,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),(R Z4650 u48 48),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2238,Z6806,Z2238,Z2238⟩,⟨Z3469,Z7540,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R (R Z7821 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z807,Z4874,Z807,Z807⟩,⟨(R u65 Z1700 65),Z5808,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7023,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4025,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1062 117),(R (R Z5033 u14 14) u45 45),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1865 u116 116),Z6238,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2925 u116 116) u118 118),Z7195,(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨(R Z490 u106 106),Z4306,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1217,(R Z5319 u45 45),Z1217,Z1217⟩,⟨Z2073,Z6723,Z2073,Z2073⟩,⟨(R u126 Z3304 126),(R (R Z7386 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4703,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5486 u45 45),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2274,Z6835,Z2274,Z2274⟩,⟨Z3521,Z7614,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z3833,Z163,Z163⟩,⟨(R u65 Z854 65),(R Z4921 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z5855,Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z7059,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4063 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1110,(R Z5201 u48 48),Z1110,Z1110⟩,⟨(R u102 Z1954 102),Z6374,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2955 121),Z7241,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z535,Z4363,Z535,Z535⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5356 u48 48),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2131 u106 106),Z6749,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3341,(R (R Z7442 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z703 u110 110),Z4768,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),Z6865,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,(R (R Z7676 u52 52) u116 116),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,Z7708,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z4776 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1560 63),Z5623,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2418 63),Z6871,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3858,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z882,(R Z4931 u14 14),Z882,Z882⟩,⟨Z1777,Z5962,Z1777,Z1777⟩,⟨Z2655,Z7075,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z363 71),(R Z4086 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z5210,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6398,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7262,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z544,(R Z4442 u48 48),Z544,Z544⟩,⟨(R u121 Z1277 121),(R Z5383 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6755,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3357,Z7460,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7778,(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z4800,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5673 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6920,Z2485,Z2485⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3886,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z928,(R (R Z4958 u14 14) u45 45),Z928,Z928⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7139,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4116 u14 14),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1158 71),(R Z5250 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R (R Z6526 u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R (R Z7281 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z573,Z4502,Z573,Z573⟩,⟨Z1355,Z5409,Z1355,Z1355⟩,⟨Z2219,Z6787,Z2219,Z2219⟩,⟨Z3427,(R (R Z7486 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7800,(R u1 Z43 1)⟩,⟨Z795,Z4840,Z795,Z795⟩,⟨(R u1 Z1663 1),Z5700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6976,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3986,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4996 u14 14),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1844 u52 52),(R (R Z6162 u52 52) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u117 Z2864 117),(R (R Z7168 u52 52) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u42 Z456 42),Z4254,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1197,(R Z5290 u45 45),Z1197,Z1197⟩,⟨(R u102 Z2057 102),(R (R Z6694 u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3203 126),Z7339,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z590,(R Z4666 u48 48),Z590,Z590⟩,⟨(R u92 Z1427 92),Z5451,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u42 Z2244 42),Z6813,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3488,Z7552,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R (R Z7832 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),(R Z4881 u45 45),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1726 42),(R (R Z5820 u45 45) u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7033,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5040 u14 14) u48 48),Z1082,Z1082⟩,⟨(R Z1870 u116 116),Z6298,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2939 57),Z7208,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4334,Z499,Z499⟩,⟨Z1223,Z5325,Z1223,Z1223⟩,⟨Z2083,(R (R Z6729 u52 52) u116 116),Z2083,Z2083⟩,⟨Z3318,Z7405,Z3318,Z3318⟩⟩,⟨⟨Z681,(R Z4735 u14 14),Z681,Z681⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5496,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2285,Z6851,Z2285,Z2285⟩,⟨Z3530,Z7624,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,Z7719,(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z4781,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1571 63),(R Z5629 u45 45),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2429,Z6878,Z2429,Z2429⟩⟩,⟨⟨Z189,Z3862,Z189,Z189⟩,⟨(R u84 Z891 84),(R Z4937 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2659,Z7086,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4091 u14 14) u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u118 118),Z5217,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),Z6426,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7267,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z548,Z4458,Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5390 u45 45) u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z6759,Z2189,Z2189⟩,⟨Z3375,Z7465,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,Z7783,(R u65 Z31 65)⟩,⟨Z764,(R Z4806 u48 48),Z764,Z764⟩,⟨(R u92 Z1639 92),Z5678,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2489,Z6935,Z2489,Z2489⟩⟩,⟨⟨(R u102 Z286 102),Z3939,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z940 u20 20),(R Z4964 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z6102,Z1819,Z1819⟩,⟨(R u63 Z2830 63),Z7144,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4205,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5255,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R (R Z7288 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,Z4601,Z577,Z577⟩,⟨(R Z1364 u28 28),Z5434,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2223,Z6794,Z2223,Z2223⟩,⟨Z3437,(R (R Z7510 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,Z7809,(R u65 Z63 65)⟩,⟨Z799,Z4844,Z799,Z799⟩,⟨(R u1 Z1674 1),(R Z5793 u45 45),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6988,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4000,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5021 u14 14) u45 45),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1849,Z6198,Z1849,Z1849⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7179,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,Z4278,Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5296 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2062,(R (R Z6710 u52 52) u116 116),Z2062,Z2062⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7367,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5476,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2251,Z6822,Z2251,Z2251⟩,⟨Z3500,Z7556,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R (R Z7844 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z828 1),(R Z4887 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1750 102),(R Z5829 u45 45),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2611 u118 118),Z7042,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4055 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5049 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6334,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u57 Z2946 57),Z7220,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z515,Z4347,Z515,Z515⟩,⟨(R u84 Z1227 84),(R Z5345 u48 48),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2097 57),Z6739,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩,⟨⟨Z689,(R Z4742 u14 14),Z689,Z689⟩,⟨(R u126 Z1539 126),Z5506,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2290 u106 106),Z6857,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3547,(R (R Z7630 u52 52) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7769,(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4787,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5635 u48 48),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2438,(R (R Z6883 u52 52) u116 116),Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4944 u14 14) u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1796,Z6006,Z1796,Z1796⟩,⟨(R Z2663 u116 116),Z7104,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z386,(R (R Z4096 u14 14) u48 48),Z386,Z386⟩,⟨(R u7 Z1137 7),Z5238,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7272,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z555,Z4477,Z555,Z555⟩,⟨(R u92 Z1315 92),(R Z5395 u45 45),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2202,Z6763,Z2202,Z2202⟩,⟨Z3385,Z7471,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7787,Z35⟩,⟨(R (R Z781 u14 14) u48 48),Z4826,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u92 Z1644 92),(R Z5685 u45 45),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2500,(R (R Z6944 u52 52) u116 116),Z2500,Z2500⟩⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,⟨(R u84 Z947 84),(R (R Z4984 u14 14) u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z6122,Z1825,Z1825⟩,⟨(R u63 Z2842 63),Z7152,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4226 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5279,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z6638,Z2024,Z2024⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7301,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4622 u45 45) u48 48),Z581,Z581⟩,⟨(R u92 Z1373 92),Z5438,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2233,Z6801,Z2233,Z2233⟩,⟨Z3445,Z7533,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7815 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z804,Z4870,Z804,Z804⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z7018,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1046 u53 53),(R (R (R Z5029 u14 14) u45 45) u48 48),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1857,Z6218,Z1857,Z1857⟩,⟨Z2913,Z7185,Z2913,Z2913⟩⟩,⟨⟨Z487,Z4291,Z487,Z487⟩,⟨Z1212,Z5314,Z1212,Z1212⟩,⟨(R u102 Z2070 102),Z6718,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3301 126),Z7383,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z632,Z4686,Z632,Z632⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5482 u45 45),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u42 Z2258 42),Z6831,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3506,(R (R Z7603 u52 52) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z156,Z3828,(R (R Z7852 u52 52) u116 116),Z156⟩,⟨(R u65 Z849 65),Z4895,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5841 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2629,Z7049,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z339 7),(R Z4060 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5196,Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z6358,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),Z7231,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z526,Z4358,Z526,Z526⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5350,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u121 Z2125 121),Z6743,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3335,(R (R Z7432 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z700 u110 110),(R Z4746 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1545 126),Z5592,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2294 u106 106),(R (R Z6861 u52 52) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3564,(R (R Z7658 u52 52) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R (R Z7774 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z4793,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨(R Z2450 u127 127),Z6911,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z906 84),(R Z4949 u14 14),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,Z6034,Z1805,Z1805⟩,⟨(R u117 Z2761 117),Z7119,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4103 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),Z5242,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R (R Z6486 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7276 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z564,(R Z4486 u48 48),Z564,Z564⟩,⟨(R u92 Z1326 92),(R Z5401 u48 48),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2212,Z6775,Z2212,Z2212⟩,⟨Z3413,Z7480,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R (R Z7792 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z787,Z4832,Z787,Z787⟩,⟨(R u92 Z1651 92),(R Z5691 u48 48),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2504 u110 110),Z6959,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z294,(R Z3976 u14 14),Z294,Z294⟩,⟨Z969,(R Z4989 u14 14),Z969,Z969⟩,⟨Z1833,Z6142,Z1833,Z1833⟩,⟨(R u117 Z2854 117),Z7159,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z443,Z4241,Z443,Z443⟩,⟨Z1184,(R (R Z5285 u45 45) u48 48),Z1184,Z1184⟩,⟨(R Z2053 u38 38),(R (R Z6666 u52 52) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u92 Z3107 92),Z7314,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4654 u48 48),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1421 92),(R Z5446 u45 45),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,⟨Z3470,Z7546,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,Z7824,(R u65 Z71 65)⟩,⟨Z808,(R (R Z4876 u45 45) u48 48),Z808,Z808⟩,⟨(R u65 Z1701 65),Z5809,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z7024,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u93 93),(R (R Z5034 u14 14) u45 45),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1866,Z6242,Z1866,Z1866⟩,⟨(R (R Z2926 u116 116) u118 118),Z7196,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R Z491 u106 106),Z4307,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1219 84),(R Z5320 u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2074,Z6724,Z2074,Z2074⟩,⟨(R u126 Z3305 126),(R (R Z7390 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4704,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 Z1443 92),(R Z5488 u48 48),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2275,(R (R Z6837 u52 52) u116 116),Z2275,Z2275⟩,⟨Z3522,Z7615,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z856 65),(R Z4922 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5860,Z1770,Z1770⟩,⟨(R Z2635 u52 52),Z7062,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4064 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1113,Z5202,Z1113,Z1113⟩,⟨(R u102 Z1957 102),Z6378,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2956 121),Z7244,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z538,Z4364,Z538,Z538⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5357,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6750,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3351,Z7455,Z3351,Z3351⟩⟩,⟨⟨(R Z704 u110 110),Z4769,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u29 Z1554 29),(R Z5617 u45 45),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6866,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,Z7682,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35703 ok35703)
